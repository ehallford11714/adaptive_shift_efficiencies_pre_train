import Std
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix

/-!
# Adaptive dimension shifting in language model training
## Formal companion · kineteq.ai research

Lean 4.24.0 and Mathlib v4.24.0. All proofs are in this file.
For the main combined statements search for namespace Kineteq.Results near the end.

* Budget proves the arithmetic conditions. Loss, Geometry, Spectrum, Diagonal
  and Head establish the spectral lower bound. Gradient proves attainability
  for the two-sided projection optimization in Appendix A.3.
* LayerNorm and Closure prove exact representability and the limiting width
  obstruction. Scale and Individual prove the synthetic numerical comparison.
* Switch and Quota give the identities behind the exchange diagnostics.
  History treats finite conditional histories with the same target row.
* Results contains the uniform spectral theorem, sharp retention and
  ten_trillion_separation. The 10-trillion example is a construction.

The proofs concern mathematical models of output heads, loss and cost.
They make no assertion that an optimizer will reach a representable loss.
-/

/-!
# Adaptive dimension shifting in language model training
## Token budgets and compute ratios

kineteq.ai research

The arithmetic in Sections 3 and 5 and the width-16 case in Section 8.
All quantities are natural numbers. A ratio equality is written with its
denominators cleared so that D/w need not be an integer. Only the operation
`allowance` deliberately rounds down. Token counts can be replaced by step
counts when the two runs process equally many tokens per step.

No statement here assumes that a run actually reaches its loss target.
-/

namespace Kineteq.Budget

/-- Factored cost per token with quadratic and linear coefficients. -/
def cost (a b x : Nat) : Nat := x * (a * x + b)

/-- Matrix FLOPs per token for full attention matrices, including the output head. -/
def full (L T V x : Nat) : Nat := cost (72 * L) (12 * L * T + 6 * V) x

/-- Alternative accounting with only the lower triangle of each attention matrix. -/
def triangular (L T V x : Nat) : Nat := cost (72 * L) (6 * L * (T + 1) + 6 * V) x

/-- Tied embeddings, learned positions, bias-free projections, affine LayerNorms. -/
def parameters (L Tmax V x : Nat) : Nat := x * (12 * L * x + V + Tmax + 4 * L + 2)

/-- Four attention projections, two feedforward matrices with expansion four,
two attention products and one vocabulary projection. -/
theorem full_decomposition (L T V x : Nat) :
    full L T V x =
      6 * L * (4 * x^2 + 8 * x^2) + 12 * L * T * x + 6 * V * x := by
  unfold full cost
  grind

/-- For positive widths and a positive linear coefficient, the cost is positive. -/
theorem cost_pos {a b x : Nat} (hb : 0 < b) (hx : 0 < x) : 0 < cost a b x :=
  Nat.mul_pos hx (Nat.add_pos_right _ hb)

/-- With r = D/w, R = c(D)/c(w) equals r²(aD+b)/(aD+rb).
Clearing denominators gives the identity below, including when w does not divide D. -/
theorem ratio_identity (a b D w : Nat) :
    cost a b D * (w * (a * D * w + D * b)) = cost a b w * (D^2 * (a * D + b)) := by
  unfold cost
  grind

/-- Section 3, strict lower bound R > D/w. -/
theorem ratio_lower {a D w : Nat} (b : Nat) (ha : 0 < a) (hw : 0 < w) (h : w < D) :
    D * cost a b w < w * cost a b D := by
  have hD := Nat.lt_trans hw h
  have hc := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h ha) b
  calc
    D * cost a b w = (D * w) * (a * w + b) := by unfold cost; ac_rfl
    _ < (D * w) * (a * D + b) := Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos hD hw)
    _ = w * cost a b D := by unfold cost; ac_rfl

/-- Section 3, strict upper bound R < (D/w)². -/
theorem ratio_upper {b D w : Nat} (a : Nat) (hb : 0 < b) (hw : 0 < w) (h : w < D) :
    w^2 * cost a b D < D^2 * cost a b w := by
  have hD := Nat.lt_trans hw h
  have hc := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hb) (a * w * D)
  calc
    w^2 * cost a b D = D * w * (a * w * D + w * b) := by unfold cost; grind
    _ < D * w * (a * w * D + D * b) := Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos hD hw)
    _ = D^2 * cost a b w := by unfold cost; grind

/-- Both bounds with positive denominators, for every pair of integer widths. -/
theorem ratio_bounds {a b D w : Nat} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (h : w < D) :
    0 < cost a b w ∧ 0 < cost a b D ∧
    D * cost a b w < w * cost a b D ∧ w^2 * cost a b D < D^2 * cost a b w :=
  ⟨cost_pos hb hw, cost_pos hb (Nat.lt_trans hw h),
    ratio_lower b ha hw h, ratio_upper a hb hw h⟩

/-- Quantitative convergence to the quadratic ratio. When t·b ≤ a·w,
the relative shortfall (r² − R)/r² is below 1/t for any positive t.
This form avoids truncated subtraction. -/
theorem relative_gap {a b D w : Nat} (t : Nat) (hb : 0 < b) (hw : 0 < w)
    (h : w < D) (ht : t * b ≤ a * w) :
    t * (D^2 * cost a b w) < D^2 * cost a b w + t * (w^2 * cost a b D) := by
  have hD := Nat.lt_trans hw h
  have h1 : t * b < a * w + b := Nat.lt_of_le_of_lt ht (Nat.lt_add_of_pos_right hb)
  have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos hD hD) hw)
  calc
    t * (D^2 * cost a b w) = D * D * w * (t * b) + t * D * D * w * (a * w) := by
      unfold cost; grind
    _ < D * D * w * (a * w + b) + t * D * D * w * (a * w) := Nat.add_lt_add_right h2 _
    _ ≤ D^2 * cost a b w + t * (w^2 * cost a b D) := by
      unfold cost
      have h3 : 0 ≤ t * w * w * D * b := Nat.zero_le _
      grind

/-- S·m = R, with S the ratio of total costs, m = nw/nD, R = cD/cw.
The equality is purely algebraic. As ratios it applies to positive counts and costs. -/
theorem matched_identity (nD nw cD cw : Nat) :
    (nD * cD) * nw * cw = (nw * cw) * nD * cD := by
  ac_rfl

/-- Exact adjustment for extra costs per token hD and hw. The adjusted
saving equals S (1+hD/cD)/(1+hw/cw), with denominators cleared. -/
theorem overhead_identity (nD nw cD cw hD hw : Nat) :
    (nD * (cD + hD)) * ((nw * cw) * cD * (cw + hw)) =
      (nw * (cw + hw)) * ((nD * cD) * (cD + hD) * cw) := by
  ac_rfl

/-- Maximum narrow token count for a target saving sNum/sDen.
Use positive sNum, sDen and cw when interpreting this as a budget. -/
def allowance (sNum sDen nD cD cw : Nat) : Nat := (nD * cD * sDen) / (sNum * cw)

/-- The exact integer budget test, also valid for a non-integral target saving.
It is a cost comparison at specified token counts, independent of optimizer behavior. -/
theorem budget_iff {sNum cw : Nat} (sDen nD nw cD : Nat)
    (hs : 0 < sNum) (hc : 0 < cw) :
    nw ≤ allowance sNum sDen nD cD cw ↔ sNum * (nw * cw) ≤ nD * cD * sDen := by
  unfold allowance
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hs hc), show nw * (sNum * cw) = sNum * (nw * cw) by ac_rfl]

/-- Earlier dense threshold crossings can only shrink the narrow allowance. -/
theorem allowance_mono {nD nD' : Nat} (sNum sDen cD cw : Nat) (h : nD ≤ nD') :
    allowance sNum sDen nD cD cw ≤ allowance sNum sDen nD' cD cw :=
  Nat.div_le_div_right (Nat.mul_le_mul_right sDen (Nat.mul_le_mul_right cD h))

/-- Equal tokens per update cancel on both sides of the cost test. -/
theorem cancel_batch {batch : Nat} (h : 0 < batch) (sNum sDen tD tw cD cw : Nat) :
    sNum * (tw * batch * cw) ≤ tD * batch * cD * sDen ↔
      sNum * (tw * cw) ≤ tD * cD * sDen := by
  rw [show sNum * (tw * batch * cw) = batch * (sNum * (tw * cw)) by ac_rfl,
      show tD * batch * cD * sDen = batch * (tD * cD * sDen) by ac_rfl]
  exact ⟨fun h' => Nat.le_of_mul_le_mul_left h' h, Nat.mul_le_mul_left batch⟩

/-! ### Section 5. A constructed ten-trillion-parameter example -/

/-- The model and active parameter counts use a position table of length 178666. -/
theorem scale_parameters :
    parameters 333 178666 20000 50000 = 10^13 ∧
    parameters 333 178666 20000 12500 = 626875000000 := by decide

/-- The context length used for arithmetic is 4096. -/
theorem scale_costs :
    full 333 4096 20000 50000 = 60764380800000 ∧
    full 333 4096 20000 12500 = 3952345200000 := by decide

/-- R lies strictly between 15.374259 and 15.374260.
The break-even multiplier for a 5.13-fold target lies between 2.9969 and 2.9970. -/
theorem scale_ratios :
    let cD := full 333 4096 20000 50000
    let cw := full 333 4096 20000 12500
    15374259 * cw < 1000000 * cD ∧ 1000000 * cD < 15374260 * cw ∧
    29969 * 513 * cw < 10000 * 100 * cD ∧ 10000 * 100 * cD < 29970 * 513 * cw := by
  decide

/-- Sharp maximum for a 1000-fold reduction against a ten-trillion-token reference. -/
theorem scale_allowance :
    allowance 1000 1 (10^13) (full 333 4096 20000 50000)
      (full 333 4096 20000 12500) = 153742595155 := by decide

/-- The preceding number is an inclusive cutoff, not a rounded estimate. -/
theorem scale_cutoff (nw : Nat) :
    1000 * (nw * full 333 4096 20000 12500) ≤ 10^13 * full 333 4096 20000 50000 ↔
    nw ≤ 153742595155 := by
  simpa only [Nat.mul_one, scale_allowance] using
    (budget_iff (sNum := 1000) (cw := full 333 4096 20000 12500)
      1 (10^13) nw (full 333 4096 20000 50000) (by decide) (by decide)).symm

/-- The two conditional count tables have the same positive row and corpus totals. -/
theorem scale_count_tables :
    2 * 217003300 + (20000 - 2) * 3300 = 500000000 ∧
    407984601 + (20000 - 1) * 4601 = 500000000 ∧
    20000 * 500000000 = 10^13 := by decide

/-! ### Section 8. Shakespeare arithmetic, width 512 versus 16 -/

/-- The square-width ratio alone is 1024. -/
theorem nominal_ratio : (512 : Nat)^2 = 1024 * 16^2 := by decide

/-- Costs in the two accounting conventions with 2 blocks, 64 tokens and 65 symbols. -/
theorem shakespeare_costs :
    full 2 64 65 512 = 38734848 ∧ full 2 64 65 16 = 67680 ∧
    triangular 2 64 65 512 = 38347776 ∧ triangular 2 64 65 16 = 55584 := by decide

/-- Full attention gives 572.323 < R < 572.324 and triangular gives 689.906 < R < 689.907.
At a 1000-fold target the corresponding update fractions are these ratios divided by 1000. -/
theorem shakespeare_ratios :
    572323 * full 2 64 65 16 < 1000 * full 2 64 65 512 ∧
    1000 * full 2 64 65 512 < 572324 * full 2 64 65 16 ∧
    689906 * triangular 2 64 65 16 < 1000 * triangular 2 64 65 512 ∧
    1000 * triangular 2 64 65 512 < 689907 * triangular 2 64 65 16 := by decide

/-- For the two distinct recorded reference step counts the exact inclusive budgets
are obtained without rounding intermediate FLOP ratios. -/
theorem shakespeare_allowances :
    allowance 1000 1 250 (full 2 64 65 512) (full 2 64 65 16) = 143 ∧
    allowance 1000 1 225 (full 2 64 65 512) (full 2 64 65 16) = 128 ∧
    allowance 1000 1 250 (triangular 2 64 65 512) (triangular 2 64 65 16) = 172 ∧
    allowance 1000 1 225 (triangular 2 64 65 512) (triangular 2 64 65 16) = 155 := by decide

end Kineteq.Budget

/-!
# Positive probability rows and log loss
kineteq.ai research · Adaptive dimension shifting in language model training, §4.

The scalar estimate uses two applications of the mean value theorem to compare
exponential remainders. This avoids assuming a uniform lower bound for predictions.
-/
noncomputable section
namespace Kineteq.Loss
open Real Finset

/-- Exponential remainder after removing the tangent at the origin. -/
def remExp (t : ℝ) := exp t - 1 - t

theorem rem_nonneg (t : ℝ) : 0 ≤ remExp t := by
  unfold remExp
  linarith [add_one_le_exp t]

private theorem increases {f d : ℝ → ℝ} (diff : ∀ x, HasDerivAt f (d x) x)
    (pos : ∀ x, 0 ≤ x → 0 ≤ d x) (x : ℝ) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici _)
      (fun z _ => (diff z).continuousAt.continuousWithinAt)
      (fun z _ => (diff z).hasDerivWithinAt)
      (fun z hz => pos z (interior_subset hz))
  exact h (Set.left_mem_Ici) hx hx

private theorem lower_tangent {R t : ℝ} (ht : -R ≤ t) :
    remExp (-R) * t^2 ≤ remExp t * R^2 := by
  let f (u : ℝ) := remExp (u*t) * R^2 - remExp (u * -R) * t^2
  let d (u : ℝ) := (exp (u*t)*t-t) * R^2 - (exp (u * -R)*(-R)-(-R)) * t^2
  let dd (u : ℝ) := (exp (u*t)*t*t) * R^2 - (exp (u * -R)*(-R)*(-R)) * t^2
  have df (u : ℝ) : HasDerivAt f (d u) u := by
    have hu (v : ℝ) : HasDerivAt (fun z => z*v) v u := by
      simpa using (hasDerivAt_id' u).mul_const v
    exact ((((hu t).exp.sub_const 1).sub (hu t)).mul_const (R^2)).sub
      ((((hu (-R)).exp.sub_const 1).sub (hu (-R))).mul_const (t^2))
  have ddf (u : ℝ) : HasDerivAt d (dd u) u := by
    have hu (v : ℝ) : HasDerivAt (fun z => z*v) v u := by
      simpa using (hasDerivAt_id' u).mul_const v
    exact ((((hu t).exp.mul_const t).sub_const t).mul_const (R^2)).sub
      ((((hu (-R)).exp.mul_const (-R)).sub_const (-R)).mul_const (t^2))
  have hdd (u : ℝ) (hu : 0 ≤ u) : 0 ≤ dd u := by
    have h := mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hu)) (sq_nonneg (R*t))
    unfold dd
    linarith only [h]
  have hd (u : ℝ) (hu : 0 ≤ u) : 0 ≤ d u := by
    have h := increases ddf hdd u hu
    rw [show d 0 = 0 by simp [d]] at h
    exact h
  have h := increases df hd 1 (by norm_num)
  simp [f, remExp] at h
  unfold remExp
  linarith only [h]

/-- A truncated quadratic lower bound with the paper's coefficient.
The minimum is taken in energy units before division by the positive radius squared. -/
theorem truncated {R : ℝ} (hR : 0 < R) (t : ℝ) :
    remExp (-R) / R^2 * min (R^2) (t^2) ≤ remExp t := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR)]
  rcases le_total (-R) t with ht | ht
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (rem_nonneg _)).trans
      (lower_tangent ht)
  · have h : remExp (-R) ≤ remExp t := by
      have a := mul_le_mul_of_nonneg_right (add_one_le_exp (t - -R)) (exp_pos (-R)).le
      rw [← exp_add, sub_add_cancel] at a
      have b := mul_le_mul_of_nonpos_left (exp_le_one_iff.mpr (neg_nonpos.mpr hR.le))
        (sub_nonpos.mpr ht)
      unfold remExp
      linarith
    exact mul_le_mul h (min_le_left _ _) (by positivity) (rem_nonneg _)

/-- Negative expected log likelihood for one probability row. -/
def ce {J : Type} [Fintype J] (p q : J → ℝ) := -(∑ j, p j * log (q j))

/-- Normalization cancels the first two terms of the exponential remainder. -/
theorem identity {J : Type} [Fintype J] {p q : J → ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (sp : ∑ j, p j = 1) (sq : ∑ j, q j = 1) :
    ce p q - ce p p = ∑ j, p j * remExp (log (q j) - log (p j)) := by
  have h (j : J) :
      p j * remExp (log (q j) - log (p j)) =
      q j - p j - (p j * log (q j) - p j * log (p j)) := by
    rw [remExp, exp_sub, exp_log (hp j), exp_log (hq j)]
    have := hp j
    field_simp
  simp only [h, sum_sub_distrib, ce, sp, sq]
  ring

theorem sum_trunc {J : Type} [Fintype J] (d : J → ℝ) (R : ℝ) :
    min (R^2) (∑ j, d j ^ 2) ≤ ∑ j, min (R^2) (d j ^ 2) := by
  by_cases h : ∀ j, d j ^ 2 ≤ R^2
  · simpa only [min_eq_right (h _)] using
      (min_le_right (R^2) (∑ j, d j ^ 2))
  · push_neg at h
    obtain ⟨j, hj⟩ := h
    refine (min_le_left _ _).trans ?_
    have h' := single_le_sum (s := univ) (f := fun i => min (R^2) (d i ^ 2))
      (fun i _ => by positivity) (mem_univ j)
    simpa only [min_eq_left hj.le] using h'

/-- Any nonnegative residual bounded both by R² and by the raw squared log error
is a valid certificate, including the squared distance to a prediction subspace. -/
theorem row {J : Type} [Fintype J] {p q : J → ℝ} {a R z : ℝ}
    (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (sp : ∑ j, p j = 1) (sq : ∑ j, q j = 1)
    (ha : 0 ≤ a) (hmin : ∀ j, a ≤ p j) (hR : 0 < R)
    (cap : z ≤ R^2) (err : z ≤ ∑ j, (log (q j) - log (p j))^2) :
    a * (remExp (-R) / R^2) * z ≤ ce p q - ce p p := by
  rw [identity hp hq sp sq]
  have h := (le_min cap err).trans (sum_trunc (fun j => log (q j) - log (p j)) R)
  apply (mul_le_mul_of_nonneg_left h
    (mul_nonneg ha (div_nonneg (rem_nonneg _) (sq_nonneg _)))).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (truncated hR _) ha).trans
    (mul_le_mul_of_nonneg_right (hmin j) (rem_nonneg _))

end Kineteq.Loss

end

/-!
# The projection argument for accessible log loss
kineteq.ai research · Adaptive dimension shifting in language model training, §4.
-/

noncomputable section
namespace Kineteq.Geometry
open Kineteq.Loss Module Real Finset
open scoped InnerProductSpace
variable {I J : Type} [Fintype I] [Fintype J]

/-- Positive, normalized conditional distributions over a finite vocabulary. -/
structure Rows (I J : Type) [Fintype J] where
  prob : I → J → ℝ
  pos : ∀ i j, 0 < prob i j
  total : ∀ i, ∑ j, prob i j = 1

/-- Cross-entropy averaged using the supplied context weights. -/
def loss (mass : I → ℝ) (P Q : Rows I J) : ℝ :=
  ∑ i, mass i * ce (P.prob i) (Q.prob i)

/-- Weighted target rows, as in Y = diag(√(mass a)) B. -/
def weighted (mass a : I → ℝ) (B : I → EuclideanSpace ℝ J) (i : I) :
    EuclideanSpace ℝ J := √(mass i * a i) • B i

/-- Projection of a target row onto the orthogonal complement of any subspace
containing the comparison row. -/
theorem residual (S : Submodule ℝ (EuclideanSpace ℝ J)) (x y : EuclideanSpace ℝ J)
    (hy : y ∈ S) : ‖Sᗮ.orthogonalProjection x‖ ≤ ‖x - y‖ := by
  have h := Sᗮ.norm_orthogonalProjection_apply_le (x - y)
  rwa [map_sub, Submodule.orthogonalProjection_orthogonal_apply_eq_zero hy, sub_zero] at h

/-- The row theorem summed over arbitrary nonnegative context weights. The
comparison rows may use any gauge satisfying the squared-error condition. -/
theorem projected_loss (P Q : Rows I J) (mass a : I → ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (ha : ∀ i, 0 ≤ a i) (hmin : ∀ i j, a i ≤ P.prob i j)
    (R : ℝ) (hR : 0 < R) (B Z : I → EuclideanSpace ℝ J)
    (hB : ∀ i, ‖B i‖ ≤ R)
    (hZ : ∀ i, ‖B i - Z i‖ ^ 2 ≤ ∑ j, (log (Q.prob i j) - log (P.prob i j))^2)
    (S : Submodule ℝ (EuclideanSpace ℝ J)) (hS : ∀ i, Z i ∈ S) :
    remExp (-R) / R^2 * (∑ i, ‖Sᗮ.orthogonalProjection (weighted mass a B i)‖^2) ≤
      loss mass P Q - loss mass P P := by
  rw [loss, loss, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have cap := (Sᗮ.norm_orthogonalProjection_apply_le (B i)).trans (hB i)
  have herr := (pow_le_pow_left₀ (norm_nonneg _) (residual S (B i) (Z i) (hS i)) 2).trans
    (hZ i)
  have h := row (P.pos i) (Q.pos i) (P.total i) (Q.total i) (ha i) (hmin i) hR
      (pow_le_pow_left₀ (norm_nonneg _) cap 2) herr
  rw [weighted, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (mul_nonneg (hmass i) (ha i)), ← mul_sub]
  convert mul_le_mul_of_nonneg_left h (hmass i) using 1
  ring

/-- Center a real row by subtracting its coordinate mean. -/
def center (x : J → ℝ) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j => x j - (∑ l, x l) / Fintype.card J)

theorem center_sub (x y : J → ℝ) : center x - center y = center (x-y) := by
  ext j
  simp only [center, PiLp.sub_apply, PiLp.toLp_apply, Pi.sub_apply, sum_sub_distrib, sub_div]
  ring

theorem center_contract [Nonempty J] (x : J → ℝ) :
    ‖center x‖ ^ 2 ≤ ∑ j, x j ^ 2 := by
  let m := (∑ j, x j) / (Fintype.card J : ℝ)
  have hn : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have hm : m * Fintype.card J = ∑ j, x j := div_mul_cancel₀ _ hn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [center, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  change ∑ j, (x j - m) ^ 2 ≤ _
  simp_rw [show ∀ j, (x j - m)^2 = x j^2 - x j*(2*m) + m^2 by intro j; ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  have h : 0 ≤ (Fintype.card J : ℝ) * m ^ 2 := by positivity
  rw [← hm]
  linarith only [h]

/-- The row of the centered log matrix. -/
def logRow (P : Rows I J) (i : I) := center (fun j => log (P.prob i j))

omit [Fintype I] in
theorem log_error [Nonempty J] (P Q : Rows I J) (i : I) :
    ‖logRow P i - logRow Q i‖ ^ 2 ≤
      ∑ j, (log (Q.prob i j) - log (P.prob i j))^2 := by
  rw [norm_sub_rev, logRow, logRow, center_sub]
  exact center_contract _

/-- The natural rank convention is the dimension of the row span over ℝ. -/
def rowSpace (Q : Rows I J) := Submodule.span ℝ (Set.range (logRow Q))

/-- The analytic part of the spectral bound, before applying the tail estimate. -/
theorem centered_loss [Nonempty J] (P Q : Rows I J) (mass a : I → ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (ha : ∀ i, 0 ≤ a i) (hmin : ∀ i j, a i ≤ P.prob i j)
    (R : ℝ) (hR : 0 < R) (hB : ∀ i, ‖logRow P i‖ ≤ R) :
    remExp (-R) / R^2 *
      (∑ i, ‖(rowSpace Q)ᗮ.orthogonalProjection (weighted mass a (logRow P) i)‖ ^ 2)
        ≤ loss mass P Q - loss mass P P :=
  projected_loss P Q mass a hmass ha hmin R hR _ _ hB (log_error P Q) (rowSpace Q)
    (fun i => Submodule.subset_span ⟨i, rfl⟩)

end Kineteq.Geometry

end

/-!
# A spectral tail bound for orthogonal residuals
kineteq.ai research • Adaptive dimension shifting in language model training

The spectral hypothesis is a quadratic-form identity for all vectors in the
output space. It says the basis diagonalizes the Gram operator, with eigenvalues
equal to the squared singular values. The rank-constrained residual inequality
is derived here by Parseval and a finite weight budget argument.
-/

namespace Kineteq.Spectrum

open scoped InnerProductSpace
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Parseval on the projected space lets us compute the projection norm
using inner products between vectors in the ambient space. -/
theorem projected_parseval (S : Submodule ℝ (EuclideanSpace ℝ J))
    (x : EuclideanSpace ℝ J) :
    ‖S.orthogonalProjection x‖ ^ 2 =
      ∑ a, (inner ℝ x ((stdOrthonormalBasis ℝ S a : S) : EuclideanSpace ℝ J)) ^ 2 := by
  rw [← (stdOrthonormalBasis ℝ S).sum_sq_inner_left (S.orthogonalProjection x)]
  simp only [Submodule.inner_orthogonalProjection_eq_of_mem_right]

/-- Sum of squared lengths of projected basis vectors equals the dimension. -/
theorem projection_trace (S : Submodule ℝ (EuclideanSpace ℝ J))
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) :
    ∑ j, ‖S.orthogonalProjection (e j)‖ ^ 2 = (Module.finrank ℝ S : ℝ) := by
  simp_rw [projected_parseval S]
  rw [Finset.sum_comm]
  simp_rw [e.sum_sq_inner_right, Submodule.norm_coe, OrthonormalBasis.norm_eq_one]
  simp

/-- In a diagonalizing basis, projected energy is weighted spectral energy. -/
theorem projection_energy (Y : I → EuclideanSpace ℝ J)
    (S : Submodule ℝ (EuclideanSpace ℝ J))
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (Y i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    ∑ i, ‖S.orthogonalProjection (Y i)‖ ^ 2 =
      ∑ j, σ j ^ 2 * ‖S.orthogonalProjection (e j)‖ ^ 2 := by
  simp_rw [projected_parseval S]
  rw [Finset.sum_comm]
  simp_rw [hspec]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

variable [DecidableEq J]

/-- A feasible weight vector cannot capture more than the leading sum.
The separating value can be chosen zero if the tail is empty. -/
theorem top_budget (σ w : J → ℝ) (top : Finset J)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hbudget : ∑ j, w j ≤ (top.card : ℝ)) :
    ∑ j, σ j ^ 2 * w j ≤ ∑ j ∈ top, σ j ^ 2 := by
  obtain ⟨t, ht, hhi, hlo⟩ :
      ∃ t : ℝ, 0 ≤ t ∧ (∀ j ∈ top, t ≤ σ j ^ 2) ∧
        (∀ l ∈ topᶜ, σ l ^ 2 ≤ t) := by
    by_cases hne : (topᶜ : Finset J).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image topᶜ (fun l => σ l ^ 2) hne
      exact ⟨σ a ^ 2, sq_nonneg _, fun j hj => hsort j hj a (mem_compl.mp ha), hmax⟩
    · exact ⟨0, le_rfl, fun j _ => sq_nonneg _, fun l hl => False.elim (hne ⟨l, hl⟩)⟩
  have hmass : ∑ j ∈ topᶜ, w j ≤ ∑ j ∈ top, (1 - w j) := by
    rw [← Finset.sum_add_sum_compl top w] at hbudget
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have htail : ∑ j ∈ topᶜ, σ j ^ 2 * w j ≤
      ∑ j ∈ top, (σ j ^ 2 - σ j ^ 2 * w j) := by
    calc
      _ ≤ ∑ j ∈ topᶜ, t * w j :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlo j hj) (hw j).1
      _ = t * ∑ j ∈ topᶜ, w j := (Finset.mul_sum _ _ _).symm
      _ ≤ t * ∑ j ∈ top, (1 - w j) := mul_le_mul_of_nonneg_left hmass ht
      _ = ∑ j ∈ top, t * (1 - w j) := Finset.mul_sum _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [mul_sub, mul_one] using
          mul_le_mul_of_nonneg_right (hhi j hj) (sub_nonneg.mpr (hw j).2)
  rw [Finset.sum_sub_distrib] at htail
  rw [← Finset.sum_add_sum_compl top (fun j => σ j ^ 2 * w j)]
  linarith

/-- Any subspace of dimension at most k captures at most the leading energy. -/
theorem projection_head (Y : I → EuclideanSpace ℝ J)
    (S : Submodule ℝ (EuclideanSpace ℝ J)) (k : ℕ) (hdim : Module.finrank ℝ S ≤ k)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ)
    (top : Finset J) (hcard : top.card = k)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (Y i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    ∑ i, ‖S.orthogonalProjection (Y i)‖ ^ 2 ≤ ∑ j ∈ top, σ j ^ 2 := by
  rw [projection_energy Y S e σ hspec]
  apply top_budget σ (fun j => ‖S.orthogonalProjection (e j)‖ ^ 2) top hsort
  · intro j
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _)
      ((S.norm_orthogonalProjection_apply_le (e j)).trans_eq (e.norm_eq_one j))⟩
  · rw [projection_trace, hcard]
    exact Nat.cast_le.mpr hdim

/-- Every rank-k row-space approximation loses at least the singular tail.
The orthogonal residual is the least error available for this row space. -/
theorem projection_tail (Y : I → EuclideanSpace ℝ J)
    (S : Submodule ℝ (EuclideanSpace ℝ J)) (k : ℕ) (hdim : Module.finrank ℝ S ≤ k)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ)
    (top : Finset J) (hcard : top.card = k)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (Y i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    ∑ j ∈ topᶜ, σ j ^ 2 ≤ ∑ i, ‖Sᗮ.orthogonalProjection (Y i)‖ ^ 2 := by
  have hh := projection_head Y S k hdim e σ top hcard hsort hspec
  rw [projection_energy Y S e σ hspec] at hh
  rw [projection_energy Y Sᗮ e σ hspec]
  have htotal : ∑ j, σ j ^ 2 * ‖S.orthogonalProjection (e j)‖ ^ 2 +
      ∑ j, σ j ^ 2 * ‖Sᗮ.orthogonalProjection (e j)‖ ^ 2 = ∑ j, σ j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_add, ← Submodule.norm_sq_eq_add_norm_sq_projection, e.norm_eq_one, one_pow,
      mul_one]
  have hsplit := Finset.sum_add_sum_compl top (fun j => σ j ^ 2)
  linarith

end Kineteq.Spectrum

/-!
# Existence of spectral data for arbitrary finite row families
kineteq.ai research • Adaptive dimension shifting in language model training

The uncentered Gram operator is a finite sum of symmetric rank-one maps.
Diagonalizing this operator supplies the basis and the nonnegative singular
values used in the projection bound. Indexing by the output coordinates includes
the zero singular values in the case of a rectangular matrix with fewer rows.
-/

namespace Kineteq.Diagonal

open scoped InnerProductSpace
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- The operator v ↦ YᵀYv, with Y specified by its rows. -/
noncomputable def gram (Y : I → EuclideanSpace ℝ J) :
    EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun v := ∑ i, (inner ℝ (Y i) v) • Y i
  map_add' v w := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [real_inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Gram symmetry holds without assuming that the rows are independent. -/
theorem gram_symmetric (Y : I → EuclideanSpace ℝ J) :
    (gram Y).IsSymmetric := by
  intro x y
  change inner ℝ (∑ i, inner ℝ (Y i) x • Y i) y =
    inner ℝ x (∑ i, inner ℝ (Y i) y • Y i)
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (Y i) x, mul_comm]

/-- The quadratic form of the Gram operator is the sum of squared row scores. -/
theorem gram_quadratic (Y : I → EuclideanSpace ℝ J) (v : EuclideanSpace ℝ J) :
    inner ℝ (gram Y v) v = ∑ i, (inner ℝ (Y i) v) ^ 2 := by
  change inner ℝ (∑ i, inner ℝ (Y i) v • Y i) v = _
  simp only [sum_inner, real_inner_smul_left, pow_two]

/-- Diagonalize the Gram operator, prove nonnegativity at each unit eigenvector,
and take the real square roots to obtain the singular values. -/
theorem exists_spectral_basis (Y : I → EuclideanSpace ℝ J) :
    ∃ (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ),
      (∀ j, 0 ≤ σ j) ∧ ∀ v : EuclideanSpace ℝ J,
        ∑ i, (inner ℝ (Y i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2 := by
  have hT := gram_symmetric Y
  have hd : Module.finrank ℝ (EuclideanSpace ℝ J) = Fintype.card J :=
    finrank_euclideanSpace
  let idx := Fintype.equivFin J
  let e := (hT.eigenvectorBasis hd).reindex idx.symm
  let evals : J → ℝ := fun j => hT.eigenvalues hd (idx j)
  have heig (j : J) : gram Y (e j) = evals j • e j := by
    simp only [e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, evals]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hT.apply_eigenvectorBasis hd (idx j)
  have hpos (j : J) : 0 ≤ evals j := by
    have heq := gram_quadratic Y (e j)
    rw [heig, real_inner_smul_left, e.inner_eq_one, mul_one] at heq
    rw [heq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨e, fun j => Real.sqrt (evals j), fun j => Real.sqrt_nonneg _, ?_⟩
  intro v
  rw [← gram_quadratic, ← e.sum_inner_mul_inner (gram Y v) v]
  apply Finset.sum_congr rfl
  intro j _
  rw [hT v (e j), heig, real_inner_smul_right, real_inner_comm (e j) v,
    Real.sq_sqrt (hpos j)]
  ring

variable [DecidableEq J]

/-- Pick k leading directions, allowing ties in the spectrum. -/
theorem exists_top (σ : J → ℝ) (k : ℕ) (hk : k ≤ Fintype.card J) :
    ∃ top : Finset J, top.card = k ∧
      ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2 := by
  induction k with
  | zero => exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | succ k ih =>
    obtain ⟨s, hs, horder⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (sᶜ : Finset J).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, hs]
      exact Nat.sub_pos_of_lt (Nat.succ_le_iff.mp hk)
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image sᶜ (fun j => σ j ^ 2) hne
    refine ⟨insert a s, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp ha), hs]
    · intro j hj l hl
      have hls : l ∉ s := fun h => hl (Finset.mem_insert.mpr (.inr h))
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hmax l (Finset.mem_compl.mpr hls)
      · exact horder j hj' l hls

/-- The same spectral tail lower-bounds every admissible residual simultaneously.
Neither the basis nor the choice of leading coordinates depends on the subspace. -/
theorem exists_projection_tail (Y : I → EuclideanSpace ℝ J) (k : ℕ)
    (hk : k ≤ Fintype.card J) :
    ∃ (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J),
      (∀ j, 0 ≤ σ j) ∧
      (∀ v : EuclideanSpace ℝ J, ∑ i, (inner ℝ (Y i) v) ^ 2 =
        ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) ∧
      top.card = k ∧ (∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2) ∧
      ∀ S : Submodule ℝ (EuclideanSpace ℝ J), Module.finrank ℝ S ≤ k →
        ∑ j ∈ topᶜ, σ j ^ 2 ≤ ∑ i, ‖Sᗮ.orthogonalProjection (Y i)‖ ^ 2 := by
  obtain ⟨e, σ, hpos, hspec⟩ := exists_spectral_basis Y
  obtain ⟨top, hcard, hsort⟩ := exists_top σ k hk
  exact ⟨e, σ, top, hpos, hspec, hcard, hsort,
    fun S hdim => Spectrum.projection_tail Y S k hdim e σ top hcard hsort hspec⟩

end Kineteq.Diagonal

/-!
# Shared affine softmax heads and the spectral lower bound
kineteq.ai research · Adaptive dimension shifting in language model training, §4.

All context states are free variables. No training algorithm is assumed.
-/

noncomputable section
namespace Kineteq.Head
open Kineteq.Geometry Kineteq.Loss Kineteq.Spectrum Module Real Finset
open scoped InnerProductSpace
variable {I J : Type} [Fintype J] [Nonempty J] {w : ℕ}

/-- Shared weights and bias with one arbitrary hidden vector per context. -/
structure Affine (I J : Type) (w : ℕ) where
  U : I → Fin w → ℝ
  W : Fin w → J → ℝ
  bias : J → ℝ

def logits (A : Affine I J w) (i : I) : J → ℝ :=
  (∑ r, A.U i r • A.W r) + A.bias

def partition (A : Affine I J w) (i : I) := ∑ j, exp (logits A i j)

theorem partition_pos (A : Affine I J w) (i : I) : 0 < partition A i :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

/-- The actual normalized prediction. -/
def predict (A : Affine I J w) : Rows I J where
  prob := fun i j => exp (logits A i j) / partition A i
  pos := fun i j => div_pos (exp_pos _) (partition_pos A i)
  total := fun i => by
    rw [← Finset.sum_div]
    exact div_self (partition_pos A i).ne'

theorem log_predict (A : Affine I J w) (i : I) (j : J) :
    log ((predict A).prob i j) = logits A i j - log (partition A i) := by
  simp only [predict, Real.log_div (exp_pos _).ne' (partition_pos A i).ne', log_exp]

/-- The span of the w columns of the readout together with its bias. -/
def generators (A : Affine I J w) : Option (Fin w) → (J → ℝ)
  | none => A.bias
  | some r => A.W r

def spanHead (A : Affine I J w) := Submodule.span ℝ (Set.range (generators A))

omit [Fintype J] [Nonempty J] in
theorem spanHead_dim (A : Affine I J w) : finrank ℝ (spanHead A) ≤ w+1 := by
  simpa only [Fintype.card_option, Fintype.card_fin] using
    finrank_range_le_card (R := ℝ) (generators A)

omit [Fintype J] [Nonempty J] in
theorem logits_mem (A : Affine I J w) (i : I) : logits A i ∈ spanHead A := by
  apply Submodule.add_mem
  · exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨some r, rfl⟩))
  · exact Submodule.subset_span ⟨none, rfl⟩

def centering (J : Type) [Fintype J] : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun := center
  map_add' := by
    intro x y
    ext j
    simp only [center, PiLp.add_apply, PiLp.toLp_apply, Pi.add_apply,
      sum_add_distrib, add_div]
    ring
  map_smul' := by
    intro c x
    ext j
    simp only [center, PiLp.smul_apply, PiLp.toLp_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

theorem centered_logits (A : Affine I J w) (i : I) :
    logRow (predict A) i = centering J (logits A i) := by
  change center _ = center _
  have hn : (Fintype.card J : ℝ) ≠ 0 := by positivity
  ext j
  simp only [center, PiLp.toLp_apply, log_predict, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn]
  ring

/-- The centered log probability matrix has rank at most w+1. -/
theorem affine_rank (A : Affine I J w) : finrank ℝ (rowSpace (predict A)) ≤ w+1 := by
  have hs : rowSpace (predict A) ≤ (spanHead A).map (centering J) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨logits A i, logits_mem A i, (centered_logits A i).symm⟩
  exact (Submodule.finrank_mono hs).trans
    ((Submodule.finrank_map_le _ _).trans (spanHead_dim A))

/-- Adding a shift shared across all tokens costs at most one further direction. -/
def augmented (A : Affine I J w) : Option (Option (Fin w)) → (J → ℝ)
  | none => fun _ => 1
  | some a => generators A a

def liftRow (J : Type) : (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ J :=
  (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm.toLinearMap

def shiftedSpan (A : Affine I J w) :=
  (Submodule.span ℝ (Set.range (augmented A))).map (liftRow J)

omit [Nonempty J] in
theorem shifted_dim (A : Affine I J w) : finrank ℝ (shiftedSpan A) ≤ w+2 := by
  apply (Submodule.finrank_map_le _ _).trans
  simpa only [Fintype.card_option, Fintype.card_fin] using
    finrank_range_le_card (R := ℝ) (augmented A)

theorem shifted_mem (A : Affine I J w) (i : I) (c : ℝ) :
    (WithLp.toLp 2 (fun j => log ((predict A).prob i j) - c)) ∈ shiftedSpan A := by
  let T := Submodule.span ℝ (Set.range (augmented A))
  have h : spanHead A ≤ T := Submodule.span_mono (by
    rintro _ ⟨a, rfl⟩
    exact ⟨some a, rfl⟩)
  have h1 : (fun _ : J => (1 : ℝ)) ∈ T := Submodule.subset_span ⟨none, rfl⟩
  refine ⟨_, T.sub_mem (h (logits_mem A i)) (T.smul_mem (log (partition A i) + c) h1), ?_⟩
  ext j
  change logits A i j - ((log (partition A i) + c) * 1) = log ((predict A).prob i j) - c
  rw [log_predict]
  ring

variable [Fintype I] [DecidableEq J]

/-- Theorem 1. A diagonalizing basis specifies the squared singular values of the
weighted centered log matrix. The leading k indices can break ties arbitrarily. -/
theorem spectral_bound (P Q : Rows I J) (mass a : I → ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (ha : ∀ i, 0 ≤ a i) (hmin : ∀ i j, a i ≤ P.prob i j)
    (R : ℝ) (hR : 0 < R) (hB : ∀ i, ‖logRow P i‖ ≤ R)
    (k : ℕ) (hrank : finrank ℝ (rowSpace Q) ≤ k)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ)
    (top : Finset J) (hcard : top.card = k)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (weighted mass a (logRow P) i) v) ^ 2 =
      ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    (exp (-R) - 1 + R) / R^2 * (∑ j ∈ topᶜ, σ j ^ 2) ≤
      loss mass P Q - loss mass P P := by
  have ht := projection_tail _ (rowSpace Q) k hrank e σ top hcard hsort hspec
  rw [show exp (-R) - 1 + R = remExp (-R) by simp [remExp]]
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg (rem_nonneg _) (sq_nonneg _))).trans
    (centered_loss P Q mass a hmass ha hmin R hR hB)

end Kineteq.Head

end

/-!
# Two-sided gradient projection and attainment
kineteq.ai research · Adaptive dimension shifting in language model training, Appendix A.3

The rows of G are Euclidean vectors. S and L are the subspaces spanned by
the right and left orthonormal columns. The supplied spectral identity is
the same as in Spectrum. The choice of maximizing spaces is proved below.
-/

noncomputable section
namespace Kineteq.Gradient

open scoped InnerProductSpace
open Module Finset Kineteq.Spectrum
variable {I J : Type} [Fintype I] [Fintype J]

/-- A column of GV, where V is the standard orthonormal basis of S. -/
def col (G : I → EuclideanSpace ℝ J) (S : Submodule ℝ (EuclideanSpace ℝ J))
    (a : Fin (finrank ℝ S)) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => inner ℝ (G i) ((stdOrthonormalBasis ℝ S a : S) :
    EuclideanSpace ℝ J))

/-- Squared Frobenius norm of UᵀGV, expressed as a double sum. -/
def energy (G : I → EuclideanSpace ℝ J) (L : Submodule ℝ (EuclideanSpace ℝ I))
    (S : Submodule ℝ (EuclideanSpace ℝ J)) : ℝ :=
  ∑ a, ∑ b, (inner ℝ (col G S a) ((stdOrthonormalBasis ℝ L b : L) :
    EuclideanSpace ℝ I)) ^ 2

theorem energy_eq (G : I → EuclideanSpace ℝ J) (L : Submodule ℝ (EuclideanSpace ℝ I))
    (S : Submodule ℝ (EuclideanSpace ℝ J)) :
    energy G L S = ∑ a, ‖L.orthogonalProjection (col G S a)‖ ^ 2 := by
  simp_rw [projected_parseval]
  rfl

theorem columns_eq (G : I → EuclideanSpace ℝ J)
    (S : Submodule ℝ (EuclideanSpace ℝ J)) :
    ∑ a, ‖col G S a‖ ^ 2 = ∑ i, ‖S.orthogonalProjection (G i)‖ ^ 2 := by
  simp_rw [projected_parseval]
  simp only [EuclideanSpace.norm_sq_eq, col, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

/-- Left projection only reduces captured energy, irrespective of its dimension. -/
theorem left_contract (G : I → EuclideanSpace ℝ J) (L : Submodule ℝ (EuclideanSpace ℝ I))
    (S : Submodule ℝ (EuclideanSpace ℝ J)) :
    energy G L S ≤ ∑ i, ‖S.orthogonalProjection (G i)‖ ^ 2 := by
  rw [energy_eq, ← columns_eq G S]
  exact sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
    (L.norm_orthogonalProjection_apply_le (col G S a)) 2

private theorem keeps (L : Submodule ℝ (EuclideanSpace ℝ I))
    {v : EuclideanSpace ℝ I} (hv : v ∈ L) : ‖L.orthogonalProjection v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjection_apply,
    Submodule.starProjection_eq_self_iff.mpr hv]

/-- Pad a column span up to exactly r dimensions when some columns are dependent. -/
private theorem extend (L : Submodule ℝ (EuclideanSpace ℝ I)) (r : ℕ)
    (hL : finrank ℝ L ≤ r) (hr : r ≤ Fintype.card I) :
    ∃ T : Submodule ℝ (EuclideanSpace ℝ I), L ≤ T ∧ finrank ℝ T = r := by
  induction r, hL using Nat.le_induction with
  | base => exact ⟨L, le_rfl, rfl⟩
  | succ r _ ih =>
    obtain ⟨T,hLT,hd⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := T.exists_of_finrank_lt (by rw [finrank_euclideanSpace, hd]; omega)
    have hout : v ∉ T := by simpa using hv 1 one_ne_zero
    have hn : v ≠ 0 := fun he => hout (he ▸ T.zero_mem)
    let U := Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ I))
    have hU : finrank ℝ U = 1 := finrank_span_singleton hn
    have hlt : T < T ⊔ U := by
      refine lt_of_le_not_ge le_sup_left (fun h => hout ?_)
      exact (show U ≤ T from le_sup_right.trans h) (Submodule.mem_span_singleton_self v)
    refine ⟨T ⊔ U, hLT.trans hlt.le, ?_⟩
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T U
    omega

private theorem containing {K : Type} [Fintype K] (v : K → EuclideanSpace ℝ I)
    (r : ℕ) (hK : Fintype.card K ≤ r) (hr : r ≤ Fintype.card I) :
    ∃ T : Submodule ℝ (EuclideanSpace ℝ I), finrank ℝ T = r ∧ ∀ k, v k ∈ T := by
  obtain ⟨T,hT,hd⟩ := extend (Submodule.span ℝ (Set.range v)) r
    ((finrank_range_le_card v).trans hK) hr
  exact ⟨T,hd,fun k => hT (Submodule.subset_span ⟨k, rfl⟩)⟩

variable [DecidableEq J]

theorem upper (G : I → EuclideanSpace ℝ J) (L : Submodule ℝ (EuclideanSpace ℝ I))
    (S : Submodule ℝ (EuclideanSpace ℝ J))
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J)
    (hr : finrank ℝ S ≤ top.card)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (G i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    energy G L S ≤ ∑ j ∈ top, σ j ^ 2 :=
  (left_contract G L S).trans (projection_head G S _ hr e σ top rfl hsort hspec)

/-- Choose a right space containing the leading spectral vectors and a left
space containing all columns of GV. Zero singular values need no special case. -/
theorem attainable (G : I → EuclideanSpace ℝ J)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J)
    (hr : top.card ≤ Fintype.card I)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (G i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    ∃ (L : Submodule ℝ (EuclideanSpace ℝ I)) (S : Submodule ℝ (EuclideanSpace ℝ J)),
      finrank ℝ L = top.card ∧ finrank ℝ S = top.card ∧
      energy G L S = ∑ j ∈ top, σ j ^ 2 := by
  obtain ⟨S,ds,hS⟩ := containing (fun j : ↥top => e j) top.card
    (by simp) (card_le_univ top)
  obtain ⟨L,dl,hL⟩ := containing (col G S) top.card (by simp [ds]) hr
  refine ⟨L,S,dl,ds,le_antisymm (upper G L S e σ top ds.le hsort hspec) ?_⟩
  rw [energy_eq]
  simp_rw [fun a => keeps L (hL a)]
  rw [columns_eq, projection_energy G S e σ hspec]
  calc
    _ = ∑ j ∈ top, σ j ^ 2 * ‖S.orthogonalProjection (e j)‖ ^ 2 := by
      apply sum_congr rfl
      intro j hj
      have hv : e j ∈ S := hS ⟨j,hj⟩
      rw [keeps S hv, e.norm_eq_one, one_pow, mul_one]
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

omit [DecidableEq J] in
theorem total_energy (G : I → EuclideanSpace ℝ J)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (G i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    ∑ i, ‖G i‖ ^ 2 = ∑ j, σ j ^ 2 := by
  let T : Submodule ℝ (EuclideanSpace ℝ J) := ⊤
  have all (v : EuclideanSpace ℝ J) := keeps T (v := v) (Submodule.mem_top)
  have h := projection_energy G T e σ hspec
  simpa only [all, e.norm_eq_one, one_pow, mul_one] using h

/-- The optimal retained fraction for a gradient of positive energy. The set is
indexed by all pairs of subspaces of the specified common dimension. -/
theorem best_fraction (G : I → EuclideanSpace ℝ J)
    (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J)
    (hr : top.card ≤ Fintype.card I) (hG : 0 < ∑ i, ‖G i‖ ^ 2)
    (hsort : ∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2)
    (hspec : ∀ v : EuclideanSpace ℝ J,
      ∑ i, (inner ℝ (G i) v) ^ 2 = ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) :
    IsGreatest {c : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ I))
        (S : Submodule ℝ (EuclideanSpace ℝ J)),
        finrank ℝ L = top.card ∧ finrank ℝ S = top.card ∧
        c = energy G L S / ∑ i, ‖G i‖ ^ 2}
      ((∑ j ∈ top, σ j ^ 2) / ∑ j, σ j ^ 2) := by
  rw [← total_energy G e σ hspec]
  constructor
  · obtain ⟨L,S,dl,ds,he⟩ := attainable G e σ top hr hsort hspec
    exact ⟨L,S,dl,ds,by rw [he]⟩
  · rintro c ⟨L,S,_,ds,rfl⟩
    exact div_le_div_of_nonneg_right (upper G L S e σ top ds.le hsort hspec) hG.le

end Kineteq.Gradient

end

/-!
# Grouped softmax targets with final LayerNorm

kineteq.ai research · Adaptive dimension shifting in language model training, §4.1

There are m groups, each with g symbols. A context is represented by its group.
For necessity it suffices to restrict any larger population to one context per
group. Sufficiency is obtained by using that context's embedding for every symbol
of the group. The theorem concerns exact representability over the reals.
-/

noncomputable section
namespace Kineteq.LayerNorm

variable {m x g : ℕ}

/-- A centered hidden state must have at least m coordinates to realize m group
contrasts with a shared affine map, even allowing arbitrary row shifts. -/
theorem centered_width (hx : 0 < x) (hm : 0 < m)
    (y : Fin m → Fin x → ℝ) (w : Fin x → Fin m → ℝ) (b c : Fin m → ℝ)
    (gap : ℝ) (hg : gap ≠ 0)
    (hy : ∀ i, ∑ a, y i a = 0)
    (hs : ∀ i j, (∑ a, y i a * w a j) + b j =
      (if i = j then gap else 0) + c i) : m ≤ x := by
  let a₀ : Fin x := ⟨0, hx⟩
  let A : Matrix (Fin m) (Fin x) ℝ :=
    Matrix.of fun i a => y i a + if a₀ = a then 1 else 0
  let V : Matrix (Fin x) (Fin m) ℝ :=
    Matrix.of fun a j => w a j + (b j - w a₀ j)
  have hA (i : Fin m) : ∑ a, A i a = 1 := by
    simp [A, Finset.sum_add_distrib, hy]
  have hAV (i j : Fin m) :
      (∑ a, A i a * V a j) = (if i = j then gap else 0) + c i := by
    simp only [V, Matrix.of_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hA, one_mul]
    simp only [A, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    rw [← hs i j]
    ring
  let B : Matrix (Fin x) (Fin m) ℝ := Matrix.of fun a j =>
    ((m:ℝ)*V a j - (∑ k, V a k) + gap) / ((m:ℝ)*gap)
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ a, A i a * (∑ k, V a k)) = gap + m * c i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hAV]
      simp [Finset.sum_add_distrib]
    simp only [B, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hA, hsum]
    simp_rw [mul_left_comm (A i _) (m:ℝ)]
    rw [← Finset.mul_sum, hAV]
    split <;> field_simp <;> ring
  have hle := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [hAB, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

def mean (s : Fin x → ℝ) := (∑ a, s a) / (x:ℝ)
def variance (s : Fin x → ℝ) := (∑ a, (s a - mean s)^2) / (x:ℝ)

/-- Before the learned scale and bias. -/
def normRow (s : Fin x → ℝ) (ε : ℝ) (a : Fin x) :=
  (s a - mean s) / Real.sqrt (variance s + ε)

theorem normRow_centered (hx : 0 < x) (s : Fin x → ℝ) (ε : ℝ) :
    ∑ a, normRow s ε a = 0 := by
  have hx' : (x:ℝ) ≠ 0 := by positivity
  simp only [normRow, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp [mean, mul_div_cancel₀ _ hx']

abbrev Token (m g : ℕ) := Fin m × Fin g

def target (p q : ℝ) (i : Fin m) (j : Token m g) := if i = j.1 then p else q

def softmax (z : Token m g → ℝ) (j : Token m g) :=
  Real.exp (z j) / ∑ k, Real.exp (z k)

/-- Output weights include the learned LayerNorm scale. The shared bias includes
the effect of its shift. -/
def Fits (m g x : ℕ) (ε p q : ℝ) : Prop :=
  ∃ (s : Fin m → Fin x → ℝ) (w : Fin x → Token m g → ℝ) (b : Token m g → ℝ),
    ∀ i j, softmax (fun k => (∑ a, normRow (s i) ε a * w a k) + b k) j =
      target p q i j

theorem necessary (hm : 0 < m) (hg : 0 < g) (hx : 0 < x)
    {ε p q : ℝ} (hq : 0 < q) (hp : q < p) (h : Fits m g x ε p q) : m ≤ x := by
  obtain ⟨s,w,b,hfit⟩ := h
  let r : Fin g := ⟨0,hg⟩
  let z := fun i k => (∑ a, normRow (s i) ε a * w a k) + b k
  let D := fun i => ∑ k, Real.exp (z i k)
  have hgap : 0 < Real.log (p/q) := Real.log_pos ((one_lt_div hq).mpr hp)
  apply centered_width hx hm (fun i => normRow (s i) ε)
    (fun a j => w a (j,r)) (fun j => b (j,r)) (fun i => Real.log q + Real.log (D i))
    (Real.log (p/q)) hgap.ne' (fun i => normRow_centered hx (s i) ε)
  intro i j
  have hn : 0 < D i := by
    haveI : Nonempty (Token m g) := ⟨(j,r)⟩
    exact Finset.sum_pos (fun k _ => Real.exp_pos (z i k)) Finset.univ_nonempty
  have he := congrArg Real.log (hfit i (j,r))
  change Real.log (Real.exp (z i (j,r)) / D i) = Real.log (if i = j then p else q) at he
  rw [Real.log_div (Real.exp_ne_zero _) hn.ne', Real.log_exp] at he
  change z i (j,r) = _
  rw [Real.log_div (hq.trans hp).ne' hq.ne']
  split_ifs at * <;> linarith

/-- One-hot group indicator, padded with zero coordinates. -/
def unitRow (h : m ≤ x) (i : Fin m) (a : Fin x) : ℝ :=
  if Fin.castLE h i = a then 1 else 0

def embed (h : m ≤ x) (i : Fin m) (a : Fin x) : ℝ :=
  unitRow h i a - (∑ k, unitRow h k a) / m

theorem sum_embed (h : m ≤ x) (i : Fin m) : ∑ a, embed h i a = 0 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  simp only [embed, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [unitRow, div_self hm']

theorem unit_gram (h : m ≤ x) (i j : Fin m) :
    ∑ a, unitRow h i a * unitRow h j a = if i = j then 1 else 0 := by
  simp [unitRow, (Fin.castLE_injective h).eq_iff, eq_comm]

theorem unit_embed (h : m ≤ x) (i j : Fin m) :
    ∑ a, unitRow h i a * embed h j a = (if i = j then 1 else 0) - 1/(m:ℝ) := by
  simp only [embed, mul_sub, Finset.sum_sub_distrib, unit_gram,
    ← mul_div_assoc, ← Finset.sum_div]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [unit_gram]
  simp

theorem gram (h : m ≤ x) (i j : Fin m) :
    ∑ a, embed h i a * embed h j a = (if i = j then 1 else 0) - 1/(m:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  calc
    _ = ∑ a, (unitRow h i a - (∑ k, unitRow h k a) / m) * embed h j a := rfl
    _ = _ := by
      simp only [sub_mul, Finset.sum_sub_distrib, unit_embed, div_mul_eq_mul_div,
        ← Finset.sum_div]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [unit_embed]
      simp [Finset.sum_sub_distrib, mul_inv_cancel₀ hm']

theorem variance_embed (h : m ≤ x) (i : Fin m) :
    variance (embed h i) = (1 - 1/(m:ℝ)) / x := by
  simp [variance, mean, sum_embed, sq, gram]

/-- A shared LayerNorm gain suffices because the variance is the same in every
group. Both occurrences of the embedding use identical coordinates. -/
def gain (m x : ℕ) (ε gap : ℝ) :=
  gap * Real.sqrt ((1 - 1/(m:ℝ)) / x + ε)

theorem tied_score (h : m ≤ x) (i j : Fin m) {ε : ℝ} (hε : 0 < ε) (gap : ℝ) :
    ∑ a, normRow (embed h i) ε a * (gain m x ε gap * embed h j a) =
      (if i = j then gap else 0) - gap / m := by
  have hvar : 0 ≤ variance (embed h i) := by unfold variance; positivity
  have hd := (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos hvar hε)).ne'
  calc
    _ = gap * ∑ a, embed h i a * embed h j a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      unfold normRow gain
      rw [← variance_embed h i]
      have hzero : mean (embed h i) = 0 := by simp [mean, sum_embed]
      rw [hzero, sub_zero]
      field_simp
    _ = _ := by rw [gram]; split <;> ring

/-- A row contains g entries of mass p and (m*g - g) entries of mass q. -/
def Normalized (m g : ℕ) (p q : ℝ) := (g:ℝ)*p + ((m:ℝ)*g - g)*q = 1

theorem sum_target {p q : ℝ} (hn : Normalized m g p q) (i : Fin m) :
    ∑ j : Token m g, target p q i j = 1 := by
  have hrepr (j : Token m g) :
      target p q i j = (if i = j.1 then p-q else 0) + q := by
    unfold target; split <;> ring
  simp_rw [hrepr, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Token, Fintype.card_prod]
  unfold Normalized at hn
  linarith

theorem sufficient {ε p q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hp : q < p)
    (hn : Normalized m g p q) (h : m ≤ x) : Fits m g x ε p q := by
  let gap := Real.log (p/q)
  let C := Real.exp (-(gap/m)) / q
  have hC : C ≠ 0 := by dsimp [C]; positivity
  let w := fun a (j : Token m g) => gain m x ε gap * embed h j.1 a
  refine ⟨embed h, w, fun _ => 0, ?_⟩
  intro i j
  let z := fun k => (∑ a, normRow (embed h i) ε a * w a k) + 0
  have hexp (k : Token m g) : Real.exp (z k) = C * target p q i k := by
    dsimp only [z, w, C, target]
    rw [add_zero, tied_score h i k.1 hε, sub_eq_add_neg, Real.exp_add]
    split
    · rw [Real.exp_log (div_pos (hq.trans hp) hq)]; ring
    · rw [Real.exp_zero]; field_simp
  change Real.exp (z j) / (∑ k, Real.exp (z k)) = _
  simp_rw [hexp]
  rw [← Finset.mul_sum, sum_target hn, mul_one]
  field_simp

/-- Exact fit on the positive two-level source, with a real softmax and shared
affine readout after LayerNorm. This says nothing about how a fit is learned. -/
theorem exact_width (hm : 0 < m) (hg : 0 < g) (hx : 0 < x)
    {ε p q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hp : q < p)
    (hn : Normalized m g p q) : Fits m g x ε p q ↔ m ≤ x :=
  ⟨necessary hm hg hx hq hp, sufficient hε hq hp hn⟩

/-- Section 5.2 at the two exact frequency tables. The four claims concern
exact fit only. They do not compare a finite tolerance with the entropy. -/
theorem scale_cases {ε : ℝ} (hε : 0 < ε) :
    Fits 10000 2 50000 ε (217003300/500000000) (3300/500000000) ∧
    Fits 10000 2 12500 ε (217003300/500000000) (3300/500000000) ∧
    Fits 20000 1 50000 ε (407984601/500000000) (4601/500000000) ∧
    ¬ Fits 20000 1 12500 ε (407984601/500000000) (4601/500000000) := by
  have hpair (x : ℕ) (hx : 0 < x) :
      Fits 10000 2 x ε (217003300/500000000) (3300/500000000) ↔ 10000 ≤ x :=
    exact_width (by decide) (by decide) hx hε (by norm_num) (by norm_num)
      (by norm_num [Normalized])
  have hind (x : ℕ) (hx : 0 < x) :
      Fits 20000 1 x ε (407984601/500000000) (4601/500000000) ↔ 20000 ≤ x :=
    exact_width (by decide) (by decide) hx hε (by norm_num) (by norm_num)
      (by norm_num [Normalized])
  rw [hpair 50000 (by decide), hpair 12500 (by decide), hind 50000 (by decide),
    hind 12500 (by decide)]
  decide

end Kineteq.LayerNorm

end

/-!
# The grouped width floor persists in the zero-excess limit
kineteq.ai research · Adaptive dimension shifting in language model training, §4.1

We transform log rows into a matrix whose value at the target is the identity.
Every shared affine head on centered states forces this matrix to have rank at
most the hidden width. Its determinant stays nonzero near the target, even if
the hidden states, biases, and weights themselves have no finite limit.
-/

noncomputable section
namespace Kineteq.Closure

open Real Finset Filter Topology
open Kineteq.LayerNorm Kineteq.Geometry Kineteq.Loss
variable {m x g : ℕ}

/-- Remove each row shift and restore a shared offset so that the two-level
target maps to the identity matrix on group labels. -/
def restore (gap : ℝ) (L : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ((m:ℝ) * L i j - (∑ k, L i k) + gap) / ((m:ℝ) * gap)

/-- Factoring the restored logits through the centered hidden coordinates. -/
theorem rank_restore (hx : 0 < x) (L : Fin m → Fin m → ℝ)
    (y : Fin m → Fin x → ℝ) (w : Fin x → Fin m → ℝ) (b c : Fin m → ℝ)
    (gap : ℝ) (hy : ∀ i, ∑ a, y i a = 0)
    (hs : ∀ i j, (∑ a, y i a * w a j) + b j = L i j + c i) :
    (restore gap L).rank ≤ x := by
  let a₀ : Fin x := ⟨0, hx⟩
  let A : Matrix (Fin m) (Fin x) ℝ :=
    Matrix.of fun i a => y i a + if a₀ = a then 1 else 0
  let V : Matrix (Fin x) (Fin m) ℝ :=
    Matrix.of fun a j => w a j + (b j - w a₀ j)
  have hA (i : Fin m) : ∑ a, A i a = 1 := by
    simp [A, Finset.sum_add_distrib, hy]
  have hAV (i j : Fin m) :
      (∑ a, A i a * V a j) = L i j + c i := by
    simp only [V, Matrix.of_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hA, one_mul]
    simp only [A, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    rw [← hs i j]
    ring
  let B : Matrix (Fin x) (Fin m) ℝ := Matrix.of fun a j =>
    ((m:ℝ)*V a j - (∑ k, V a k) + gap) / ((m:ℝ)*gap)
  have hAB : A * B = restore gap L := by
    ext i j
    rw [Matrix.mul_apply]
    have hsum : (∑ a, A i a * (∑ k, V a k)) = (∑ k, L i k) + m * c i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hAV]
      simp [Finset.sum_add_distrib]
    simp only [B, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div,
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hA, hsum]
    simp_rw [mul_left_comm (A i _) (m:ℝ)]
    rw [← Finset.mul_sum, hAV, restore, Matrix.of_apply]
    ring
  rw [← hAB]
  simpa only [Fintype.card_fin] using
    (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

/-- The transformed target has determinant one. -/
theorem restore_target (hm : 0 < m) {gap : ℝ} (hp : gap ≠ 0) (base : ℝ) :
    restore gap (fun i j : Fin m => (if i = j then gap else 0) + base) = 1 := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  ext i j
  rw [restore, Matrix.of_apply, Matrix.one_apply]
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split <;> field_simp <;> ring

/-- Entrywise convergence is enough, with no bound on the sequence of parameters. -/
theorem width_from_entries (hm : 0 < m) {gap : ℝ} (hp : gap ≠ 0) (base : ℝ)
    (L : ℕ → Fin m → Fin m → ℝ)
    (hr : ∀ n, (restore gap (L n)).rank ≤ x)
    (hl : ∀ i j, Tendsto (fun n => L n i j) atTop
      (𝓝 ((if i = j then gap else 0) + base))) : m ≤ x := by
  let Z := fun i j : Fin m => (if i = j then gap else 0) + base
  have hc : Continuous (fun z : Fin m → Fin m → ℝ => (restore gap z).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [restore, Matrix.of_apply]
    fun_prop
  have hlim : Tendsto L atTop (𝓝 Z) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hl i j
  have hdet : (restore gap Z).det ≠ 0 := by
    rw [show restore gap Z = 1 from restore_target hm hp base, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨n, hn⟩ := (((hc.tendsto Z).comp hlim).eventually_ne hdet).exists
  have hunit : IsUnit (restore gap (L n)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have h := hr n
  rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin] at h
  exact h

section LossLimit
variable {I J : Type} [Fintype I] [Fintype J]

/-- Every positive-weight log entry admits a truncated squared-error bound. -/
theorem entry_bound (P Q : Rows I J) (mass : I → ℝ) (hw : ∀ i, 0 < mass i)
    (i : I) (j : J) :
    (mass i * P.prob i j * remExp (-1)) *
      min 1 ((log (Q.prob i j) - log (P.prob i j)) ^ 2) ≤ loss mass P Q - loss mass P P := by
  let d := fun u v => log (Q.prob u v) - log (P.prob u v)
  let f := fun u v => P.prob u v * remExp (d u v)
  have hf (u v) : 0 ≤ f u v := mul_nonneg (P.pos u v).le (rem_nonneg _)
  have hrow (u : I) :
      mass u * ce (P.prob u) (Q.prob u) - mass u * ce (P.prob u) (P.prob u) =
        mass u * (∑ v, f u v) := by
    rw [← mul_sub, Loss.identity (P.pos u) (Q.pos u) (P.total u) (Q.total u)]
  rw [loss, loss, ← Finset.sum_sub_distrib]
  simp_rw [hrow]
  have hsingle := Finset.single_le_sum
    (s := Finset.univ) (f := fun u => mass u * (∑ v, f u v))
    (fun u _ => mul_nonneg (hw u).le (Finset.sum_nonneg fun v _ => hf u v))
    (Finset.mem_univ i)
  apply le_trans _ hsingle
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  apply le_trans _ (Finset.single_le_sum (s := Finset.univ) (f := f i)
    (fun v _ => hf i v) (Finset.mem_univ j))
  apply mul_le_mul_of_nonneg_left _ (P.pos i j).le
  simpa only [one_pow, div_one] using (truncated (by norm_num : (0:ℝ) < 1) (d i j))

/-- Convergence in mean log loss to entropy forces entrywise log convergence.
There is no shared lower bound on the predictions. -/
theorem log_convergence (P : Rows I J) (Q : ℕ → Rows I J)
    (mass : I → ℝ) (hw : ∀ i, 0 < mass i)
    (h : Tendsto (fun n => loss mass P (Q n)) atTop (𝓝 (loss mass P P)))
    (i : I) (j : J) :
    Tendsto (fun n => log ((Q n).prob i j)) atTop (𝓝 (log (P.prob i j))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  let c := mass i * P.prob i j * remExp (-1)
  have hrem : 0 < remExp (-1) := by
    unfold remExp
    linarith [exp_pos (-1)]
  have hc : 0 < c := mul_pos (mul_pos (hw i) (P.pos i j)) hrem
  have htol : 0 < c * min 1 (δ ^ 2) := by positivity
  filter_upwards [h.eventually_lt_const (lt_add_of_pos_right (loss mass P P) htol)] with n hn
  have hbound := (entry_bound P (Q n) mass hw i j).trans_lt
    (show loss mass P (Q n) - loss mass P P < c * min 1 (δ ^ 2) by linarith)
  have hs := (mul_lt_mul_iff_right₀ hc).mp hbound
  rcases min_lt_iff.mp hs with hbad | hsmall
  · exact False.elim ((not_lt.mpr (min_le_left _ _)) hbad)
  · rw [Real.dist_eq]
    simpa only [abs_of_pos hδ] using sq_lt_sq.mp (hsmall.trans_le (min_le_right _ _))

end LossLimit

/-- A single width-x normalized head, possibly changing with n. -/
def IsHead (x : ℕ) (Q : Rows (Fin m) (Token m g)) : Prop :=
  ∃ (s : Fin m → Fin x → ℝ) (w : Fin x → Token m g → ℝ) (b : Token m g → ℝ) (ε : ℝ),
    ∀ i j, softmax (fun k => (∑ a, normRow (s i) ε a * w a k) + b k) j = Q.prob i j

theorem rank_head (hx : 0 < x) {Q : Rows (Fin m) (Token m g)} (h : IsHead x Q)
    (r : Fin g) (gap : ℝ) :
    (restore gap (fun i j => log (Q.prob i (j,r)))).rank ≤ x := by
  obtain ⟨s,w,b,ε,hQ⟩ := h
  let z := fun i k => (∑ a, normRow (s i) ε a * w a k) + b k
  let D := fun i => ∑ k, Real.exp (z i k)
  apply rank_restore hx _ (fun i => normRow (s i) ε) (fun a j => w a (j,r))
    (fun j => b (j,r)) (fun i => log (D i)) gap (fun i => normRow_centered hx (s i) ε)
  intro i j
  have hn : 0 < D i := by
    haveI : Nonempty (Token m g) := ⟨(j,r)⟩
    exact Finset.sum_pos (fun k _ => Real.exp_pos (z i k)) Finset.univ_nonempty
  rw [← hQ]
  change z i (j,r) = log (exp (z i (j,r)) / D i) + log (D i)
  rw [Real.log_div (Real.exp_ne_zero _) hn.ne', Real.log_exp, sub_add_cancel]

/-- The grouped width floor holds for any sequence approaching the entropy,
including the uniform mean and every strictly positive context weighting. -/
theorem necessary_limit (hm : 0 < m) (hg : 0 < g) (hx : 0 < x)
    {p q : ℝ} (hq : 0 < q) (hp : q < p)
    (P : Rows (Fin m) (Token m g)) (hP : ∀ i j, P.prob i j = target p q i j)
    (Q : ℕ → Rows (Fin m) (Token m g)) (hQ : ∀ n, IsHead x (Q n))
    (mass : Fin m → ℝ) (hw : ∀ i, 0 < mass i)
    (hl : Tendsto (fun n => loss mass P (Q n)) atTop (𝓝 (loss mass P P))) :
    m ≤ x := by
  let r : Fin g := ⟨0,hg⟩
  have hgap : 0 < log (p / q) := Real.log_pos ((one_lt_div hq).mpr hp)
  refine width_from_entries hm hgap.ne' (log q)
    (fun n i j => log ((Q n).prob i (j,r))) (fun n => rank_head hx (hQ n) r _) ?_
  intro i j
  have heq : (if i = j then log (p/q) else 0) + log q = log (P.prob i (j,r)) := by
    rw [hP, target, Real.log_div (hq.trans hp).ne' hq.ne']
    by_cases he : i = j <;> simp [he]
  rw [heq]
  exact log_convergence P Q mass hw hl i (j,r)

end Kineteq.Closure

end

/-!
# Adaptive dimension shifting in language model training
## Log-loss thresholds for the two constructed sources

kineteq.ai research

Section 5 uses 20,000 symbols and 500,000,000 observations per context.
This file evaluates the row entropies and the individual-symbol obstruction
over the reals. Each decimal in a proposition denotes an exact rational.

For an independent check of the paper's numerical verifier, we bound
exp(a/16) by Taylor's theorem, raise the endpoints to the sixteenth
power and use log z ≤ z − 1 at z = p exp(a) and at its reciprocal.
No decimal approximation to a transcendental number is assumed.

These are statements about explicit functions of the constructed counts.
Application to a model's loss additionally needs the representation and
spectral arguments in Section 4.
-/

namespace Kineteq.Scale

open Real

noncomputable section

/-- Entropy of a row with g occurrences of p and 20000 − g occurrences of q. -/
def rowEntropy (g p q : ℝ) : ℝ :=
  -(g * p) * log p - (20000 - g) * q * log q

/-- The single-symbol corollary at vocabulary 20,000 and affine width 12,500. -/
def obstruction (p q : ℝ) : ℝ :=
  ((20000 - 12500 - 2) / 20000) * q *
    (log (p / q) - 1 + exp (-(log (p / q))))

/-- The same-group and other-group probabilities in the individual source. -/
def individualP : ℝ := 407984601 / 500000000
def individualQ : ℝ := 4601 / 500000000

/-- The corresponding probabilities when each group contains two symbols. -/
def pairedP : ℝ := 217003300 / 500000000
def pairedQ : ℝ := 3300 / 500000000

/-- Both rows are normalized with a positive probability gap. -/
theorem valid_rows :
    0 < individualQ ∧ individualQ < individualP ∧
    individualP + 19999 * individualQ = 1 ∧
    0 < pairedQ ∧ pairedQ < pairedP ∧ 2 * pairedP + 19998 * pairedQ = 1 := by
  norm_num [individualP, individualQ, pairedP, pairedQ]

/-- A certificate for the negative log probability. Both residual bounds are
checked by rational inequalities once the interval for the exponential is supplied. -/
theorem log_certificate {p a lo hi ε : ℝ}
    (hp : 0 < p) (hlo : 0 ≤ lo)
    (he : lo < exp (a / 16) ∧ exp (a / 16) < hi)
    (hl : 1 < (1 + ε) * (p * lo ^ 16)) (hε : 0 < 1 + ε)
    (hu : p * hi ^ 16 < 1 + ε) :
    a - ε < -log p ∧ -log p < a + ε := by
  have id16 : exp a = exp (a / 16) ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hz : 0 < p * exp a := mul_pos hp (Real.exp_pos _)
  have hlow : (p * exp a)⁻¹ < 1 + ε := by
    apply (inv_lt_iff_one_lt_mul₀ hz).2
    rw [id16]
    exact hl.trans (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he.1 hlo (by decide : 16 ≠ 0)) hp) hε)
  have hhigh : p * exp a < 1 + ε := by
    rw [id16]
    exact (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ he.2 (Real.exp_pos _).le (by decide : 16 ≠ 0)) hp).trans hu
  have h₁ := Real.log_le_sub_one_of_pos hz
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h₂
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at h₁ h₂
  constructor <;> linarith only [h₁, h₂, hlow, hhigh]

-- Evaluate the first sixteen Taylor terms and the remainder by rational arithmetic.
local macro "bound_exp16 " a:term : tactic =>
  `(tactic| (
    have h := Real.exp_bound (x := $a / 16) (by norm_num) (n := 16) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    rw [abs_le] at h
    constructor <;> linarith only [h]))

set_option maxHeartbeats 1000000 in
theorem individual_p_log :
    0.203378667377 - 0.00000000001 < -log individualP ∧
    -log individualP < 0.203378667377 + 0.00000000001 := by
  apply log_certificate (lo := 1.0127922969796) (hi := 1.0127922969798)
  · norm_num [individualP]
  · norm_num
  · bound_exp16 0.203378667377
  all_goals norm_num [individualP]

set_option maxHeartbeats 1000000 in
theorem individual_q_log :
    11.596089706231 - 0.00000000001 < -log individualQ ∧
    -log individualQ < 11.596089706231 + 0.00000000001 := by
  apply log_certificate (lo := 2.0642265550504) (hi := 2.0642265550506)
  · norm_num [individualQ]
  · norm_num
  · bound_exp16 11.596089706231
  all_goals norm_num [individualQ]

set_option maxHeartbeats 1000000 in
theorem paired_p_log :
    0.834695537624 - 0.00000000001 < -log pairedP ∧
    -log pairedP < 0.834695537624 + 0.00000000001 := by
  apply log_certificate (lo := 1.0535532208345) (hi := 1.0535532208347)
  · norm_num [pairedP]
  · norm_num
  · bound_exp16 0.834695537624
  all_goals norm_num [pairedP]

set_option maxHeartbeats 1000000 in
theorem paired_q_log :
    11.928440908932 - 0.00000000001 < -log pairedQ ∧
    -log pairedQ < 11.928440908932 + 0.00000000001 := by
  apply log_certificate (lo := 2.1075529956808) (hi := 2.1075529956810)
  · norm_num [pairedQ]
  · norm_num
  · bound_exp16 11.928440908932
  all_goals norm_num [pairedQ]

/-- The paired entropy rounds to 2.298923489 at nine decimal places. -/
theorem paired_entropy :
    2.2989234891 < rowEntropy 2 pairedP pairedQ ∧
    rowEntropy 2 pairedP pairedQ < 2.2989234893 := by
  have hp := paired_p_log
  have hq := paired_q_log
  unfold rowEntropy
  unfold pairedP pairedQ at *
  constructor <;> linarith only [hp, hq]

/-- The individual entropy rounds to 2.299988371 at nine decimal places. -/
theorem individual_entropy :
    2.2999883712 < rowEntropy 1 individualP individualQ ∧
    rowEntropy 1 individualP individualQ < 2.2999883713 := by
  have hp := individual_p_log
  have hq := individual_q_log
  unfold rowEntropy
  unfold individualP individualQ at *
  constructor <;> linarith only [hp, hq]

/-- The additive term from the single-symbol corollary, including exp(−λ). -/
theorem individual_obstruction :
    0.0000358531231 < obstruction individualP individualQ ∧
    obstruction individualP individualQ < 0.0000358531232 := by
  have hp := individual_p_log
  have hq := individual_q_log
  have ppos : 0 < individualP := by norm_num [individualP]
  have qpos : 0 < individualQ := by norm_num [individualQ]
  unfold obstruction
  rw [Real.exp_neg, Real.exp_log (div_pos ppos qpos), Real.log_div ppos.ne' qpos.ne']
  unfold individualP individualQ at *
  constructor <;> linarith only [hp, hq]

/-- The value of the lower-bound expression strictly exceeds 2.300024224. -/
theorem individual_sum :
    2.300024224 < rowEntropy 1 individualP individualQ + obstruction individualP individualQ ∧
    rowEntropy 1 individualP individualQ + obstruction individualP individualQ < 2.300024225 := by
  constructor <;> linarith only [individual_entropy, individual_obstruction]

/-- Exact threshold comparison for the values of the formulas in Section 5. -/
theorem threshold_separation :
    rowEntropy 2 pairedP pairedQ < 23 / 10 ∧
    rowEntropy 1 individualP individualQ < 23 / 10 ∧
    23 / 10 < rowEntropy 1 individualP individualQ + obstruction individualP individualQ := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [paired_entropy]
  · linarith only [individual_entropy]
  · linarith only [individual_sum]

end

end Kineteq.Scale

/-!
# A loss barrier for the individual-symbol source
kineteq.ai research · Adaptive dimension shifting in language model training, §§4–5.

The proof counts the constant logit direction explicitly. The target after
shifting by log q is a scaled orthonormal basis, so projection trace gives
the corollary without computing the singular vectors of a 20,000² matrix.
-/
noncomputable section
namespace Kineteq.Individual
open Kineteq.Head Kineteq.Geometry Kineteq.Loss Kineteq.Spectrum Kineteq.Scale
open Module Real Finset
open scoped InnerProductSpace
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {w : ℕ}

def uniform (J : Type) [Fintype J] (_ : J) := 1 / (Fintype.card J : ℝ)

omit [Nonempty J] in
theorem diagonal_sum (i : J) (p q : ℝ) :
    (∑ j : J, if j = i then p else q) = p + ((Fintype.card J : ℝ) - 1) * q := by
  have h (j : J) : (if j = i then p else q) = (if j = i then p-q else 0) + q := by
    split <;> ring
  simp_rw [h, sum_add_distrib]
  simp
  ring

/-- Each row has p on the diagonal and q on every other symbol. -/
def source (J : Type) [Fintype J] [DecidableEq J] {p q : ℝ} (hq : 0 < q) (hp : q < p)
    (hn : p + ((Fintype.card J : ℝ) - 1) * q = 1) : Rows J J where
  prob := fun i j => if j = i then p else q
  pos := fun _ _ => by split; exact hq.trans hp; exact hq
  total := fun i => (diagonal_sum i p q).trans hn

theorem source_entropy {p q : ℝ} (hq : 0 < q) (hp : q < p)
    (hn : p + ((Fintype.card J : ℝ) - 1) * q = 1) :
    loss (uniform J) (source J hq hp hn) (source J hq hp hn) =
      -p * log p - (Fintype.card J - 1 : ℝ) * q * log q := by
  have rowH (i : J) : ce ((source J hq hp hn).prob i) ((source J hq hp hn).prob i) =
      -(p * log p + (Fintype.card J - 1 : ℝ) * (q * log q)) := by
    unfold ce
    rw [← diagonal_sum i]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [source]
    split <;> rfl
  unfold loss
  simp_rw [rowH, uniform]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card J := by positivity
  field_simp
  ring

/-- Uniform symbol probabilities over contexts. The quantity (V − w − 2)
is truncated at zero by natural subtraction, so all widths are covered. -/
theorem single_symbol (A : Affine J J w) {p q : ℝ} (hq : 0 < q) (hp : q < p)
    (hn : p + ((Fintype.card J : ℝ) - 1) * q = 1) :
    ((↑(Fintype.card J - (w + 2)) : ℝ) / (Fintype.card J : ℝ)) * q *
        (log (p/q) - 1 + exp (-(log (p/q)))) ≤
      loss (uniform J) (source J hq hp hn) (predict A) -
        loss (uniform J) (source J hq hp hn) (source J hq hp hn) := by
  let P := source J hq hp hn
  let Q := predict A
  let t := log (p/q)
  have ht : 0 < t := Real.log_pos ((one_lt_div hq).mpr hp)
  let B : J → EuclideanSpace ℝ J := fun i => t • (EuclideanSpace.basisFun J ℝ i)
  let Z : J → EuclideanSpace ℝ J := fun i =>
    WithLp.toLp 2 (fun j => log (Q.prob i j) - log q)
  have hB (i : J) : ‖B i‖ ≤ t := by
    simp [B, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hf (i j : J) : B i j = log (P.prob i j) - log q := by
    simp only [B, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single_apply, P, source]
    split
    · simpa only [mul_one] using log_div (hq.trans hp).ne' hq.ne'
    · ring
  have herr (i : J) : ‖B i - Z i‖ ^ 2 ≤ ∑ j, (log (Q.prob i j) - log (P.prob i j))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine le_of_eq (sum_congr rfl ?_)
    intro j _
    rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hf]
    simp only [Z, PiLp.toLp_apply]
    ring
  have hmin (i j : J) : q ≤ P.prob i j := by
    simp only [P, source]
    split
    · exact hp.le
    · exact le_rfl
  let S := shiftedSpan A
  have H := projected_loss P Q (uniform J) (fun _ => q)
    (fun _ => by unfold uniform; positivity) (fun _ => hq.le) hmin t ht B Z hB herr S
    (fun i => shifted_mem A i (log q))
  have hw (i : J) :
      ‖Sᗮ.orthogonalProjection (weighted (uniform J) (fun _ => q) B i)‖^2 =
        ((1 / (Fintype.card J : ℝ)) * q * t^2) *
        ‖Sᗮ.orthogonalProjection (EuclideanSpace.basisFun J ℝ i)‖^2 := by
    simp only [weighted, uniform, B, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (by positivity)]
    ring
  simp_rw [hw] at H
  rw [← Finset.mul_sum, projection_trace] at H
  have hdim : Fintype.card J - (w+2) ≤ finrank ℝ Sᗮ := by
    have h := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at h
    have hd : finrank ℝ S ≤ w+2 := shifted_dim A
    omega
  apply le_trans _ H
  have fac : 0 ≤ remExp (-t) / t^2 * (1 / (Fintype.card J : ℝ) * q * t^2) :=
    mul_nonneg (div_nonneg (rem_nonneg _) (sq_nonneg _)) (by positivity)
  rw [← mul_assoc (remExp (-t) / t^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdim) fac)
  change _ * (t - 1 + exp (-t)) ≤ _
  apply le_of_eq
  unfold remExp
  field_simp
  ring

/-- The quantitative obstruction includes *all* real states, weights and biases.
Every width-12500 head on the individual source exceeds 2.300024224 nats. -/
theorem narrow_barrier (A : Affine (Fin 20000) (Fin 20000) 12500) :
    2.300024224 < loss (uniform (Fin 20000))
      (source (Fin 20000) (p := individualP) (q := individualQ)
        (by norm_num [individualQ]) (by norm_num [individualP, individualQ])
        (by norm_num [individualP, individualQ])) (predict A) := by
  have hq : 0 < individualQ := by norm_num [individualQ]
  have hp : individualQ < individualP := by norm_num [individualQ, individualP]
  have hn : individualP + ((Fintype.card (Fin 20000) : ℝ) - 1) * individualQ = 1 := by
    norm_num [individualQ, individualP]
  have h := single_symbol A hq hp hn
  rw [source_entropy] at h
  have hl := individual_sum.1
  unfold obstruction rowEntropy at hl
  rw [Fintype.card_fin] at h
  norm_num only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] at h
  linarith only [h, hl]

end Kineteq.Individual

end

/-!
# Loss changes at channel exchanges
kineteq.ai research · Adaptive dimension shifting in language model training, §§7–8.

The softmax identity is exact for any finite logit change. The trajectory
identity requires the same monitored objective at every recorded point.
The signed loss change at a switch need not be positive, even though the
KL divergence is nonnegative.
-/

noncomputable section
namespace Kineteq.Switch
open Real Finset Kineteq.Loss

section Shock
variable {J : Type} [Fintype J] [Nonempty J]

/-- Normalize a finite logit vector over a nonempty alphabet. -/
def softmax (z : J → ℝ) (j : J) : ℝ := exp (z j) / ∑ k, exp (z k)

theorem normalizer_pos (z : J → ℝ) : 0 < ∑ j, exp (z j) :=
  Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem softmax_pos (z : J → ℝ) (j : J) : 0 < softmax z j :=
  div_pos (exp_pos _) (normalizer_pos z)

theorem softmax_total (z : J → ℝ) : ∑ j, softmax z j = 1 := by
  simp only [softmax, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (normalizer_pos z).ne'

theorem log_softmax (z : J → ℝ) (j : J) :
    log (softmax z j) = z j - log (∑ k, exp (z k)) := by
  rw [softmax, log_div (exp_pos _).ne' (normalizer_pos z).ne', log_exp]

/-- KL divergence from the pre-exchange prediction to the post-exchange prediction. -/
def divergence (z d : J → ℝ) : ℝ :=
  ∑ j, softmax z j * log (softmax z j / softmax (z + d) j)

theorem divergence_eq (z d : J → ℝ) :
    divergence z d = ce (softmax z) (softmax (z + d)) - ce (softmax z) (softmax z) := by
  have h (j : J) := Real.log_div (softmax_pos z j).ne' (softmax_pos (z + d) j).ne'
  simp only [divergence, h, mul_sub, sum_sub_distrib, ce]
  ring

/-- The KL term is a positive-weighted sum of exponential remainders. -/
theorem divergence_nonneg (z d : J → ℝ) : 0 ≤ divergence z d := by
  rw [divergence_eq, Kineteq.Loss.identity (softmax_pos z) (softmax_pos (z + d))
    (softmax_total z) (softmax_total (z + d))]
  exact sum_nonneg fun j _ => mul_nonneg (softmax_pos z j).le (rem_nonneg _)

/-- Cross-entropy in logit coordinates, valid also for targets with zero entries. -/
theorem logit_loss (y z : J → ℝ) (hy : ∑ j, y j = 1) :
    ce y (softmax z) = log (∑ j, exp (z j)) - ∑ j, y j * z j := by
  simp only [ce, log_softmax, mul_sub, sum_sub_distrib, ← sum_mul, hy, one_mul]
  ring

/-- The finite change in cross-entropy equals the directional term plus KL.
Only unit mass is needed for this algebraic identity. -/
theorem shock (y z d : J → ℝ) (hy : ∑ j, y j = 1) :
    ce y (softmax (z + d)) - ce y (softmax z) =
      (∑ j, (softmax z j - y j) * d j) + divergence z d := by
  rw [divergence_eq, logit_loss _ _ hy, logit_loss _ _ hy,
    logit_loss _ _ (softmax_total z), logit_loss _ _ (softmax_total z)]
  simp only [Pi.add_apply, sub_mul, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

/-- A single observed character c has negative log likelihood −log p(c). -/
theorem character_shock (c : J) (z d : J → ℝ) :
    -log (softmax (z + d) c) - (-log (softmax z c)) =
      ((∑ j, softmax z j * d j) - d c) + divergence z d := by
  classical
  let y : J → ℝ := fun j => if j = c then 1 else 0
  have h := shock y z d (by simp [y])
  simpa [ce, y, sub_mul, sum_sub_distrib, ite_mul] using h

/-- The same decomposition survives finite weighted aggregation. Normalized
nonnegative weights give a panel mean, with a nonnegative mean KL term. -/
theorem panel_shock {I : Type} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : I → J) (z d : I → J → ℝ) :
    (∑ i, w i * (-log (softmax (z i + d i) (c i)) - (-log (softmax (z i) (c i))))) =
      (∑ i, w i * ((∑ j, softmax (z i) j * d i j) - d i (c i))) +
      (∑ i, w i * divergence (z i) (d i)) ∧
    0 ≤ ∑ i, w i * divergence (z i) (d i) := by
  constructor
  · simp only [character_shock, mul_add, sum_add_distrib]
  · exact sum_nonneg fun i _ => mul_nonneg (hw i) (divergence_nonneg _ _)

end Shock

/-- A finite sequence of monitored losses. Entry zero of `after` is the
initial loss. For event i, `before i` and `after i.succ` flank the exchange.
The terminal measurement follows the final training interval. -/
structure Trajectory (n : ℕ) where
  after : Fin (n + 1) → ℝ
  before : Fin n → ℝ
  terminal : ℝ

namespace Trajectory
variable {n : ℕ}

/-- Total signed change at the exchanges, J_sw. -/
def jumps (t : Trajectory n) : ℝ := ∑ i : Fin n, (t.after i.succ - t.before i)

/-- Total signed decreases over all n+1 training intervals, G. -/
def gain (t : Trajectory n) : ℝ :=
  (∑ i : Fin n, (t.after i.castSucc - t.before i)) + (t.after (Fin.last n) - t.terminal)

/-- Exact finite ledger, including both the initial and the final intervals. -/
theorem balance (t : Trajectory n) :
    t.terminal = t.after 0 + t.jumps - t.gain := by
  have h := (Fin.sum_univ_castSucc t.after).symm.trans (Fin.sum_univ_succ t.after)
  simp only [jumps, gain, sum_sub_distrib]
  linarith only [h]

/-- A fixed-width control with no exchanges contributes zero jump cost. -/
theorem no_jumps (fixed : Trajectory 0) : fixed.jumps = 0 := by
  simp [jumps]

/-- With common initial loss, the adaptive run finishes strictly lower exactly
when its additional training gain exceeds the net cost of its switches. -/
theorem beats_fixed (adaptive : Trajectory n) (fixed : Trajectory 0)
    (paired : adaptive.after 0 = fixed.after 0) :
    adaptive.terminal < fixed.terminal ↔ adaptive.jumps < adaptive.gain - fixed.gain := by
  rw [adaptive.balance, fixed.balance, fixed.no_jumps, paired]
  constructor <;> intro h <;> linarith only [h]

end Trajectory
end Kineteq.Switch

end

/-!
# Historical score under fixed-quota retirement
kineteq.ai research · Adaptive dimension shifting in language model training, §7.4

One finite type indexes the channels in a head. A retirement set removes exactly
m channels. Uniform sampling averages once over every subset of that size.
The scores are fixed at the decision point. No claim about future loss is used.
-/

noncomputable section
namespace Kineteq.Quota
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- All possible sets of m retirees, including the boundary quotas 0 and n. -/
def choices (I : Type) [Fintype I] (m : ℕ) := powersetCard m (univ : Finset I)

omit [DecidableEq I] in
theorem eligible {A : Finset I} {m : ℕ} : A ∈ choices I m ↔ A.card = m := by
  simp [choices, mem_powersetCard]

omit [DecidableEq I] in
theorem feasible {m : ℕ} (hm : m ≤ Fintype.card I) : (choices I m).Nonempty :=
  powersetCard_nonempty.mpr (by simpa using hm)

/-- Any tie at the cutoff can be broken arbitrarily. -/
def Smallest (s : I → ℝ) (A : Finset I) := ∀ i ∈ A, ∀ j ∉ A, s i ≤ s j

def kept (s : I → ℝ) (A : Finset I) := ∑ i ∈ Aᶜ, s i

theorem kept_eq (s : I → ℝ) (A : Finset I) :
    kept s A = (∑ i, s i) - ∑ i ∈ A, s i := by
  unfold kept
  linarith only [sum_add_sum_compl A s]

omit [Fintype I] in
private theorem split_sum (s : I → ℝ) (A B : Finset I) :
    (∑ i ∈ A \ B, s i) + (∑ i ∈ A ∩ B, s i) = ∑ i ∈ A, s i := by
  have hd : A \ B = A \ (A ∩ B) := by ext; simp
  rw [hd]
  exact sum_sdiff inter_subset_left

/-- Removing the smallest scores solves the cardinality-constrained problem. -/
theorem optimal (s : I → ℝ) {A : Finset I} (ha : Smallest s A)
    (B : Finset I) (hb : A.card = B.card) : kept s B ≤ kept s A := by
  rw [kept_eq, kept_eq]
  apply sub_le_sub_left
  rw [← split_sum s A B, ← split_sum s B A, inter_comm B A]
  apply add_le_add_right
  have hc := card_sdiff_comm hb
  by_cases h : (A \ B).Nonempty
  · obtain ⟨k,hk,hmax⟩ := exists_max_image (A \ B) s h
    calc
      _ ≤ ∑ _ ∈ A \ B, s k := sum_le_sum hmax
      _ = ∑ _ ∈ B \ A, s k := by rw [sum_const, sum_const, hc]
      _ ≤ _ := sum_le_sum (fun j hj => ha k (mem_sdiff.mp hk).1 j (mem_sdiff.mp hj).2)
  · have he : A \ B = ∅ := not_nonempty_iff_eq_empty.mp h
    have he' : B \ A = ∅ := card_eq_zero.mp (by rw [← hc, he, card_empty])
    simp [he, he']

/-- Conversely, a maximizer cannot contain a strictly more expensive retiree
than a channel it retains, as the two could be exchanged. -/
theorem optimal_iff (s : I → ℝ) (A : Finset I) :
    Smallest s A ↔ ∀ B : Finset I, A.card = B.card → kept s B ≤ kept s A := by
  refine ⟨optimal s, ?_⟩
  intro h i hi j hj
  have hn : j ∉ A.erase i := by simp [hj]
  have hc : A.card = (insert j (A.erase i)).card := by
    rw [card_insert_of_notMem hn, card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have hv := h _ hc
  rw [kept_eq, kept_eq, sum_insert hn, sum_erase_eq_sub hi] at hv
  linarith

theorem exists_smallest (s : I → ℝ) {m : ℕ} (hm : m ≤ Fintype.card I) :
    ∃ A : Finset I, A.card = m ∧ Smallest s A := by
  obtain ⟨A,ha,hmax⟩ := exists_max_image (choices I m) (kept s) (feasible hm)
  refine ⟨A,eligible.mp ha,(optimal_iff s A).mpr ?_⟩
  exact fun B hb => hmax B (eligible.mpr (hb.symm.trans (eligible.mp ha)))

/-- Number of equiprobable retirement sets containing one channel. -/
def hits (m : ℕ) (i : I) : ℝ :=
  ∑ A ∈ choices I m, if i ∈ A then (1:ℝ) else 0

/-- A transposition bijects the sets containing i with those containing j. -/
theorem hits_eq (m : ℕ) (i j : I) : hits m i = hits m j := by
  unfold hits
  apply sum_equiv (Equiv.swap i j).finsetCongr
  · intro A
    rw [eligible, eligible, Equiv.finsetCongr_apply, card_map]
  · intro A _
    simp only [Equiv.finsetCongr_apply, mem_map_equiv]
    have he : (Equiv.swap i j).symm j = i :=
      (Equiv.symm_apply_eq _).mpr (Equiv.swap_apply_left i j).symm
    rw [he]

/-- Count all incidences once by channel and once by retirement set. -/
theorem count_hits (m : ℕ) (i : I) :
    (Fintype.card I:ℝ) * hits m i = ((choices I m).card:ℝ) * m := by
  calc
    _ = ∑ _ : I, hits m i := by simp
    _ = ∑ j : I, hits m j := sum_congr rfl (fun j _ => hits_eq m i j)
    _ = ∑ A ∈ choices I m, (∑ j, if j ∈ A then (1:ℝ) else 0) := by
      unfold hits; rw [sum_comm]
    _ = ∑ _ ∈ choices I m, (m:ℝ) := by
      apply sum_congr rfl
      intro A hA
      rw [Fintype.sum_ite_mem A (fun _ => (1:ℝ))]
      simp [eligible.mp hA]
    _ = _ := by simp

/-- The arithmetic mean over equally likely subsets of exactly m channels. -/
def average (m : ℕ) (f : Finset I → ℝ) :=
  (∑ A ∈ choices I m, f A) / (choices I m).card

omit [DecidableEq I] in
private theorem choices_ne {m : ℕ} (hm : m ≤ Fintype.card I) :
    ((choices I m).card:ℝ) ≠ 0 := by
  exact_mod_cast (card_pos.mpr (feasible hm)).ne'

theorem marginal {m : ℕ} (hm : m ≤ Fintype.card I) (i : I) :
    average m (fun A => if i ∈ A then 1 else 0) = (m:ℝ) / Fintype.card I := by
  haveI : Nonempty I := ⟨i⟩
  have hn : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change hits m i / _ = _
  rw [div_eq_div_iff (choices_ne hm) hn, mul_comm, count_hits, mul_comm]

/-- The uniform baseline follows from the actual uniform subset distribution,
without an independence assumption on the inclusion events. -/
theorem expected_kept {m : ℕ} (hm : m ≤ Fintype.card I) (s : I → ℝ) :
    average m (kept s) = (1 - (m:ℝ) / Fintype.card I) * ∑ i, s i := by
  have hsum : (∑ A ∈ choices I m, ∑ i ∈ A, s i) =
      ∑ i, hits m i * s i := by
    simp only [hits, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl (fun A _ => (Fintype.sum_ite_mem A s).symm)
  unfold average
  simp_rw [kept_eq]
  rw [sum_sub_distrib, hsum, sub_div, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (choices_ne hm), sub_mul, one_mul, Finset.sum_div, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_comm (hits m i), mul_div_assoc]
  have h := marginal hm i
  change hits m i / _ = _ at h
  rw [h, mul_comm]

/-- With positive total score, the expected retained fraction is 1 - m/n.
The statement even allows signed scores when the denominator is positive. -/
theorem expected_fraction {m : ℕ} (hm : m ≤ Fintype.card I)
    (s : I → ℝ) (hpos : 0 < ∑ i, s i) :
    average m (fun A => kept s A / ∑ i, s i) = 1 - (m:ℝ) / Fintype.card I := by
  unfold average
  rw [← Finset.sum_div, div_right_comm]
  change average m (kept s) / _ = _
  rw [expected_kept hm, mul_div_cancel_right₀ _ hpos.ne']

theorem adaptive_ge_uniform (s : I → ℝ) {A : Finset I} (ha : Smallest s A) :
    (1 - (A.card:ℝ) / Fintype.card I) * (∑ i, s i) ≤ kept s A := by
  have hm := card_le_univ A
  rw [← expected_kept hm]
  unfold average
  have hpos : 0 < ((choices I A.card).card:ℝ) := by
    exact_mod_cast (card_pos.mpr (feasible hm))
  rw [div_le_iff₀ hpos, mul_comm]
  calc
    _ ≤ ∑ _ ∈ choices I A.card, kept s A :=
      sum_le_sum fun B hb => optimal s ha B (eligible.mp hb).symm
    _ = _ := by simp

/-- Width 128 with four heads retires 4 of 32 live channels in each head. -/
theorem width128 (s : Fin 32 → ℝ) (hpos : 0 < ∑ i, s i) :
    average 4 (fun A => kept s A / ∑ i, s i) = 7/8 := by
  rw [expected_fraction (by simp) s hpos]
  norm_num

end Kineteq.Quota

end

/-!
# Finite histories and the synthetic obstruction
kineteq.ai research · Adaptive dimension shifting in language model training, §5.

The conditional target is the same at each history with the same final symbol.
Averaging hidden states can only improve the expected log loss of the shared
affine readout. The proof uses the finite-change identity and nonnegative KL.
-/
noncomputable section
namespace Kineteq.History
open Kineteq.Head Kineteq.Loss Kineteq.Geometry Kineteq.Individual
open Kineteq.Scale Kineteq.Switch Finset
variable {I J T : Type} [Fintype J] [Nonempty J] [Fintype T] {w : ℕ}

/-- Jensen's inequality for a finite mixture of logits with an explicit mean. -/
theorem average_logits (p : J → ℝ) (hp : ∑ j, p j = 1)
    (a : T → ℝ) (ha : ∀ t, 0 ≤ a t) (hs : ∑ t, a t = 1)
    (Z : T → J → ℝ) (z : J → ℝ) (hz : ∀ j, ∑ t, a t * Z t j = z j) :
    ce p (softmax z) ≤ ∑ t, a t * ce p (softmax (Z t)) := by
  have h (t : T) : a t * (∑ j, (softmax z j - p j) * (Z t j - z j)) ≤
      a t * (ce p (softmax (Z t)) - ce p (softmax z)) := by
    apply mul_le_mul_of_nonneg_left _ (ha t)
    have hs' := shock p z (Z t - z) hp
    rw [add_sub_cancel] at hs'
    rw [hs']
    exact le_add_of_nonneg_right (divergence_nonneg _ _)
  have hsum := sum_le_sum (s := univ) (fun t _ => h t)
  have hzero : (∑ t, a t * ∑ j, (softmax z j - p j) * (Z t j - z j)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (a _) (softmax z j - p j)]
    rw [← Finset.mul_sum]
    simp only [mul_sub, sum_sub_distrib, hz, ← sum_mul, hs, one_mul, sub_self, mul_zero]
  rw [hzero] at hsum
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul] at hsum
  exact sub_nonneg.mp hsum

/-- Replace history-dependent hidden states with their conditional mean. -/
def pooled (A : Affine (I × T) J w) (a : I → T → ℝ) : Affine I J w :=
  ⟨fun i r => ∑ t, a i t * A.U (i,t) r, A.W, A.bias⟩

omit [Nonempty J] [Fintype J] in
theorem pooled_logits (A : Affine (I × T) J w) (a : I → T → ℝ)
    (hs : ∀ i, ∑ t, a i t = 1) (i : I) (j : J) :
    ∑ t, a i t * logits A (i,t) j = logits (pooled A a) i j := by
  simp only [pooled, logits, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, sum_add_distrib, ← sum_mul, hs, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  simp only [Finset.sum_mul, mul_assoc]

variable [Fintype I]

def expected (P : Rows I J) (mass : I → ℝ) (a : I → T → ℝ)
    (A : Affine (I × T) J w) :=
  ∑ i, mass i * (∑ t, a i t * ce (P.prob i) ((predict A).prob (i,t)))

theorem pooled_le (P : Rows I J) (mass : I → ℝ) (hm : ∀ i, 0 ≤ mass i)
    (A : Affine (I × T) J w) (a : I → T → ℝ) (ha : ∀ i t, 0 ≤ a i t)
    (hs : ∀ i, ∑ t, a i t = 1) :
    loss mass P (predict (pooled A a)) ≤ expected P mass a A := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hm i)
  exact average_logits (P.prob i) (P.total i) (a i) (ha i) (hs i)
    (fun t => logits A (i,t)) (logits (pooled A a) i) (pooled_logits A a hs i)

/-- No finite extra history can overcome the bound on this Markov source.
Here a i is any distribution on histories conditional on the last symbol i. -/
theorem history_barrier (A : Affine (Fin 20000 × T) (Fin 20000) 12500)
    (a : Fin 20000 → T → ℝ) (ha : ∀ i t, 0 ≤ a i t) (hs : ∀ i, ∑ t, a i t = 1) :
    2.300024224 < expected
      (source (Fin 20000) (p := individualP) (q := individualQ)
        (by norm_num [individualQ]) (by norm_num [individualP, individualQ])
        (by norm_num [individualP, individualQ]))
      (uniform (Fin 20000)) a A :=
  (narrow_barrier (pooled A a)).trans_le
    (pooled_le _ _ (fun _ => by unfold uniform; positivity) A a ha hs)

end Kineteq.History

end

/-!
# Main results
kineteq.ai research · Adaptive dimension shifting in language model training

Each theorem here constructs the data needed by the more general lemmas.
The representations are finite real arrays. These claims are about feasible
output probabilities, exact arithmetic and local projection efficiency.
-/
noncomputable section
namespace Kineteq.Results
open Kineteq.Geometry Kineteq.Head Kineteq.Diagonal Kineteq.Gradient
open Kineteq.LayerNorm Kineteq.Individual Kineteq.Scale Kineteq.Loss
open Module Real Finset
open scoped InnerProductSpace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

/-- A single set of spectral data of the target gives a lower bound for every
affine width-w head. The diagonalization and leading directions exist without
hypotheses about eigenvalue gaps. -/
theorem uniform_spectral_bound [Nonempty J] (P : Rows I J) (mass a : I → ℝ)
    (hmass : ∀ i, 0 ≤ mass i) (ha : ∀ i, 0 ≤ a i) (hmin : ∀ i j, a i ≤ P.prob i j)
    (R : ℝ) (hR : 0 < R) (hB : ∀ i, ‖logRow P i‖ ≤ R)
    (w : ℕ) (hw : w+1 ≤ Fintype.card J) :
    ∃ (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J),
      (∀ j, 0 ≤ σ j) ∧
      (∀ v : EuclideanSpace ℝ J, ∑ i, (inner ℝ (weighted mass a (logRow P) i) v) ^ 2 =
        ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) ∧
      top.card = w+1 ∧ (∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2) ∧
      ∀ A : Affine I J w, (exp (-R) - 1 + R) / R^2 * (∑ j ∈ topᶜ, σ j ^ 2) ≤
        loss mass P (predict A) - loss mass P P := by
  obtain ⟨e, σ, hpos, hspec⟩ := exists_spectral_basis (weighted mass a (logRow P))
  obtain ⟨top, hc, ho⟩ := exists_top σ (w+1) hw
  exact ⟨e, σ, top, hpos, hspec, hc, ho, fun A =>
    spectral_bound P (predict A) mass a hmass ha hmin R hR hB (w+1)
      (affine_rank A) e σ top hc ho hspec⟩

/-- Appendix A.3, including existence of singular vectors and attainment.
Both subspaces have dimension r. Their displayed projection energy equals
the squared Frobenius norm of the compressed gradient. -/
theorem sharp_retention (G : I → EuclideanSpace ℝ J) (r : ℕ)
    (hi : r ≤ Fintype.card I) (hj : r ≤ Fintype.card J)
    (hG : 0 < ∑ i, ‖G i‖ ^ 2) :
    ∃ (e : OrthonormalBasis J ℝ (EuclideanSpace ℝ J)) (σ : J → ℝ) (top : Finset J),
      (∀ j, 0 ≤ σ j) ∧
      (∀ v : EuclideanSpace ℝ J, ∑ i, (inner ℝ (G i) v) ^ 2 =
        ∑ j, σ j ^ 2 * (inner ℝ (e j) v) ^ 2) ∧
      top.card = r ∧ (∀ j ∈ top, ∀ l ∉ top, σ l ^ 2 ≤ σ j ^ 2) ∧
      IsGreatest {c : ℝ | ∃ (L : Submodule ℝ (EuclideanSpace ℝ I))
        (S : Submodule ℝ (EuclideanSpace ℝ J)),
        finrank ℝ L = r ∧ finrank ℝ S = r ∧ c = energy G L S / ∑ i, ‖G i‖ ^ 2}
        ((∑ j ∈ top, σ j ^ 2) / ∑ j, σ j ^ 2) := by
  obtain ⟨e, σ, hpos, hspec⟩ := exists_spectral_basis G
  obtain ⟨top, hc, ho⟩ := exists_top σ r hj
  refine ⟨e, σ, top, hpos, hspec, hc, ho, ?_⟩
  simpa only [hc] using best_fraction G e σ top (hc ▸ hi : top.card ≤ Fintype.card I)
    hG ho hspec

/-- The loss of an exact grouped output, for every context individually. -/
theorem grouped_entropy {m g : ℕ} (p q : ℝ) (i : Fin m) :
    ce (target (g := g) p q i) (target p q i) =
      -(g * p) * log p - ((m:ℝ)*g-g) * q * log q := by
  have f (j : Token m g) :
      target p q i j * log (target p q i j) =
        (if i = j.1 then p * log p - q * log q else 0) + q * log q := by
    unfold target
    split <;> ring
  unfold ce
  simp_rw [f, sum_add_distrib]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Token, Fintype.card_prod]
  ring

/-- Actual softmax outputs of a shared head after LayerNorm meet the loss
threshold in every group. The same outputs work for every token in the group. -/
def Below (m g w : ℕ) (ε p q τ : ℝ) : Prop :=
  ∃ (s : Fin m → Fin w → ℝ) (W : Fin w → Token m g → ℝ) (b : Token m g → ℝ),
    ∀ i, ce (target p q i)
      (softmax (fun j => (∑ a, normRow (s i) ε a * W a j) + b j)) < τ

theorem below_of_exact {m g w : ℕ} {ε p q τ : ℝ} (fit : Fits m g w ε p q)
    (h : -(g * p) * log p - ((m:ℝ)*g-g) * q * log q < τ) : Below m g w ε p q τ := by
  obtain ⟨s, W, b, hf⟩ := fit
  refine ⟨s, W, b, fun i => ?_⟩
  rw [funext (hf i), grouped_entropy]
  exact h

/-- Section 5. Both tables are below the target at full width. Only the
paired table remains below it at quarter width. The fourth conclusion is
a lower bound for *every* affine head, even without a LayerNorm restriction. -/
theorem ten_trillion_separation {ε : ℝ} (hε : 0 < ε) :
    Below 10000 2 50000 ε pairedP pairedQ (23/10) ∧
    Below 10000 2 12500 ε pairedP pairedQ (23/10) ∧
    Below 20000 1 50000 ε individualP individualQ (23/10) ∧
    ∀ A : Affine (Fin 20000) (Fin 20000) 12500,
      2.300024224 < loss (uniform (Fin 20000))
        (source (Fin 20000) (p := individualP) (q := individualQ)
          (by norm_num [individualQ]) (by norm_num [individualP, individualQ])
          (by norm_num [individualP, individualQ])) (predict A) := by
  obtain ⟨f, g, h, _⟩ := scale_cases hε
  obtain ⟨hp, hi, _⟩ := threshold_separation
  unfold rowEntropy at hp hi
  refine ⟨below_of_exact f ?_, below_of_exact g ?_, below_of_exact h ?_, narrow_barrier⟩
  all_goals
    change _ < (23:ℝ)/10
    push_cast
    linarith only [hp, hi]

/-- In the first-order comparison at a common gradient, a nominal 1,024-fold
arithmetic ratio requires 125/128 of the dense decrease to yield 1,000-fold
local efficiency. This test has no optimizer trajectory hypothesis. -/
theorem local_requirement (ρ : ℝ) :
    1000 ≤ 1024 * ρ ↔ (125 : ℝ)/128 ≤ ρ := by
  constructor <;> intro h <;> linarith only [h]

/-- Even perfect first-order retention cannot make the width-16 arithmetic
ratio reach 1,000 in either cost convention. This does not constrain later
gradients or possible changes in the token count to the first loss crossing. -/
theorem local_ceiling (ρ : ℝ) (hρ : ρ ≤ 1) :
    ((Budget.full 2 64 65 512 : ℝ) / (Budget.full 2 64 65 16 : ℝ)) * ρ < 1000 ∧
    ((Budget.triangular 2 64 65 512 : ℝ) / (Budget.triangular 2 64 65 16 : ℝ)) * ρ < 1000 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Budget.shakespeare_costs
  rw [h₁, h₂, h₃, h₄]
  push_cast
  constructor <;> linarith only [hρ]

end Kineteq.Results

end
