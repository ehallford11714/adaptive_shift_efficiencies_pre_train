import DynLearning
import DynMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Components of the quadratic schedule and the entropy threshold

Separate the terminal prediction error from the cumulative squared movement.
Steps within a fixed plan and comparisons between refitted plans are different.
For the universal movement problem use the natural logarithm of inverse
maximum label mass. All the expressions use the earlier finite-model definitions.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Learning
open Finset Risk

theorem segment_residual (m h : ℝ) {η : ℝ} (hη : 0 < η) (n t : ℕ) :
    (m - segment m h η n t)^2 = ((η+n-t)^2 / (η+n)^2) * (m-h)^2 := by
  have hd : 0 < η + n := by positivity
  unfold segment velocity
  field_simp
  ring

theorem segment_energy (m h : ℝ) {η : ℝ} (hη : 0 < η) (n t : ℕ) :
    energy (segment m h η n) t 0 = t / (η+n)^2 * (m-h)^2 := by
  have hd : 0 < η + n := by positivity
  have hstep (i : ℕ) : (segment m h η n (i+1) - segment m h η n i - 0)^2 =
      (velocity m h η n)^2 := by
    simp only [segment, Nat.cast_succ]
    ring
  simp only [energy, hstep, sum_const, card_range, nsmul_eq_mul, velocity]
  field_simp

variable {X A : Type*} [Fintype X] {w : X → ℝ} {η : ℝ}

theorem prefix_error (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n t : ℕ) :
    loss w p q (schedule w p q f η n t) = irreducible w p q +
      ((η+n-t)^2 / (η+n)^2) * loss w p (estimate w p q) f := by
  rw [decomposition hw p q]
  congr 1
  unfold loss discrepancy
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, schedule, estimate, segment_residual _ _ hη]
  ring

theorem prefix_movement (w : X → ℝ) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n t : ℕ) :
    movement w p (schedule w p q f η n) t =
      t / (η+n)^2 * loss w p (estimate w p q) f := by
  unfold movement loss discrepancy
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change w x * energy (segment (mean w p q (p x)) (f (p x)) η n) t 0 = _
  rw [segment_energy _ _ hη, mul_left_comm]
  rfl

/-- The two separate terms at the optimum, valid including the zero-step horizon. -/
theorem split_energy (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n : ℕ) :
    loss w p q (schedule w p q f η n n) = irreducible w p q +
      η^2 / (η+n)^2 * loss w p (estimate w p q) f ∧
    movement w p (schedule w p q f η n) n =
      n / (η+n)^2 * loss w p (estimate w p q) f := by
  exact ⟨by rw [prefix_error hw p q f hη, add_sub_cancel_right],
    prefix_movement w p q f hη n n⟩

/-- During a single plan, risk falls weakly while accumulated movement grows weakly. -/
theorem prefix_monotonicity (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) {n i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    loss w p q (schedule w p q f η n j) ≤ loss w p q (schedule w p q f η n i) ∧
    movement w p (schedule w p q f η n) i ≤ movement w p (schedule w p q f η n) j := by
  have hJ : 0 ≤ loss w p (estimate w p q) f := discrepancy_nonneg hw _ _
  have h : 0 ≤ η + n - j := by linarith only [hη, Nat.cast_le (α := ℝ) |>.mpr hjn]
  rw [prefix_error hw p q f hη, prefix_error hw p q f hη,
    prefix_movement w p q f hη, prefix_movement w p q f hη]
  constructor <;> gcongr

/-- Terminal risk decreases weakly when the entire schedule is refitted. -/
theorem terminal_antitone (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) :
    Antitone (fun n => loss w p q (schedule w p q f η n n)) := by
  intro i j hij
  simp only [(split_energy hw p q f hη _).1]
  have hJ : 0 ≤ loss w p (estimate w p q) f := discrepancy_nonneg hw _ _
  gcongr

/-- Refitting may cost more movement for short plans and less for long plans. -/
theorem refit_movement_change (w : X → ℝ) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n : ℕ) :
    movement w p (schedule w p q f η (n+1)) (n+1) -
      movement w p (schedule w p q f η n) n =
      ((η^2 - n*(n+1)) / ((η+n)^2*(η+n+1)^2)) * loss w p (estimate w p q) f := by
  rw [prefix_movement w p q f hη, prefix_movement w p q f hη, Nat.cast_succ, ← add_assoc η]
  have h₁ : 0 < η + n := by positivity
  have h₂ : 0 < η + n + 1 := by positivity
  field_simp
  ring

theorem refit_movement_threshold (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n : ℕ) (hJ : 0 < loss w p (estimate w p q) f) :
    (movement w p (schedule w p q f η n) n <
      movement w p (schedule w p q f η (n+1)) (n+1)) ↔
        (n : ℝ)*(n+1) < η^2 := by
  have hd : 0 < (η+n)^2*(η+n+1)^2 := by positivity
  rw [← sub_pos, refit_movement_change w p q f hη, mul_pos_iff_of_pos_right hJ,
    div_pos_iff_of_pos_right hd, sub_pos]

end ShadeInfo.Learning

namespace ShadeInfo.MassCost
open Finset

/-- Min-entropy in nats, evaluated at a specified most probable label. -/
def minEntropyAt {A : Type*} (w : A → ℝ) (m : A) : ℝ := -Real.log (w m)

variable {A : Type*} [Fintype A] {w : A → ℝ} {m : A} {b : ℝ}

theorem heaviest_pos (hs : ∑ i, w i = 1) (hm : ∀ i, w i ≤ w m) : 0 < w m := by
  by_contra! h
  have hsum : ∑ i, w i ≤ 0 := sum_nonpos (fun i _ => (hm i).trans h)
  linarith only [hs, hsum]

theorem min_entropy_cutoff (hs : ∑ i, w i = 1) (hm : ∀ i, w i ≤ w m) :
    minEntropyAt w m < Real.log 2 ↔ 1/2 < w m := by
  have hwm := heaviest_pos hs hm
  rw [minEntropyAt, neg_lt, ← Real.log_inv, Real.log_lt_log_iff (by norm_num) hwm, one_div]

/-- Strict benefit of anchoring a heaviest label compared with moving every label. -/
theorem anchor_cheaper (hs : ∑ i, w i = 1) (hm : ∀ i, w i ≤ w m) (hb : 0 < b) :
    meanCost w (anchored b m) < meanCost w (fun _ => b) ↔
      minEntropyAt w m < Real.log 2 := by
  rw [anchored_cost hs, uniform_cost hs, min_entropy_cutoff hs hm]
  have h : 2*b*(1-w m) = b*(2*(1-w m)) := by ring
  rw [h, mul_lt_iff_lt_one_right hb]
  constructor <;> intro <;> linarith

variable {X : Type*} [Fintype X] [Nonempty X] [MetricSpace A]

theorem entropy_minimum (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, w i ≤ w m) (hb : 0 ≤ b) (p : X → A) (hp : Function.Surjective p) :
    IsLeast (meanCost w '' {r | Realized p b r})
      (b * min 1 (2*(1 - Real.exp (-minEntropyAt w m)))) := by
  rw [minEntropyAt, neg_neg, Real.exp_log (heaviest_pos hs hm), mul_min_of_nonneg _ _ hb,
    mul_one, show b * (2*(1-w m)) = 2*b*(1-w m) by ring]
  exact universal_minimum hw hs hm hb p hp

end ShadeInfo.MassCost
