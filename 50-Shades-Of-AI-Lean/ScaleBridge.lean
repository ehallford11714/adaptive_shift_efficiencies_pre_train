import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional bridges from log perplexity to a rescaled ability

All laws here are hypotheses. In particular, a benchmark likelihood does not
supply a relationship between corpus loss and latent ability. The score is
continuous and N is positive. Integer parameter thresholds are handled
separately to retain the difference between reaching and strictly exceeding
a target. The numerical constants below describe a hypothetical model.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleBridge
open Real

variable {A α N N₀ c S S₀ M κ L L₀ : ℝ}

/-- Corpus loss in nats. The floor and size coefficient are specified
externally. This is a one-variable model. -/
def corpus (L₀ A α N : ℝ) : ℝ := L₀ + A * N ^ (-α)

/-- Affine in the negative excess loss, with ceiling M and amplitude c. -/
def bounded (M c α N : ℝ) : ℝ := M - c * N ^ (-α)

/-- A reference score S₀ at N₀ and a gain κ per unit of natural log size. -/
def anchored (N₀ S₀ κ N : ℝ) : ℝ := S₀ + κ * log (N / N₀)

/-- Continuous crossing of the logarithmic relationship. -/
def crossing (N₀ S₀ κ S : ℝ) : ℝ := N₀ * exp ((S - S₀) / κ)

theorem excess_pos (hN : 0 < N) (hA : 0 < A) (L₀ α : ℝ) :
    0 < corpus L₀ A α N - L₀ := by
  rw [corpus, add_sub_cancel_left]
  exact mul_pos hA (rpow_pos_of_pos hN _)

theorem excess_log (hN : 0 < N) (hA : 0 < A) (L₀ α : ℝ) :
    log (corpus L₀ A α N - L₀) = log A - α * log N := by
  rw [corpus, add_sub_cancel_left, log_mul hA.ne' (rpow_pos_of_pos hN _).ne',
    log_rpow hN]
  ring

theorem bounded_link (s₀ s₁ θmax γ L₀ A α N : ℝ) :
    s₀ + s₁ * (θmax - γ * (corpus L₀ A α N - L₀)) =
      bounded (s₀ + s₁*θmax) (γ*s₁*A) α N := by
  unfold bounded corpus
  ring

theorem below_ceiling (hN : 0 < N) (hc : 0 < c) (M α : ℝ) :
    bounded M c α N < M :=
  sub_lt_self M (mul_pos hc (rpow_pos_of_pos hN _))

theorem bounded_eq_iff (hN : 0 < N) (hc : 0 < c) (hα : 0 < α) (hS : S < M) :
    bounded M c α N = S ↔ N = (c / (M - S)) ^ (1/α) := by
  have hp := rpow_pos_of_pos hN α
  have hg := sub_pos.mpr hS
  have hr := div_pos hc hg
  rw [bounded, rpow_neg hN.le, ← div_eq_mul_inv, one_div]
  constructor
  · intro h
    have hq : c / (M - S) = N ^ α := by
      apply (div_eq_iff hg.ne').mpr
      have h₁ : c / N ^ α = M - S := by linarith only [h]
      rw [(div_eq_iff hp.ne').mp h₁]
      exact mul_comm _ _
    rw [hq, rpow_rpow_inv hN.le hα.ne']
  · intro h
    have hq : N ^ α = c / (M - S) := by
      rw [h, rpow_inv_rpow hr.le hα.ne']
    rw [hq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne']
    ring

theorem bounded_gt_iff (hN : 0 < N) (hc : 0 < c) (hα : 0 < α) (hS : S < M) :
    S < bounded M c α N ↔ (c / (M - S)) ^ (1/α) < N := by
  have hp := rpow_pos_of_pos hN α
  have hg := sub_pos.mpr hS
  rw [bounded, rpow_neg hN.le, ← div_eq_mul_inv, one_div,
      rpow_inv_lt_iff_of_pos (div_pos hc hg).le hN.le hα, div_lt_iff₀ hg, mul_comm (N ^ α),
      ← div_lt_iff₀ hp]
  constructor <;> intro h <;> linarith only [h]

theorem log_link (hN : 0 < N) (hA : 0 < A) (s₀ s₁ θ₀ β L₀ α : ℝ) :
    s₀ + s₁ * (θ₀ - β * log (corpus L₀ A α N - L₀)) =
      (s₀ + s₁*θ₀ - β*s₁*log A) + (α*β*s₁)*log N := by
  rw [excess_log hN hA]
  ring

theorem anchor_link (hN : 0 < N) (h₀ : 0 < N₀) (hA : 0 < A)
    (s₀ s₁ θ₀ β L₀ α : ℝ) :
    s₀ + s₁ * (θ₀ - β * log (corpus L₀ A α N - L₀)) =
      anchored N₀ (s₀ + s₁ * (θ₀ - β * log (corpus L₀ A α N₀ - L₀))) (α*β*s₁) N := by
  rw [anchored, log_link hN hA, log_link h₀ hA, log_div hN.ne' h₀.ne']
  ring

theorem crossing_pos (h₀ : 0 < N₀) (S₀ κ S : ℝ) :
    0 < crossing N₀ S₀ κ S := mul_pos h₀ (exp_pos _)

theorem crossing_eq_iff (hN : 0 < N) (h₀ : 0 < N₀) (hκ : 0 < κ) (S S₀ : ℝ) :
    anchored N₀ S₀ κ N = S ↔ N = crossing N₀ S₀ κ S := by
  have hr := div_pos hN h₀
  have eq : N = N₀ * exp ((S - S₀) / κ) ↔ N / N₀ = exp ((S - S₀) / κ) := by
    rw [div_eq_iff h₀.ne', mul_comm]
  rw [anchored, crossing, eq, ← log_injOn_pos.eq_iff hr (exp_pos _), log_exp, eq_div_iff hκ.ne', mul_comm _ κ]
  constructor <;> intro h <;> linarith only [h]

theorem crossing_gt_iff (hN : 0 < N) (h₀ : 0 < N₀) (hκ : 0 < κ) (S S₀ : ℝ) :
    S < anchored N₀ S₀ κ N ↔ crossing N₀ S₀ κ S < N := by
  rw [anchored, crossing, mul_comm N₀, ← lt_div_iff₀ h₀,
    ← lt_log_iff_exp_lt (div_pos hN h₀), div_lt_iff₀ hκ, mul_comm _ κ]
  constructor <;> intro h <;> linarith only [h]

theorem decade (hκ : 0 < κ) (N₀ S₀ S : ℝ) :
    crossing N₀ S₀ κ S = N₀ * (10 : ℝ) ^ ((S - S₀) / (κ * log 10)) := by
  have hten : 0 < log (10:ℝ) := log_pos (by norm_num)
  rw [crossing, rpow_def_of_pos (by norm_num : (0:ℝ) < 10)]
  congr 2
  field_simp
  ring

theorem strict_integer {n : ℕ} (hn : 0 < n) (h₀ : 0 < N₀) (hκ : 0 < κ) (S S₀ : ℝ) :
    S < anchored N₀ S₀ κ n ↔ ⌊crossing N₀ S₀ κ S⌋₊ + 1 ≤ n := by
  rw [crossing_gt_iff (Nat.cast_pos.mpr hn) h₀ hκ, ← Nat.floor_lt (crossing_pos h₀ _ _ _).le]

  omega

/-- A bounded power response and a logarithmic one, matched at two
successive decades with score gain g over the first decade. -/
def limitScore (S₀ g α : ℝ) : ℝ := S₀ + g / (1 - (10:ℝ)^(-α))

def twoPoint (N₀ S₀ g α N : ℝ) : ℝ :=
  limitScore S₀ g α - (g / (1 - (10:ℝ)^(-α))) * (N / N₀) ^ (-α)

theorem ratio_lt_one (hα : 0 < α) : (10:ℝ)^(-α) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)

theorem two_point_agreement (h₀ : 0 < N₀) (hα : 0 < α) (S₀ g : ℝ) :
    twoPoint N₀ S₀ g α N₀ = S₀ ∧ twoPoint N₀ S₀ g α (10*N₀) = S₀+g ∧
    anchored N₀ S₀ (g/log 10) N₀ = S₀ ∧ anchored N₀ S₀ (g/log 10) (10*N₀) = S₀+g := by
  have h₁ : 0 < 1 - (10:ℝ)^(-α) := sub_pos.mpr (ratio_lt_one hα)
  have h₂ : 0 < log (10:ℝ) := log_pos (by norm_num)
  unfold twoPoint limitScore anchored
  rw [div_self h₀.ne', mul_div_cancel_right₀ _ h₀.ne', one_rpow, log_one,
    div_mul_cancel₀ g h₂.ne']
  refine ⟨by ring, ?_, by ring, rfl⟩
  have he := div_mul_cancel₀ g h₁.ne'
  linarith only [he]

theorem two_point_below {g : ℝ} (h₀ : 0 < N₀) (hN : 0 < N) (hα : 0 < α)
    (hg : 0 < g) (S₀ : ℝ) : twoPoint N₀ S₀ g α N < limitScore S₀ g α :=
  sub_lt_self _ (mul_pos (div_pos hg (sub_pos.mpr (ratio_lt_one hα)))
    (rpow_pos_of_pos (div_pos hN h₀) _))

/-- With the illustrative exponent 0.34, even a coarser upper bound of
150 on the limiting score rules out exceeding 200 on the bounded link. -/
theorem matched_ceiling : limitScore 110 20 (0.34) < 150 := by
  have h₁ : 2 < (10:ℝ) ^ ((3:ℝ)⁻¹) := by
    rw [lt_rpow_inv_iff_of_pos (by norm_num : 0 ≤ (2:ℝ)) (by norm_num : 0 ≤ (10:ℝ))
      (by norm_num : 0 < (3:ℝ))]
    norm_num
  have h₂ : 2 < (10:ℝ) ^ (0.34:ℝ) :=
    lt_trans h₁ (rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have h₃ : (10:ℝ) ^ (-(0.34:ℝ)) < 1/2 := by
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 10), inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h₂
  unfold limitScore
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith only [h₃])]
  linarith only [h₃]

/-- Scenario crossing squared. The value is 10^15.5, without rounding. -/
theorem crossing_square :
    (crossing (10^11) 110 (20 / log 10) 200)^2 = (10:ℝ)^31 := by
  have ht : 0 < log (10:ℝ) := log_pos (by norm_num)
  rw [decade (div_pos (by norm_num) ht),div_mul_cancel₀ _ ht.ne', mul_pow,
    ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10)]
  norm_num

theorem scenario_threshold {n : ℕ} (hn : 0 < n) :
    200 < anchored (10^11) 110 (20 / log 10) n ↔ 3162277660168380 ≤ n := by
  have ht : 0 < log (10:ℝ) := log_pos (by norm_num)
  rw [strict_integer hn (by norm_num) (div_pos (by norm_num) ht)]
  have hp : 0 < crossing (10^11) 110 (20 / log 10) 200 :=
    crossing_pos (by norm_num) _ _ _
  have hf : ⌊crossing (10^11) 110 (20 / log 10) 200⌋₊ = 3162277660168379 := by
    rw [Nat.floor_eq_iff hp.le]
    constructor
    · apply le_of_sq_le_sq _ hp.le
      rw [crossing_square]
      norm_num
    · by_contra! h
      have hsq := pow_le_pow_left₀ (by positivity) h 2
      rw [crossing_square] at hsq
      norm_num at hsq
  rw [hf]

end ShadeInfo.ScaleBridge
