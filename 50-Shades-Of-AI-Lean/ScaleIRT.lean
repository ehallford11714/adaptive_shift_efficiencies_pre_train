import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Conditional bridge from log loss on a population of classified items to
an exact expected-score IRT curve. This does not identify a fitted score. -/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleIRT
open Real Finset

def curve (a d s : ℝ) : ℝ := 1 / (1 + exp (-(a * (s - d))))

theorem increasing {a : ℝ} (ha : 0 < a) (d : ℝ) : StrictMono (curve a d) := by
  intro x y h
  have hs : -(a * (y - d)) < -(a * (x - d)) :=
    neg_lt_neg (mul_lt_mul_of_pos_left (sub_lt_sub_right h d) ha)
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (Real.exp_lt_exp.mpr hs) 1)

theorem at_difficulty (a d : ℝ) : curve a d d = 1/2 := by
  simp [curve];norm_num

variable {I : Type*} [Fintype I]

/-- The true-label probability is positive. On a mistake, some competing
label reaches at least this probability, so it cannot exceed 1/2. -/
theorem log_loss_control (w p : I → ℝ) (wrong : I → Prop) [DecidablePred wrong]
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (hm : ∀ i, wrong i → p i ≤ 1/2) :
    (∑ i, if wrong i then w i else 0) * log 2 ≤ ∑ i, w i * (-log (p i)) := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  by_cases h : wrong i
  · rw [if_pos h]
    have ht := Real.log_le_log (hp i) (hm i h)
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at ht
    exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (hw i)
  · rw [if_neg h, zero_mul]
    exact mul_nonneg (hw i) (neg_nonneg.mpr (Real.log_nonpos (hp i).le (hu i)))

/-- Use only when true accuracy is exactly the IRT mean under a fixed
calibration. A sufficient inequality, not a loss-to-score identity. -/
theorem score_above {a d s target err loss : ℝ} (ha : 0 < a)
    (hfit : 1 - err = curve a d s)
    (hcontrol : err * log 2 ≤ loss)
    (hsmall : loss < (1 - curve a d target) * log 2) :
    target < s := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he := lt_of_mul_lt_mul_right (lt_of_le_of_lt hcontrol hsmall) hl.le
  exact (increasing ha d).lt_iff_lt.mp (by linarith only [he,hfit])

/-- Two equiprobable binary examples can have identical log loss and
different accuracies under a threshold at one half. -/
theorem same_loss_different_accuracy :
    ((-log (3/5) - log (3/5))/2 = (-log (2/5) - log (9/10))/2) ∧
    (1:ℝ)/2 < 3/5 ∧ (2:ℝ)/5 < 1/2 ∧ (1:ℝ)/2 < 9/10 := by
  have he : log (3/5) + log (3/5) = log (2/5) + log (9/10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by linarith only [he], by norm_num, by norm_num, by norm_num⟩

end ShadeInfo.ScaleIRT
