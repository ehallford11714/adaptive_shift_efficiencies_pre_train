import InfoLogLoss

/-!
# Balanced binary evidence diagnostics

Use the conditional probability on two candidate tokens. All logarithms
are natural. A four-cell control crosses both displayed inputs with both
targets. Matching the distribution of displayed numbers need not match the
distribution of model scores if the prompt also changes. The correction
term below keeps that distinction explicit.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.WorkPair
open Finset Real

def softplus (z : ℝ) : ℝ := log (1 + exp z)

/-- The score is the Yes logit minus the No logit. -/
def loss (z : ℝ) (y : Bool) : ℝ := softplus z - (if y then 1 else 0) * z

/-- Conditional probability of a specified answer among No and Yes. -/
def answerProb (a b : ℝ) (y : Bool) : ℝ :=
  exp (if y then b else a) / (exp a + exp b)

theorem answerProb_pos (a b : ℝ) (y : Bool) : 0 < answerProb a b y :=
  div_pos (exp_pos _) (add_pos (exp_pos _) (exp_pos _))

theorem softplus_difference (a b : ℝ) :
    softplus (b - a) = log (exp a + exp b) - a := by
  have hd : 1 + exp b / exp a = (exp a + exp b) / exp a := by
    rw [add_div, div_self (exp_pos a).ne']
  rw [softplus, exp_sub, hd, log_div (add_pos (exp_pos a) (exp_pos b)).ne'
    (exp_pos a).ne', log_exp]

theorem raw_loss (a b : ℝ) (y : Bool) :
    -log (answerProb a b y) = loss (b - a) y := by
  rw [answerProb, log_div (exp_pos _).ne' (add_pos (exp_pos a) (exp_pos b)).ne',
    log_exp, loss, softplus_difference]
  cases y <;> simp

/-- Average loss when the hidden target is fair for a fixed prediction. -/
def fair (z : ℝ) : ℝ := (loss z false + loss z true) / 2

theorem fair_eq (z : ℝ) : fair z = softplus z - z / 2 := by
  simp [fair,loss]
  ring

theorem fair_lower (z : ℝ) : log 2 ≤ fair z := by
  rw [fair_eq, le_sub_iff_add_le, softplus,
    le_log_iff_exp_le (add_pos one_pos (exp_pos _)), exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
  have h : exp z = exp (z / 2) * exp (z / 2) := by
    rw [← exp_add, add_halves]
  rw [h]
  nlinarith only [sq_nonneg (exp (z / 2) - 1)]

theorem fair_optimal_iff (z : ℝ) : fair z = log 2 ↔ z = 0 := by
  constructor
  · intro h
    rw [fair_eq, softplus, sub_eq_iff_eq_add] at h
    have he := congrArg exp h
    rw [exp_log (add_pos one_pos (exp_pos _)), exp_add, exp_log (by norm_num : (0:ℝ) < 2)] at he
    have hz : exp z = exp (z / 2) * exp (z / 2) := by
      rw [← exp_add, add_halves]
    rw [hz] at he
    have hsq : (exp (z / 2) - 1)^2 = 0 := by linarith
    have hr := congrArg log (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [log_exp,log_one] at hr
    linarith
  · rintro rfl
    norm_num [fair_eq,softplus]

/-- Equal masses in all four combinations of score index and target. -/
def independent (z₀ z₁ : ℝ) : ℝ :=
  (loss z₀ false + loss z₀ true + loss z₁ false + loss z₁ true) / 4

/-- The score with index zero is evaluated on No, the other one on Yes. -/
def matched (z₀ z₁ : ℝ) : ℝ := (loss z₀ false + loss z₁ true) / 2

theorem independent_eq (z₀ z₁ : ℝ) :
    independent z₀ z₁ = (fair z₀ + fair z₁) / 2 := by
  unfold independent fair
  ring

theorem independent_lower (z₀ z₁ : ℝ) : log 2 ≤ independent z₀ z₁ := by
  rw [independent_eq]
  linarith only [fair_lower z₀, fair_lower z₁]

theorem balanced_gain (z₀ z₁ : ℝ) :
    independent z₀ z₁ - matched z₀ z₁ = (z₁ - z₀) / 4 := by
  simp [independent,matched,loss]
  ring

theorem gain_pos_iff (z₀ z₁ : ℝ) :
    matched z₀ z₁ < independent z₀ z₁ ↔ z₀ < z₁ := by
  rw [← sub_pos, balanced_gain]
  constructor <;> intro h <;> linarith

/-- When a separate control uses a different cue, the change in its
fair-label score must be added to the matched-score diagnostic. -/
theorem control_decomposition (w₀ w₁ z₀ z₁ : ℝ) :
    independent w₀ w₁ - matched z₀ z₁ =
      (z₁ - z₀) / 4 + (independent w₀ w₁ - independent z₀ z₁) := by
  rw [← balanced_gain]
  ring

variable {J : Type*}

/-- Matched loss across equally weighted replicates within each stratum
is covered by taking weights 1/(number of replicates). Any common weights
can be used. No independence between replicates is assumed. -/
theorem weighted_gain (s : Finset J) (w z₀ z₁ : J → ℝ) :
    (∑ j ∈ s, w j * independent (z₀ j) (z₁ j)) -
      (∑ j ∈ s, w j * matched (z₀ j) (z₁ j)) =
    ((∑ j ∈ s, w j * z₁ j) - (∑ j ∈ s, w j * z₀ j)) / 4 := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sub, balanced_gain]
  ring

theorem weighted_lower (s : Finset J) (w z : J → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hw1 : ∑ j ∈ s, w j = 1) :
    log 2 ≤ ∑ j ∈ s, w j * fair (z j) := by
  calc
    log 2 = ∑ j ∈ s, w j * log 2 := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (fair_lower _) (hw j hj)

end ShadeInfo.WorkPair
