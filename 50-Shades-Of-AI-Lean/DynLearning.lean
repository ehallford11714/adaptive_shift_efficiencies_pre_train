import InfoRisk

/-!
Optimal schedules for an explicitly readable scalar feature.
On a fixed observation, terminal squared prediction loss plus a quadratic
cost of feature updates has an exact finite-horizon solution. The feature
class in this module is unrestricted on the occupied input labels.
-/

noncomputable section
set_option autoImplicit false
namespace ShadeInfo.Learning
open Finset Risk

/-- Velocity of the optimal scalar path, held constant through the horizon. -/
def velocity (m h η : ℝ) (n : ℕ) : ℝ := (m - h) / (η + n)

/-- Energy of deviations from a reference velocity. -/
def energy (h : ℕ → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑ t ∈ range n, (h (t+1) - h t - v)^2

theorem velocity_eq (m h : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (η + n) * velocity m h η n = m - h := by
  unfold velocity
  exact mul_div_cancel₀ _ (by positivity)

theorem energy_shift (h : ℕ → ℝ) (n : ℕ) (v : ℝ) :
    energy h n v = energy h n 0 - 2*v*(h n - h 0) + n * v^2 := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    unfold energy at *
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]
    ring

theorem quadratic_identity (h : ℕ → ℝ) (m : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    let v := velocity m (h 0) η n
    (m - h n)^2 + η * energy h n 0 =
      η / (η + n) * (m - h 0)^2 +
        ((m - h n - η * v)^2 + η * energy h n v) := by
  dsimp only
  rw [energy_shift h n (velocity m (h 0) η n)]
  unfold velocity
  have hd : 0 < η + n := by positivity
  field_simp
  ring

theorem scalar_bound (h : ℕ → ℝ) (m : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    η / (η + n) * (m - h 0)^2 ≤ (m - h n)^2 + η * energy h n 0 := by
  rw [quadratic_identity h m hη n]
  refine le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg hη.le ?_))
  exact sum_nonneg fun _ _ => sq_nonneg _

def segment (m h η : ℝ) (n t : ℕ) : ℝ := h + t * velocity m h η n

theorem segment_exact (m h : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (m - segment m h η n n)^2 + η * energy (segment m h η n) n 0 =
      η / (η + n) * (m-h)^2 := by
  have start : segment m h η n 0 = h := by simp [segment]
  have stop : m - segment m h η n n - η * velocity m h η n = 0 := by
    unfold segment
    linarith [velocity_eq m h hη n]
  have zero : energy (segment m h η n) n (velocity m h η n) = 0 := by
    apply sum_eq_zero
    intro t _
    simp only [segment, Nat.cast_succ]
    ring
  rw [quadratic_identity _ _ hη n, start, stop, zero]
  ring

variable {X A : Type*} [Fintype X] {w : X → ℝ}

/-- The update cost is averaged over the original source distribution. -/
def movement (w : X → ℝ) (p : X → A) (h : ℕ → A → ℝ) (n : ℕ) : ℝ :=
  ∑ x, w x * energy (fun t => h t (p x)) n 0

def objective (w : X → ℝ) (p : X → A) (q : X → ℝ) (η : ℝ) (n : ℕ)
    (h : ℕ → A → ℝ) : ℝ := loss w p q (h n) + η * movement w p h n

def schedule (w : X → ℝ) (p : X → A) (q : X → ℝ) (f : A → ℝ)
    (η : ℝ) (n t : ℕ) (a : A) : ℝ :=
  segment (mean w p q a) (f a) η n t

theorem schedule_initial (w : X → ℝ) (p : X → A) (q : X → ℝ) (f : A → ℝ)
    (η : ℝ) (n : ℕ) : schedule w p q f η n 0 = f := by
  funext a
  simp [schedule, segment]

theorem objective_decompose (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (η : ℝ) (n : ℕ) (h : ℕ → A → ℝ) :
    objective w p q η n h = irreducible w p q +
      ∑ x, w x * ((mean w p q (p x) - h n (p x))^2 +
        η * energy (fun t => h t (p x)) n 0) := by
  rw [objective, decomposition hw p q, add_assoc]
  congr 1
  unfold loss discrepancy movement
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply, estimate]
  ring

/-- A lower bound for any sequence of scalar features, including repeated states. -/
theorem schedule_bound (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    {η : ℝ} (hη : 0 < η) (n : ℕ) (h : ℕ → A → ℝ) :
    irreducible w p q + η / (η+n) * loss w p (estimate w p q) (h 0) ≤
      objective w p q η n h := by
  rw [objective_decompose hw p q]
  apply add_le_add_left
  unfold loss discrepancy
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalar_bound (fun t => h t (p x))
    (mean w p q (p x)) hη n) (hw x)

theorem schedule_value (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    objective w p q η n (schedule w p q f η n) =
      irreducible w p q + η / (η+n) * loss w p (estimate w p q) f := by
  rw [objective_decompose hw p q]
  congr 1
  unfold loss discrepancy
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_left_comm (η / (η+n))]
  exact congrArg (fun u => w x * u) (segment_exact (mean w p q (p x)) (f (p x)) hη n)

/-- Exact optimum over every update path starting at a prescribed feature. -/
theorem learning_optimum (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    IsLeast {z | ∃ h : ℕ → A → ℝ, h 0 = f ∧ objective w p q η n h = z}
      (irreducible w p q + η / (η+n) * loss w p (estimate w p q) f) := by
  constructor
  · exact ⟨schedule w p q f η n, schedule_initial _ _ _ _ _ _, schedule_value hw p q f hη n⟩
  · rintro z ⟨h,rfl,rfl⟩
    exact schedule_bound hw p q hη n h

end ShadeInfo.Learning
