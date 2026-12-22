import WorkLearning
import Mathlib.Data.Real.Sqrt

/-!
# When an update penalty yields a horizon, and when it does not

The first threshold concerns the reoptimized path at every horizon.
The hard-budget problem is different. A free update can jump directly to
the conditional mean if it is known, paying the entire initial excess as
movement. Nothing here charges for finding that conditional mean.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleUpdate
open Risk Learning

variable {η ε J M : ℝ}

/-- The terminal excess of the optimizer, excluding the movement charge. -/
def residual (η J : ℝ) (n : ℕ) := η^2 / (η + n)^2 * J

theorem residual_iff (hη : 0 < η) (hε : 0 < ε) (J : ℝ) (n : ℕ) :
    residual η J n ≤ ε ↔ η * (Real.sqrt (J / ε) - 1) ≤ (n : ℝ) := by
  have hp : 0 < η + (n : ℝ) := by positivity
  have he : η * (Real.sqrt (J / ε) - 1) ≤ (n : ℝ) ↔
      Real.sqrt (J / ε) ≤ (η + n) / η := by
    rw [le_div_iff₀ hη]
    constructor <;> intro h <;> linarith
  rw [he, Real.sqrt_le_left (by positivity), div_pow, div_le_iff₀ hε,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), residual, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  rw [mul_comm J, mul_comm ε]

/-- Natural ceiling already clips a nonpositive threshold to zero. -/
theorem least_horizon (hη : 0 < η) (hε : 0 < ε) (J : ℝ) :
    IsLeast {n : ℕ | residual η J n ≤ ε} ⌈η * (Real.sqrt (J / ε) - 1)⌉₊ := by
  constructor
  · exact (residual_iff hη hε J _).mpr (Nat.le_ceil _)
  · intro n hn
    exact Nat.ceil_le.mpr ((residual_iff hη hε J n).mp hn)

variable {X A : Type*} [Fintype X] {w : X → ℝ}

theorem schedule_iff (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (hε : 0 < ε) (n : ℕ) :
    loss w p q (schedule w p q f η n n) ≤ irreducible w p q + ε ↔
    ⌈η * (Real.sqrt (loss w p (estimate w p q) f / ε) - 1)⌉₊ ≤ n := by
  rw [(split_energy hw p q f hη n).1, add_le_add_iff_left, Nat.ceil_le]
  exact residual_iff hη hε _ _

/-- The target is supplied to this path. The single jump is charged as movement. -/
def jump (f g : A → ℝ) (t : ℕ) : A → ℝ := if t = 0 then f else g

theorem one_step (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (f : A → ℝ) :
    jump f (mean w p q) 0 = f ∧
    loss w p q (jump f (mean w p q) 1) = irreducible w p q ∧
    movement w p (jump f (mean w p q)) 1 = loss w p (estimate w p q) f := by
  refine ⟨by simp [jump],?_,?_⟩
  · rw [decomposition hw]
    simp [loss, discrepancy, estimate, jump]
  · simp [movement, energy, loss, discrepancy, estimate, jump]

/-- A prescribed residual can be attained strictly earlier than by the penalized
optimizer when its movement price is high. -/
theorem price_distinction :
    IsLeast {n : ℕ | residual 2 1 n ≤ 1/4} 2 ∧
    (1 - jump (fun _ : Unit => (0:ℝ)) (fun _ => 1) 1 ())^2 = 0 := by
  constructor
  · constructor
    · change residual 2 1 2 ≤ 1/4
      norm_num [residual]
    · intro n hn
      change residual 2 1 n ≤ 1/4 at hn
      by_contra! h
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl|rfl <;> norm_num [residual] at hn
  · simp [jump]

/-- Squared distance from the initial feature to the closed ball around
the target, expressed in terms of the initial excess and target excess. -/
def required (J ε : ℝ) : ℝ := (max 0 (Real.sqrt J - Real.sqrt ε)) ^ 2

/-- Tune the penalty so that its minimizing endpoint lies exactly at the
boundary of the desired error ball. -/
theorem tuned_price (hε : 0 < ε) (hJ : ε < J) {n : ℕ} (hn : 0 < n) :
    ∃ η : ℝ, 0 < η ∧ residual η J n = ε ∧
      (n : ℝ) / (η+n)^2 * J = required J ε / n := by
  let a := Real.sqrt J
  let b := Real.sqrt ε
  have hb : 0 < b := Real.sqrt_pos.mpr hε
  have hba : b < a := (Real.sqrt_lt_sqrt hε.le hJ)
  have ha : 0 < a := hb.trans hba
  have hgap : 0 < a - b := sub_pos.mpr hba
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha2 : J = a^2 := (Real.sq_sqrt (hε.trans hJ).le).symm
  have hb2 : ε = b^2 := (Real.sq_sqrt hε.le).symm
  have hreq : required J ε = (a-b)^2 := by
    change (max 0 (a-b))^2 = _
    rw [max_eq_right hgap.le]
  have hd : (n : ℝ) * b / (a-b) + n = n * a / (a-b) := by
    field_simp
    ring
  refine ⟨n * b / (a-b), by positivity, ?_, ?_⟩
  · rw [residual, hd, ha2, hb2]
    field_simp
    ring
  · rw [hd, hreq, ha2]
    field_simp
    ring

/-- The hard-budget condition is exact even when the horizon is zero
and the initial feature is already good enough. -/
theorem budget_iff (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hε : 0 < ε) (hM : 0 ≤ M) (n : ℕ) :
    (∃ h : ℕ → A → ℝ, h 0 = f ∧ loss w p q (h n) ≤ irreducible w p q + ε ∧
        movement w p h n ≤ M) ↔
    required (loss w p (estimate w p q) f) ε ≤ (n : ℝ) * M := by
  let J := loss w p (estimate w p q) f
  rcases le_or_gt J ε with h|h
  · have hzero : required J ε = 0 := by
      rw [required,max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
      simp
    constructor
    · intro _
      change required J ε ≤ _
      rw [hzero]
      positivity
    · intro _
      refine ⟨fun _ => f,rfl,?_,?_⟩
      · rw [decomposition hw p q f]
        exact add_le_add_left h _
      · simpa [movement, energy] using hM
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n
    have hreq : 0 < required J ε := by
      have hgap := sub_pos.mpr (Real.sqrt_lt_sqrt hε.le h)
      rw [required, max_eq_right hgap.le]
      positivity
    constructor
    · rintro ⟨g,hg,hl,_⟩
      rw [hg, decomposition hw p q f,add_le_add_iff_left] at hl
      exact False.elim ((not_le.mpr h) hl)
    · intro hbad
      simp only [Nat.cast_zero,zero_mul] at hbad
      exact False.elim ((not_le.mpr hreq) hbad)
  obtain ⟨η,hη,he,hm⟩ := tuned_price hε h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let g := schedule w p q f η n
  have hg : g 0 = f := schedule_initial _ _ _ _ _ _
  obtain ⟨h₁,h₂⟩ := split_energy hw p q f hη n
  have hl : loss w p q (g n) = irreducible w p q + ε := by
    unfold residual at he
    exact h₁.trans (congrArg (fun z => irreducible w p q + z) he)
  have hm' : movement w p g n = required J ε / n := h₂.trans hm
  have hmin : ∀ u : ℕ → A → ℝ, u 0 = f →
      objective w p q η n g ≤ objective w p q η n u := by
    intro u hu
    rw [show g = schedule w p q f η n from rfl, schedule_value hw p q f hη n]
    have ht := schedule_bound hw p q hη n u
    rwa [hu] at ht
  change _ ↔ required J ε ≤ _
  rw [mul_comm (n:ℝ) M, ← div_le_iff₀ hn', ← hm']
  constructor
  · rintro ⟨u,hu,h₁',h₂'⟩
    have ht := hmin u hu
    unfold objective at ht
    have hmove : movement w p g n ≤ movement w p u n := by
      apply le_of_mul_le_mul_left _ hη
      linarith only [ht,hl,h₁']
    exact hmove.trans h₂'
  · intro hfeasible
    exact ⟨g,hg,hl.le,hfeasible⟩

/-- The least horizon for simultaneous excess and movement constraints. -/
theorem least_budget_horizon (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hε : 0 < ε) (hM : 0 < M) :
    IsLeast {n : ℕ | ∃ h : ℕ → A → ℝ, h 0 = f ∧
       loss w p q (h n) ≤ irreducible w p q + ε ∧ movement w p h n ≤ M}
      ⌈required (loss w p (estimate w p q) f) ε / M⌉₊ := by
  constructor
  · exact (budget_iff hw p q f hε hM.le _).mpr ((div_le_iff₀ hM).mp (Nat.le_ceil _))
  · intro n hn
    exact Nat.ceil_le.mpr ((div_le_iff₀ hM).mpr ((budget_iff hw p q f hε hM.le n).mp hn))

end ShadeInfo.ScaleUpdate
