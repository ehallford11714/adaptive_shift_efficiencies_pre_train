import InfoEntropy
import InfoAccess
import InfoRisk

/-!
# Recovering information order from geometry and operational comparisons

Finite support is crucial. A finite budget can dominate every task at another
fixed scale exactly when no pair merged by the first reading has to be split.
At positive tolerance, a separate sharp lower bound on the budget remains.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Bridge
open Finset Entropy Lip

variable {X A B : Type*} [Fintype X] [Nonempty X]

/-- The deterministic Blackwell order coincides with zero conditional entropy
and comparison of all deterministic scalar tasks, at full support. -/
theorem content_access {w : X → ℝ} (hw : ∀ x, 0 < w x) (p : X → A) (r : X → B) :
    cond w r p = 0 ↔
    ∀ q : X → ℝ, Access.risk p q Set.univ ≤ Access.risk r q Set.univ :=
  (cond_zero_iff_full hw).trans (Access.risk_order_iff_refines p r).symm

omit [Nonempty X] in
theorem entropy_square_zero {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (p : X → A) (q : X → ℝ) :
    cond w q p = 0 ↔ Risk.irreducible w p q = 0 :=
  (cond_zero_iff_full hw).trans (Risk.irreducible_zero_iff hw).symm

variable [MetricSpace A] [MetricSpace B] {K L η : ℝ}

/-- Use 0 at zero denominator. Merged pairs are tested separately. -/
def required (p : X → A) (r : X → B) (L η : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun xy : X × X =>
    (L * dist (r xy.1) (r xy.2) - 2*η) / dist (p xy.1) (p xy.2)

theorem required_nonneg (p : X → A) (r : X → B) (L η : ℝ) :
    0 ≤ required p r L η := by
  obtain ⟨x⟩ := ‹Nonempty X›
  unfold required
  apply le_sup'_of_le _ (mem_univ (x,x))
  simp

/-- An exact solution of the inverse budget problem for every error tolerance. -/
theorem budget_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (∀ q : X → ℝ, error p q K ≤ error r q L + η) ↔
    (∀ x y, p x = p y → L * dist (r x) (r y) ≤ 2*η) ∧ required p r L η ≤ K := by
  rw [profile_le_iff p r hK hL]
  constructor
  · intro H
    refine ⟨fun x y he => ?_, ?_⟩
    · simpa only [he, dist_self, mul_zero, sub_zero] using H x y
    · unfold required
      apply sup'_le
      rintro ⟨x,y⟩ _
      by_cases he : p x = p y
      · simpa [he] using hK
      · apply (div_le_iff₀ (dist_pos.mpr he)).mpr
        linarith only [H x y]
  · rintro ⟨hm,hb⟩ x y
    by_cases he : p x = p y
    · simpa only [he, dist_self, mul_zero, sub_zero] using hm x y he
    · unfold required at hb
      have h := (div_le_iff₀ (dist_pos.mpr he)).mp (((sup'_le_iff _ _).mp hb) (x,y) (mem_univ _))
      dsimp only at h
      linarith only [h]

theorem feasible_iff (p : X → A) (r : X → B) (hL : 0 ≤ L) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ q : X → ℝ, error p q K ≤ error r q L + η) ↔
    ∀ x y, p x = p y → L * dist (r x) (r y) ≤ 2*η := by
  constructor
  · rintro ⟨_,hK,h⟩
    exact ((budget_iff p r hK hL).mp h).1
  · intro h
    exact ⟨_, required_nonneg p r L η,
      (budget_iff p r (required_nonneg p r L η) hL).mpr ⟨h,le_rfl⟩⟩

/-- Conditional entropy vanishes exactly when some finite decoder budget
on the first reading matches the second reading on every scalar task. -/
theorem entropy_profile {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (p : X → A) (r : X → B) (hL : 0 < L) :
    cond w r p = 0 ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ q : X → ℝ, error p q K ≤ error r q L := by
  rw [cond_zero_iff_full hw]
  have e := feasible_iff (η := 0) p r hL.le
  simp only [add_zero, mul_zero] at e
  rw [e]
  constructor
  · intro h x y he
    rw [h x y he, dist_self, mul_zero]
  · intro h x y he
    apply dist_le_zero.mp
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h x y he) hL

/-- A possibly smaller tolerance cannot remove the collision obstruction. -/
theorem task_budget_iff (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    error p q K ≤ η ↔
    (∀ x y, p x = p y → |q x - q y| ≤ 2*η) ∧ required p q 1 η ≤ K := by
  have h := (profile_le_iff (η := η) p q hK zero_le_one).symm.trans
    (budget_iff p q hK zero_le_one)
  rw [error_le_iff p q hK, fits_iff p q hK]
  simpa only [Real.dist_eq, one_mul] using h

theorem entropy_task {w : X → ℝ} (hw : ∀ x, 0 < w x) (p : X → A) (q : X → ℝ) :
    cond w q p = 0 ↔ ∃ K : ℝ, 0 ≤ K ∧ error p q K = 0 := by
  rw [entropy_profile hw p q zero_lt_one]
  constructor
  · rintro ⟨K,hK,h⟩
    have e : error q q 1 = 0 := (error_eq_zero_iff q q zero_le_one).mpr
      (by intro x y; simp [Real.dist_eq])
    exact ⟨K,hK,le_antisymm ((h q).trans e.le) (error_nonneg p q hK)⟩
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,?_⟩
    have h' := (error_eq_zero_iff p q hK).mp h
    have ha := (profile_le_iff (η := 0) p q hK zero_le_one).mpr
      (by intro x y; simpa [Real.dist_eq] using h' x y)
    simpa using ha

/-- One threshold ties a distributional condition to uniform performance
over every scalar task and determines the least sufficient budget. -/
theorem sharp_transfer {w : X → ℝ} {m : ℝ} (hm : 0 < m) (hw : ∀ x, m ≤ w x)
    (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 < L) :
    (∀ q : X → ℝ, error p q K ≤ error r q L) ↔
      cond w r p < 2 * m * Real.log 2 ∧ required p r L 0 ≤ K := by
  have h := budget_iff (η := 0) p r hK hL.le
  simp only [add_zero,mul_zero] at h
  rw [h,cond_lt_iff_refines hm hw]
  refine and_congr_left' ?_
  constructor
  · intro a x y he
    exact dist_le_zero.mp (le_of_mul_le_mul_left (by rw [mul_zero]; exact a x y he) hL)
  · intro a x y he
    rw [a x y he, dist_self, mul_zero]

/-- If the target has a separation floor, even approximate transfer below
half the scaled separation forces exact informational refinement. -/
theorem small_gap_refines {s : ℝ} (p : X → A) (r : X → B)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hs : ∀ x y, r x ≠ r y → s ≤ dist (r x) (r y))
    (he : 2 * η < L * s)
    (h : ∀ q : X → ℝ, error p q K ≤ error r q L + η) : Shading.Refines p r := by
  intro x y hxy
  by_contra hne
  exact (not_le_of_gt (he.trans_le (mul_le_mul_of_nonneg_left (hs x y hne) hL)))
    (((budget_iff p r hK hL).mp h).1 x y hxy)

end ShadeInfo.Bridge
