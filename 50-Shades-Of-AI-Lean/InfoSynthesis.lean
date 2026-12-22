import InfoRiskEntropy
import InfoBridge
import InfoFourEntropy
import InfoFourProfile
import InfoSquareExample
import SharpFibers

/-!
# Conditional uncertainty, uniform resolution and squared error

The optimal uniform error without a decoder restriction is the eventual
plateau of the Lipschitz curve on finite metric readings. The same number
normalizes the irreducible squared loss in a sharp entropy inequality.
-/
set_option autoImplicit false
noncomputable section

namespace ShadeInfo.Synthesis
open Access Entropy
variable {X A : Type*} [Fintype X] [Nonempty X] {w : X → ℝ}
    (p : X → A) (q : X → ℝ)

def radius (p : X → A) (q : X → ℝ) : ℝ := risk p q Set.univ

theorem diameter_bound (x y : X) (h : p x = p y) :
    |q x - q y| ≤ 2 * radius p q := by
  have hk := fiber_lower (q := q) Set.univ_nonempty h
  rw [Real.dist_eq] at hk
  unfold radius
  linarith

theorem radius_le_iff {ε : ℝ} : radius p q ≤ ε ↔
    ∀ x y, p x = p y → |q x - q y| ≤ 2 * ε := by
  constructor
  · intro he x y h
    linarith only [diameter_bound p q x y h, he]
  · intro h
    obtain ⟨g,hg⟩ := (Shading.factor_real_iff p q ε).mpr h
    refine (risk_le_err p q (Set.mem_univ g)).trans ((err_le_iff p q g).mpr ?_)
    intro x
    simpa only [Real.dist_eq] using hg x

theorem radius_attained : ∃ g : A → ℝ, ∀ x, |q x - g (p x)| ≤ radius p q :=
  (Shading.factor_real_iff p q _).mpr (diameter_bound p q)

theorem mse_bound (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) :
    Risk.irreducible w p q ≤ (radius p q)^2 := by
  obtain ⟨g,hg⟩ := radius_attained p q
  rw [← Risk.unrestricted hw p q]
  apply (Risk.optimal_le hw p q (Set.mem_univ g)).trans
  calc
    Risk.loss w p q g ≤ ∑ x, w x * (radius p q)^2 := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact sq_le_sq.mpr ((hg x).trans (le_abs_self _))
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

theorem entropy_bound (hw : ∀ x, 0 ≤ w x) :
    Real.log 2 * Risk.irreducible w p q ≤ (radius p q)^2 * cond w q p := by
  have h := RiskEntropy.irreducible_entropy hw (diameter_bound p q)
  linarith only [h]

theorem combined_bound (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    {F : Set (A → ℝ)} (hF : F.Nonempty) :
    Risk.optimal w p q F - Risk.penalty w p q F ≤
    (radius p q)^2 * min 1 (cond w q p / Real.log 2) := by
  rw [Risk.optimal_decomposition hw p q hF,add_sub_cancel_right]
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rcases min_choice 1 (cond w q p / Real.log 2) with h|h
  · rw [h,mul_one]
    exact mse_bound p q hw h1
  · rw [h,← mul_div_assoc,le_div_iff₀ hlog,mul_comm]
    exact entropy_bound p q hw

variable [MetricSpace A] {K : ℝ}

theorem radius_le_lip (hK : 0 ≤ K) : radius p q ≤ Lip.error p q K := by
  apply (radius_le_iff p q).mpr
  intro x y he
  simpa only [he,dist_self,mul_zero,sub_zero] using Lip.pair_le p q hK x y

/-- Exact smallest Lipschitz budget at which no further uniform
accuracy can be gained. This includes readings that merge states. -/
theorem plateau_iff (hK : 0 ≤ K) :
    Lip.error p q K = radius p q ↔ Bridge.required p q 1 (radius p q) ≤ K := by
  constructor
  · intro h
    exact ((Bridge.task_budget_iff p q hK).mp h.le).2
  · intro h
    exact le_antisymm ((Bridge.task_budget_iff p q hK).mpr ⟨diameter_bound p q,h⟩)
      (radius_le_lip p q hK)

end ShadeInfo.Synthesis

namespace ShadeInfo.Four
open Synthesis
theorem coarse_radius : radius r z = 1/6 := by
  have h := radius_le_lip r z (K := 1) zero_le_one
  have b := diameter_bound r z 0 2 (by rfl)
  rw [show z 0 = 0 by rfl, show z 2 = 1/3 by rfl] at b
  rw [r_curve zero_le_one] at h
  norm_num [abs_div] at h b
  linarith

theorem coarse_equality :
    Risk.irreducible w r z = (radius r z)^2 * min 1 (Entropy.cond w z r / Real.log 2) := by
  rw [coarse_radius,r_irreducible,cond_z_r,
    div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  norm_num

end ShadeInfo.Four
