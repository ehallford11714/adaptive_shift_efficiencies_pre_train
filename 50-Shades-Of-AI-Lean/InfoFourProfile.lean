import InfoFour
import InfoBridge

/-!
# An exact crossing of restricted decoder errors

The source and task stay fixed as the Lipschitz budget changes. Coarsening
helps on one interval of budgets and hurts on another. Every formula here
is exact and valid on the entire stated range of real parameters.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Four
open ShadeInfo.Lip

variable {K : ℝ}
set_option maxHeartbeats 800000 in
theorem p_curve (hK : 0 ≤ K) :
    error p z K = max 0 (max (1-K) ((2-K)/3)) / 2 := by
  have h0 := error_nonneg p z hK
  have h1 := pair_le p z hK 0 3
  have h2 := pair_le p z hK 0 1
  rw [show z 0 = 0 by rfl, show z 3 = 1 by rfl, show p 0 = 0 by rfl,
      show p 3 = 1 by rfl,Real.dist_eq] at h1
  rw [show z 0 = 0 by rfl, show z 1 = 2/3 by rfl, show p 0 = 0 by rfl,
      show p 1 = 1/3 by rfl,Real.dist_eq] at h2
  norm_num [abs_div] at h1 h2
  refine le_antisymm ?_ ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_)
  · rw [error_le_iff p z hK,fits_iff p z hK]
    generalize hn : max 0 (max (1-K) ((2-K)/3)) = n
    have ht := le_of_eq hn
    rw [max_le_iff,max_le_iff] at ht
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p,z,Real.dist_eq,abs_div] <;> linarith
  · rw [max_le_iff,max_le_iff]
    exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
theorem r_curve (hK : 0 ≤ K) :
    error r z K = max (1/3) (1-K) / 2 := by
  have h1 := pair_le r z hK 0 3
  have h2 := pair_le r z hK 0 2
  rw [show z 0 = 0 by rfl, show z 3 = 1 by rfl, show r 0 = 0 by rfl,
      show r 3 = 1 by rfl,Real.dist_eq] at h1
  rw [show z 0 = 0 by rfl, show z 2 = 1/3 by rfl, show r 0 = 0 by rfl,
      show r 2 = 0 by rfl,Real.dist_eq] at h2
  norm_num [abs_div] at h1 h2
  refine le_antisymm ?_ ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_)
  · rw [error_le_iff r z hK,fits_iff r z hK]
    generalize hn : max (1/3) (1-K) = n
    have ht := le_of_eq hn
    rw [max_le_iff] at ht
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [r,z,Real.dist_eq,abs_div] <;> linarith
  · rw [max_le_iff]
    exact ⟨by linarith,by linarith⟩

theorem z_curve (hK : 0 ≤ K) :
    error z z K = max 0 (1-K) / 2 := by
  have h1 := pair_le z z hK 0 3
  rw [show z 0 = 0 by rfl, show z 3 = 1 by rfl, Real.dist_eq] at h1
  norm_num at h1
  refine le_antisymm ?_ ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ?_)
  · rw [error_le_iff z z hK,fits_iff z z hK]
    generalize hn : max 0 (1-K) = n
    have ht := le_of_eq hn
    rw [max_le_iff] at ht
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [z,Real.dist_eq,abs_div] <;> linarith
  · rw [max_le_iff]
    have h0 := error_nonneg z z hK
    exact ⟨by linarith,by linarith⟩

theorem coarsening_helps (hK : 0 ≤ K) :
    error r z K < error p z K ↔ 1/2 < K ∧ K < 1 := by
  rw [r_curve hK,p_curve hK]
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),lt_max_iff,lt_max_iff]
  constructor
  · have h1 := le_max_left (1/3:ℝ) (1-K)
    have h2 := le_max_right (1/3:ℝ) (1-K)
    rintro (h|h|h) <;> constructor <;> linarith
  · rintro ⟨ha,hb⟩
    exact Or.inr (Or.inr (max_lt (by linarith) (by linarith)))

theorem coarsening_hurts (hK : 0 ≤ K) :
    error p z K < error r z K ↔ 1 < K := by
  rw [r_curve hK,p_curve hK]
  constructor
  · intro h
    have h1 := le_max_right (1/3:ℝ) (1-K)
    have h2 := le_max_right (0:ℝ) (max (1-K) ((2-K)/3))
    have h3 := le_max_right (1-K) ((2-K)/3)
    have h4 := le_max_left (1-K) ((2-K)/3)
    rcases max_choice (1/3:ℝ) (1-K) with hn|hn <;> linarith
  · intro h
    rw [max_eq_left (show 1-K ≤ 1/3 by linarith)]
    refine (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr ?_
    exact max_lt (by norm_num) (max_lt (by linarith) (by linarith))

end ShadeInfo.Four
