import InfoQuantized

/-!
# Cost of copying one task label

Only one endpoint changes on any nontrivial pair. The possible increase in
twice the decoder error is therefore bounded by a single scaled edge length.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip

variable {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A] {K : ℝ}

theorem copy_error_le (p : X → A) (b : X → ℕ) (x y : X) (Δ : ℝ) (hK : 0 ≤ K)
    [DecidableEq X] :
    2 * error p (level Δ (Function.update b y (b x))) K ≤
      2 * error p (level Δ b) K + K * dist (p x) (p y) := by
  rw [mul_comm 2, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    error_le_iff p _ hK, fits_iff p _ hK]
  intro i j
  have hn := error_nonneg p (level Δ b) hK
  have hd : 0 ≤ K * dist (p x) (p y) := mul_nonneg hK dist_nonneg
  by_cases hi : i = y
  · subst i
    by_cases hj : j = y
    · subst j
      rw [sub_self, abs_zero, dist_self, mul_zero]
      linarith only [hn, hd]
    · have h := pair_le p (level Δ b) hK x j
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (p x) (p y) (p j)) hK
      simp only [level, Function.update_self, Function.update_of_ne hj] at h ⊢
      linarith only [h, ht]
  by_cases hj : j = y
  · subst j
    have h := pair_le p (level Δ b) hK i x
    have ht := mul_le_mul_of_nonneg_left (dist_triangle (p i) (p y) (p x)) hK
    rw [dist_comm (p y) (p x)] at ht
    simp only [level, Function.update_self, Function.update_of_ne hi] at h ⊢
    linarith only [h, ht]
  have h := pair_le p (level Δ b) hK i j
  simp only [level, Function.update_of_ne hi, Function.update_of_ne hj] at h ⊢
  linarith only [h, hd]

end ShadeInfo.Lip
