import InfoFour
import InfoEntropy

/-!
# Entropy calculations for the four-state source

All displayed values are in nats. The two coordinate readings p and z are
injective. The binary readings r and block each have entropy log 2 and
together distinguish every state, while neither determines the other.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Four

open ShadeInfo.Entropy

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), two_mul]

theorem entropy_constant_mass {A : Type*} {f : Fin 4 → A} {c : ℝ}
    (hm : ∀ i, mass w f (f i) = 1 / c) : H w f = Real.log c := by
  unfold H
  simp only [hm, one_div, Real.log_inv, neg_mul_neg, ← Finset.sum_mul, normalized, one_mul]

theorem entropy_of_injective {A : Type*} {f : Fin 4 → A} (hf : Function.Injective f) :
    H w f = Real.log 4 := by
  apply entropy_constant_mass
  intro i
  simp [mass, hf.eq_iff, w]

theorem H_p : H w p = Real.log 4 := entropy_of_injective p_inj

theorem H_z : H w z = Real.log 4 := entropy_of_injective z_inj

theorem H_r : H w r = Real.log 2 := by
  apply entropy_constant_mass
  intro i
  rw [mass, Fin.sum_univ_four]
  rw [show r 0 = 0 by rfl, show r 1 = 1 by rfl, show r 2 = 0 by rfl, show r 3 = 1 by rfl]
  fin_cases i <;> norm_num [r,w]

theorem H_r_lt_p : H w r < H w p := by
  rw [H_r,H_p]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem cond_z_p : Entropy.cond w z p = 0 :=
  (cond_zero_iff_full w_pos).mpr (fun _ _ h => congrArg z (p_inj h))

theorem cond_p_z : Entropy.cond w p z = 0 :=
  (cond_zero_iff_full w_pos).mpr (fun _ _ h => congrArg p (z_inj h))

theorem cond_r_p : Entropy.cond w r p = 0 :=
  (cond_zero_iff_full w_pos).mpr refines

theorem cond_r_z : Entropy.cond w r z = 0 :=
  (cond_zero_iff_full w_pos).mpr (fun _ _ h => congrArg r (z_inj h))

theorem cond_z_r : Entropy.cond w z r = Real.log 2 := by
  have h := conditional_balance (fun i => (w_pos i).le) z r
  rw [H_z,H_r,cond_r_z,log_four] at h
  linarith

theorem cond_p_r : Entropy.cond w p r = Real.log 2 := by
  have h := conditional_balance (fun i => (w_pos i).le) p r
  rw [H_p,H_r,cond_r_p,log_four] at h
  linarith

/-- A second binary reading whose partition crosses that of r. -/
def block : Fin 4 → ℝ := ![0, 0, 1, 1]

theorem H_block : H w block = Real.log 2 := by
  apply entropy_constant_mass
  intro i
  rw [mass, Fin.sum_univ_four]
  rw [show block 0 = 0 by rfl, show block 1 = 0 by rfl, show block 2 = 1 by rfl, show block 3 = 1 by rfl]
  fin_cases i <;> norm_num [block,w]

theorem pair_injective : Function.Injective (fun i => (r i,block i)) := by
  intro i j
  simp only [Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> norm_num [r,block]

theorem H_r_block : H w (fun i => (r i,block i)) = Real.log 4 :=
  entropy_of_injective pair_injective

theorem cond_block_r : Entropy.cond w block r = Real.log 2 := by
  have h := H_r_block
  rw [chain_rule (fun i => (w_pos i).le),H_r,log_four] at h
  linarith

theorem cond_r_block : Entropy.cond w r block = Real.log 2 := by
  have h := conditional_balance (fun i => (w_pos i).le) block r
  rw [H_block,H_r,cond_block_r] at h
  linarith

theorem equal_entropy_incomparable :
    H w r = H w block ∧ ¬ Shading.Refines r block ∧ ¬ Shading.Refines block r := by
  refine ⟨H_r.trans H_block.symm,?_,?_⟩
  · intro h
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne
      (((cond_zero_iff_full w_pos).mpr h).symm.trans cond_block_r)
  · intro h
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne
      (((cond_zero_iff_full w_pos).mpr h).symm.trans cond_r_block)

end ShadeInfo.Four
