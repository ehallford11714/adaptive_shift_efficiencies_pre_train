import InfoFour
import InfoRisk

/-!
# Square risk on the four-state source

The target z is fixed in all comparisons. On p the affine fit is
1/10 + (4/5) t. On r it is 1/6 + (2/3) t. Reading z recovers the target
exactly with the identity map. All coefficients and risks are exact.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Four
open ShadeInfo.Risk

def affineClass : Set (ℝ → ℝ) := {f | ∃ a b : ℝ, f = fun t => a + b * t}

theorem affineClass_nonempty : affineClass.Nonempty :=
  ⟨_, 0, 0, rfl⟩

private theorem nonneg (i : Fin 4) : 0 ≤ w i := (w_pos i).le

/-- The two nonnegative terms quantify the errors in intercept-at-mean and slope. -/
theorem p_loss (a b : ℝ) :
    loss w p z (fun t => a + b*t) =
      1/20 + (a + b/2 - 1/2)^2 + (5/36)*(b-4/5)^2 := by
  norm_num [loss, discrepancy, Fin.sum_univ_succ, w, p, z]
  ring

/-- The coarse reading has only two possible values. This formula is valid for every decoder. -/
theorem r_loss (f : ℝ → ℝ) :
    loss w r z f =
      1/36 + (f 0 - 1/6)^2 / 2 + (f 1 - 5/6)^2 / 2 := by
  norm_num [loss, discrepancy, Fin.sum_univ_succ, w, r, z]
  ring

theorem p_optimal : optimal w p z affineClass = 1/20 := by
  apply le_antisymm
  · apply (optimal_le nonneg p z (F := affineClass)
      (f := fun t => 1/10 + 4/5*t) ⟨_, _, rfl⟩).trans
    rw [p_loss]
    norm_num
  · apply le_csInf (affineClass_nonempty.image _)
    rintro _ ⟨_, ⟨a,b,rfl⟩, rfl⟩
    rw [p_loss]
    linarith only [sq_nonneg (a+b/2-1/2), sq_nonneg (b-4/5)]

theorem r_optimal_of_mem {F : Set (ℝ → ℝ)} (h : (fun t => 1/6 + 2/3*t) ∈ F) :
    optimal w r z F = 1/36 := by
  apply le_antisymm
  · apply (optimal_le nonneg r z h).trans
    rw [r_loss]
    norm_num
  · apply le_csInf (Set.Nonempty.image _ (show F.Nonempty from ⟨_,h⟩))
    rintro _ ⟨f, _, rfl⟩
    rw [r_loss]
    linarith only [sq_nonneg (f 0-1/6), sq_nonneg (f 1-5/6)]

theorem r_optimal : optimal w r z affineClass = 1/36 :=
  r_optimal_of_mem ⟨_, _, rfl⟩

theorem z_optimal : optimal w z z affineClass = 0 := by
  refine le_antisymm ?_ (optimal_nonneg nonneg z z affineClass_nonempty)
  apply (optimal_le nonneg z z (F := affineClass)
      (f := fun t => 0 + 1*t) ⟨_, _, rfl⟩).trans
  exact le_of_eq ((discrepancy_zero_iff nonneg).mpr fun _ _ => by simp)

theorem p_irreducible : irreducible w p z = 0 :=
  (irreducible_zero_iff w_pos).mpr fun _ _ h => congrArg z (p_inj h)

theorem r_irreducible : irreducible w r z = 1/36 := by
  rw [← unrestricted nonneg]
  exact r_optimal_of_mem (Set.mem_univ _)

theorem z_irreducible : irreducible w z z = 0 :=
  (irreducible_zero_iff w_pos).mpr fun _ _ h => h

theorem penalty_values :
    penalty w p z affineClass = 1/20 ∧ penalty w r z affineClass = 0 ∧
    penalty w z z affineClass = 0 := by
  have h₁ := optimal_decomposition nonneg p z affineClass_nonempty
  have h₂ := optimal_decomposition nonneg r z affineClass_nonempty
  have h₃ := optimal_decomposition nonneg z z affineClass_nonempty
  rw [p_optimal, p_irreducible] at h₁
  rw [r_optimal, r_irreducible] at h₂
  rw [z_optimal, z_irreducible] at h₃
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

theorem gain_value : gain w p r z = 1/36 := by
  have h := refinement_identity nonneg refines z
  rw [p_irreducible, r_irreducible, zero_add] at h
  exact h.symm

/-- Strict refinement helps unrestricted prediction and hurts affine prediction. -/
theorem risk_reversal :
    irreducible w p z < irreducible w r z ∧
    optimal w r z affineClass < optimal w p z affineClass ∧
    optimal w p z affineClass - optimal w r z affineClass = 1/45 := by
  rw [p_irreducible, r_irreducible, r_optimal, p_optimal]
  norm_num

end ShadeInfo.Four
