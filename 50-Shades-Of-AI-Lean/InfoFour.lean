import SharpBasic
import Shading

/-! A four-state source. All distances and probabilities are fixed in advance. -/
noncomputable section
namespace ShadeInfo.Four

def w (_ : Fin 4) : ℝ := 1/4
def p : Fin 4 → ℝ := ![0, 1/3, 2/3, 1]
def r : Fin 4 → ℝ := ![0, 1, 0, 1]
def z : Fin 4 → ℝ := ![0, 2/3, 1/3, 1]

theorem w_pos (i : Fin 4) : 0 < w i := by norm_num [w]

theorem normalized : ∑ i, w i = 1 := by norm_num [w]

theorem p_inj : Function.Injective p := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [p]

theorem z_inj : Function.Injective z := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [z]

theorem refines : Shading.Refines p r := fun _ _ h => congrArg r (p_inj h)

theorem no_reverse : ¬ Shading.Refines r p := by
  intro h
  have H := h 0 2 (by rfl)
  exact (by decide : (0 : Fin 4) ≠ 2) (p_inj H)

end ShadeInfo.Four
