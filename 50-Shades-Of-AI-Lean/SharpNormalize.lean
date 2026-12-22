import SharpBasic
import Mathlib.Tactic.Module

/-!
# Normalization by endpoint detrending

The residual after subtracting the endpoint chord lies in the closed ball
of radius δ. For δ > 0, division by δ passes to the unit problem. The
degenerate case δ = 0 already forces the endpoint chord to fit exactly.
-/
set_option autoImplicit false
noncomputable section
namespace Sharp
open Set

def UnitGood (d : ℕ) (C : ℝ) : Prop :=
  ∀ f : ℝ → Space d, (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1) →
    Defect (Set.Icc (0 : ℝ) 1) f 1 → Fit (Set.Icc (0 : ℝ) 1) f C

namespace Normalize
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def residual (f : ℝ → V) (t : ℝ) := f t - (f 0 + t • (f 1 - f 0))

theorem residual_bound {f : ℝ → V} {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : Defect (Icc (0 : ℝ) 1) f δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖residual f t‖ ≤ δ := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    simpa [residual] using hδ
  rcases ht.2.eq_or_lt with h1 | h1
  · subst t
    have he : residual f 1 = 0 := by unfold residual; module
    rwa [he, norm_zero]
  have h := hD 0 (left_mem_Icc.mpr zero_le_one) t ht 1
    (right_mem_Icc.mpr zero_le_one) h0 h1
  simp only [sub_zero, div_one] at h
  have he : residual f t = f t - ((1-t) • f 0 + t • f 1) := by
    unfold residual
    module
  rwa [he]

theorem residual_defect {s : Set ℝ} {f : ℝ → V} {δ : ℝ}
    (hD : Defect s f δ) : Defect s (residual f) δ := by
  intro x hx y hy z hz hxy hyz
  let l := (y-x)/(z-x)
  have hl : (1-l)*x + l*z = y := by
    have e : l*(z-x) = y-x := div_mul_cancel₀ _ (sub_ne_zero.mpr (hxy.trans hyz).ne')
    linarith
  have line : f 0 + y • (f 1 - f 0) =
      (1-l) • (f 0 + x • (f 1 - f 0)) + l • (f 0 + z • (f 1 - f 0)) := by
    calc
      _ = f 0 + ((1-l)*x + l*z) • (f 1 - f 0) := by rw [hl]
      _ = _ := by module
  have he : residual f y - ((1-l) • residual f x + l • residual f z) =
      f y - ((1-l) • f x + l • f z) := by
    unfold residual
    rw [line]
    module
  rw [he]
  exact hD x hx y hy z hz hxy hyz

theorem unit_bound {f : ℝ → V} {δ : ℝ} (hδ : 0 < δ)
    (hD : Defect (Icc (0 : ℝ) 1) f δ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖δ⁻¹ • residual f t‖ ≤ 1 := by
  intro t ht
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  exact (inv_mul_le_iff₀ hδ).mpr (by simpa using residual_bound hδ.le hD t ht)

theorem unit_defect {s : Set ℝ} {f : ℝ → V} {δ : ℝ} (hδ : 0 < δ)
    (hD : Defect s f δ) : Defect s (fun t => δ⁻¹ • residual f t) 1 := by
  intro x hx y hy z hz hxy hyz
  let l := (y-x)/(z-x)
  have he : δ⁻¹ • residual f y -
      ((1-l) • δ⁻¹ • residual f x + l • δ⁻¹ • residual f z) =
      δ⁻¹ • (residual f y - ((1-l) • residual f x + l • residual f z)) := by module
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  apply (inv_mul_le_iff₀ hδ).mpr
  rw [mul_one]
  exact residual_defect hD x hx y hy z hz hxy hyz

end Normalize

open Normalize in
theorem good_of_unit {d : ℕ} {C : ℝ} (h : UnitGood d C) : Good d C := by
  intro f δ hδ _hcont hD
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    rw [mul_zero]
    exact ⟨f 0, f 1 - f 0, residual_bound le_rfl hD⟩
  obtain ⟨a,b,hab⟩ := h _ (unit_bound hpos hD) (unit_defect hpos hD)
  refine ⟨f 0 + δ • a, f 1 - f 0 + δ • b, ?_⟩
  intro t ht
  have he : f t - (f 0 + δ • a + t • (f 1 - f 0 + δ • b)) =
      δ • (δ⁻¹ • residual f t - (a + t • b)) := by
    rw [smul_sub, smul_inv_smul₀ hpos.ne']
    unfold Normalize.residual
    module
  rw [he, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hab t ht) hpos.le

theorem good_one (d : ℕ) : Good d 1 := by
  apply good_of_unit
  intro f hf _
  exact ⟨0, 0, fun t ht => by simpa using hf t ht⟩

end Sharp
