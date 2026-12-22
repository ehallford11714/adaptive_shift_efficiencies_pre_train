import InfoAccess
import SharpValues
import SharpQuotient

/-!
# Continuous affine calibration as restricted decoding

The prediction task and observation are evaluated on the interval subtype.
Continuity bounds each affine residual on the compact interval.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Calibration
open Sharp Access Set

local notation "I" => Icc (0 : ℝ) 1
variable {d : ℕ} {f : ℝ → Space d}

def lines (d : ℕ) : Set (ℝ → Space d) :=
  {g | ∃ a b : Space d, g = fun t => a + t • b}

def uniformAffineRisk (f : ℝ → Space d) : ℝ :=
  risk (fun t : ↥I => t.val) (fun t => f t.val) (lines d)

theorem line_le (hf : ContinuousOn f I) (a b : Space d) :
    E f ≤ err (fun t : ↥I => t.val) (fun t => f t.val) (fun t => a + t • b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.sub (continuous_const.add (continuous_id.smul (continuous_const (y := b)))).continuousOn
      (g := fun t => a + t • b))
  refine (E_le_iff hf).mpr ⟨a,b,fun t ht => ?_⟩
  unfold err
  simp only [dist_eq_norm]
  refine le_ciSup (f := fun u : ↥I => ‖f u.val - (a + u.val • b)‖) ?_ (⟨t,ht⟩ : ↥I)
  refine ⟨M,?_⟩
  rintro _ ⟨u,rfl⟩
  exact hM _ u.property

theorem uniformAffineRisk_eq (hf : ContinuousOn f I) :
    uniformAffineRisk f = E f := by
  have hb : ∀ z ∈ err (fun t : ↥I => t.val) (fun t => f t.val) '' lines d, E f ≤ z := by
    rintro _ ⟨g,⟨a,b,rfl⟩,rfl⟩
    exact line_le hf a b
  obtain ⟨a,b,hfit⟩ := fit_E hf
  have h : (fun t : ℝ => a + t • b) ∈ lines d := ⟨a,b,rfl⟩
  unfold uniformAffineRisk risk
  refine le_antisymm ((csInf_le ⟨E f,hb⟩ (Set.mem_image_of_mem _ h)).trans ?_)
    (le_csInf (Set.Nonempty.image _ ⟨_,h⟩) hb)
  unfold err
  apply ciSup_le
  intro t
  rw [dist_eq_norm]
  exact hfit _ t.property

theorem affine_transfer (hf : ContinuousOn f I) :
    D f / 2 ≤ uniformAffineRisk f ∧ uniformAffineRisk f ≤ const d * D f := by
  rw [uniformAffineRisk_eq hf]
  exact ⟨(error_bounds hf).1,(good_iff_values (const_nonneg d)).mp (good_const d) f hf⟩

theorem sharp_iff {C : ℝ} (hC : 0 ≤ C) :
    const d ≤ C ↔ ∀ f : ℝ → Space d, ContinuousOn f I → uniformAffineRisk f ≤ C * D f := by
  constructor
  · intro hc f hf
    exact (affine_transfer hf).2.trans (mul_le_mul_of_nonneg_right hc (D_nonneg f))
  · intro h
    apply const_le hC
    apply (good_iff_values hC).mpr
    intro f hf
    rw [← uniformAffineRisk_eq hf]
    exact h f hf

end ShadeInfo.Calibration
