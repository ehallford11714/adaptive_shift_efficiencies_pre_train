import SharpApprox
import SharpAlgebra
import SharpContact

/-!
# The error quantities and the ratio definition

D is the supremum of the errors for all pairs and all blend weights.
E is the least attainable uniform error radius of an affine fit.
These real-valued definitions are used on curves continuous on [0,1].
The ratio characterization includes d = 0 using the real supremum
convention for the empty set.
-/
noncomputable section
set_option autoImplicit false
namespace Sharp
open Set
variable {d : ℕ} {f : ℝ → Space d} {r C : ℝ}
local notation "I" => Icc (0 : ℝ) 1

/-- The measured deviations at all input pairs and blend weights. -/
def blendErrors (f : ℝ → Space d) : Set ℝ :=
  {q | ∃ x ∈ I, ∃ z ∈ I, ∃ t ∈ I,
    q = ‖f ((1-t)*x+t*z) - ((1-t) • f x + t • f z)‖}

def D (f : ℝ → Space d) : ℝ := sSup (blendErrors f)

def E (f : ℝ → Space d) : ℝ := sInf {r : ℝ | Fit I f r}

theorem D_nonneg (f : ℝ → Space d) : 0 ≤ D f := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,_,z,_,t,_,rfl⟩
  exact norm_nonneg _

private theorem fit_radius_nonneg (h : Fit I f r) : 0 ≤ r := by
  obtain ⟨a,b,h⟩ := h
  exact (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one))

theorem E_nonneg (f : ℝ → Space d) : 0 ≤ E f :=
  Real.sInf_nonneg (fun _ h => fit_radius_nonneg h)

theorem blendErrors_bdd (hf : ContinuousOn f I) : BddAbove (blendErrors f) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨M + M, ?_⟩
  rintro _ ⟨x,hx,z,hz,t,ht,rfl⟩
  have hx' := sub_nonneg.mpr ht.2
  have hy : (1-t)*x+t*z ∈ I := by
    refine ⟨add_nonneg (mul_nonneg hx' hx.1) (mul_nonneg ht.1 hz.1), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hx.2 hx', mul_le_mul_of_nonneg_left hz.2 ht.1]
  apply (norm_sub_le _ _).trans
  apply add_le_add (hM _ hy)
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hx', Real.norm_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left (hM x hx) hx',
    mul_le_mul_of_nonneg_left (hM z hz) ht.1]

theorem defect_D (hf : ContinuousOn f I) : Defect I f (D f) := by
  apply (defect_unit_iff_blends (D_nonneg f)).mpr
  intro x hx z hz t ht
  exact le_csSup (blendErrors_bdd hf) ⟨x,hx,z,hz,t,ht,rfl⟩

theorem D_le_iff (hf : ContinuousOn f I) : D f ≤ r ↔ Defect I f r := by
  constructor
  · intro h x hx y hy z hz hxy hyz
    exact (defect_D hf x hx y hy z hz hxy hyz).trans h
  · intro h
    have hr : 0 ≤ r := (norm_nonneg _).trans (h 0 (left_mem_Icc.mpr zero_le_one)
      (1/2) (by constructor <;> norm_num) 1 (right_mem_Icc.mpr zero_le_one)
      (by norm_num) (by norm_num))
    refine Real.sSup_le ?_ hr
    rintro _ ⟨x,hx,z,hz,t,ht,rfl⟩
    exact (defect_unit_iff_blends hr).mp h x hx z hz t ht

/-- One line achieves the infimum. -/
theorem fit_E (hf : ContinuousOn f I) : Fit I f (E f) := by
  let s : Set ℝ := {r | Fit I f r}
  have hs : s.Nonempty :=
    ⟨1 * D f, good_one d f _ (D_nonneg f) hf (defect_D hf)⟩
  obtain ⟨a,b,h⟩ := fit_all_thresholds f s hs (fun _ hr => hr)
  exact ⟨a,b,fun t ht => le_csInf hs (fun q hq => h q hq t ht)⟩

theorem E_le_iff (hf : ContinuousOn f I) : E f ≤ r ↔ Fit I f r := by
  constructor
  · intro h
    obtain ⟨a,b,ha⟩ := fit_E hf
    exact ⟨a,b,fun t ht => (ha t ht).trans h⟩
  · intro h
    exact csInf_le ⟨0,fun _ hq => fit_radius_nonneg hq⟩ h

theorem E_zero_iff_D_zero (hf : ContinuousOn f I) : E f = 0 ↔ D f = 0 := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x = 0 ↔ x ≤ 0 := ⟨fun h => h.le, fun h => le_antisymm h hx⟩
  rw [aux _ (E_nonneg f), aux _ (D_nonneg f),
      E_le_iff hf, D_le_iff hf, defect_zero_iff_fit]

theorem good_iff_values (hc : 0 ≤ C) :
    Good d C ↔ ∀ f : ℝ → Space d, ContinuousOn f I → E f ≤ C * D f := by
  constructor
  · intro h f hf
    exact (E_le_iff hf).mpr (h f _ (D_nonneg f) hf (defect_D hf))
  · intro h f δ _ hf hd
    exact (E_le_iff hf).mp ((h f hf).trans
      (mul_le_mul_of_nonneg_left ((D_le_iff hf).mpr hd) hc))

/-- The sharp threshold equals the worst ratio on nonaffine curves. -/
theorem const_eq_sSup (d : ℕ) :
    const d = sSup {R : ℝ | ∃ f : ℝ → Space d, ContinuousOn f I ∧
      0 < D f ∧ R = E f / D f} := by
  let s := {R : ℝ | ∃ f : ℝ → Space d, ContinuousOn f I ∧ 0 < D f ∧ R = E f / D f}
  have hu : ∀ r ∈ s, r ≤ const d := by
    rintro _ ⟨f,hf,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr ((good_iff_values (const_nonneg d)).mp (good_const d) f hf)
  have hn : 0 ≤ sSup s := by
    apply Real.sSup_nonneg
    rintro _ ⟨f,_,hp,rfl⟩
    exact div_nonneg (E_nonneg f) hp.le
  refine le_antisymm (const_le hn ((good_iff_values hn).mpr ?_))
    (Real.sSup_le hu (const_nonneg d))
  intro f hf
  rcases (D_nonneg f).eq_or_lt with hz | hp
  · rw [(E_zero_iff_D_zero hf).mpr hz.symm, ← hz, mul_zero]
  · exact (div_le_iff₀ hp).mp
      (le_csSup (show BddAbove s from ⟨const d,hu⟩) ⟨f,hf,hp,rfl⟩)

end Sharp
