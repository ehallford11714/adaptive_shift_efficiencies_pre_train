import SharpValues
import SharpAnalytic

/-!
# Chord errors under composition

For a scalar self-map f of the unit interval, compare g applied to the blend
of f's values with g applied to f of the blended input. The three sides of
the resulting triangle give the upper bound and two converse estimates.
All three estimates hold with no monotonicity assumption on f.
-/
noncomputable section
set_option autoImplicit false
namespace Sharp
open Set
open scoped Polynomial
local notation "I" => Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : ℝ → ℝ} {g : ℝ → V} {r s u K m : ℝ}

theorem Defect.nonneg_unit (hg : Defect I g s) : 0 ≤ s :=
  (norm_nonneg _).trans (hg 0 (left_mem_Icc.mpr zero_le_one)
    (1/2) (by constructor <;> norm_num) 1 (right_mem_Icc.mpr zero_le_one)
    (by norm_num) (by norm_num))

private theorem mix_mem {x z t : ℝ} (hx : x ∈ I) (hz : z ∈ I) (ht : t ∈ I) :
    (1-t)*x+t*z ∈ I :=
  (convex_Icc (𝕜 := ℝ) 0 1) hx hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

omit [NormedSpace ℝ V] in
private theorem comp_difference (hf : Defect I f r) (hm : MapsTo f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖g x - g y‖ ≤ K * |x-y|)
    {x z t : ℝ} (hx : x ∈ I) (hz : z ∈ I) (ht : t ∈ I) :
    ‖g (f ((1-t)*x+t*z)) - g ((1-t)*f x+t*f z)‖ ≤ K*r := by
  apply (hl _ (hm (mix_mem hx hz ht)) _ (mix_mem (hm hx) (hm hz) ht)).trans
  apply mul_le_mul_of_nonneg_left _ hK
  rw [← Real.norm_eq_abs]
  exact (defect_unit_iff_blends hf.nonneg_unit).mp hf x hx z hz t ht

/-- The outer map can have values in any real normed space. -/
theorem Defect.comp (hg : Defect I g s) (hf : Defect I f r) (hm : MapsTo f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖g x - g y‖ ≤ K * |x-y|) :
    Defect I (g ∘ f) (K*r + s) := by
  apply (defect_unit_iff_blends
    (add_nonneg (mul_nonneg hK hf.nonneg_unit) hg.nonneg_unit)).mpr
  intro x hx z hz t ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (comp_difference hf hm hK hl hx hz ht)
    ((defect_unit_iff_blends hg.nonneg_unit).mp hg _ (hm hx) _ (hm hz) t ht))

/-- Lower Lipschitz control prevents hiding a large defect of the inner map. -/
theorem Defect.inner_of_comp (hc : Defect I (g ∘ f) u) (hg : Defect I g s)
    (hm : MapsTo f I I) (hp : 0 < m)
    (hl : ∀ x ∈ I, ∀ y ∈ I, m * |x-y| ≤ ‖g x - g y‖) :
    Defect I f ((u+s)/m) := by
  apply (defect_unit_iff_blends
    (div_nonneg (add_nonneg hc.nonneg_unit hg.nonneg_unit) hp.le)).mpr
  intro x hx z hz t ht
  rw [le_div_iff₀ hp, mul_comm, Real.norm_eq_abs]
  apply (hl _ (hm (mix_mem hx hz ht)) _ (mix_mem (hm hx) (hm hz) ht)).trans
  have he := (defect_unit_iff_blends hg.nonneg_unit).mp hg _ (hm hx) _ (hm hz) t ht
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((defect_unit_iff_blends hc.nonneg_unit).mp hc x hx z hz t ht) he)

/-- Surjectivity allows testing every pair of inputs to the outer map. -/
theorem Defect.outer_of_comp (hc : Defect I (g ∘ f) u) (hf : Defect I f r)
    (hm : MapsTo f I I) (hs : SurjOn f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖g x - g y‖ ≤ K * |x-y|) :
    Defect I g (K*r + u) := by
  apply (defect_unit_iff_blends
    (add_nonneg (mul_nonneg hK hf.nonneg_unit) hc.nonneg_unit)).mpr
  intro a ha b hb t ht
  obtain ⟨x,hx,rfl⟩ := hs ha
  obtain ⟨z,hz,rfl⟩ := hs hb
  have he := comp_difference hf hm hK hl hx hz ht
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he ((defect_unit_iff_blends hc.nonneg_unit).mp hc x hx z hz t ht))

/-- D in one real coordinate. The characterization below makes it independent
    of the choice of the real linear isometry used to write that coordinate. -/
def scalarD (f : ℝ → ℝ) : ℝ := D ((realChart ℝ (Module.finrank_self ℝ)) ∘ f)

theorem scalarD_le_iff (hf : ContinuousOn f I) : scalarD f ≤ r ↔ Defect I f r := by
  let e := realChart ℝ (Module.finrank_self ℝ)
  change D (e ∘ f) ≤ r ↔ _
  rw [D_le_iff (e.continuous.comp_continuousOn hf)]
  refine ⟨fun h => ?_, defect_isometry e⟩
  have he : e.symm ∘ (e ∘ f) = f := funext fun t => e.symm_apply_apply (f t)
  exact he ▸ defect_isometry e.symm h

theorem defect_scalarD (hf : ContinuousOn f I) : Defect I f (scalarD f) :=
  (scalarD_le_iff hf).mp le_rfl

section Values
variable {d : ℕ} {G : ℝ → Space d}

theorem D_comp_le (hf : ContinuousOn f I) (hg : ContinuousOn G I) (hm : MapsTo f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖G x - G y‖ ≤ K * |x-y|) :
    D (G ∘ f) ≤ K * scalarD f + D G :=
  (D_le_iff (hg.comp hf hm)).mpr ((defect_D hg).comp (defect_scalarD hf) hm hK hl)

theorem le_D_comp (hf : ContinuousOn f I) (hg : ContinuousOn G I) (hm : MapsTo f I I)
    (hp : 0 < m) (hl : ∀ x ∈ I, ∀ y ∈ I, m * |x-y| ≤ ‖G x - G y‖) :
    m * scalarD f - D G ≤ D (G ∘ f) := by
  have h := (scalarD_le_iff hf).mpr
    ((defect_D (hg.comp hf hm)).inner_of_comp (defect_D hg) hm hp hl)
  rw [le_div_iff₀ hp, mul_comm] at h
  exact sub_le_iff_le_add.mpr h

theorem le_D_comp_of_surjOn (hf : ContinuousOn f I) (hg : ContinuousOn G I)
    (hm : MapsTo f I I) (hs : SurjOn f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖G x - G y‖ ≤ K * |x-y|) :
    D G - K * scalarD f ≤ D (G ∘ f) := by
  have h := (D_le_iff hg).mpr
    ((defect_D (hg.comp hf hm)).outer_of_comp (defect_scalarD hf) hm hs hK hl)
  exact sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))

/-- A Lipschitz curve reparametrized by a surjective interval map. -/
theorem abs_D_comp_sub (hf : ContinuousOn f I) (hg : ContinuousOn G I)
    (hm : MapsTo f I I) (hs : SurjOn f I I)
    (hK : 0 ≤ K) (hl : ∀ x ∈ I, ∀ y ∈ I, ‖G x - G y‖ ≤ K * |x-y|) :
    |D (G ∘ f) - D G| ≤ K * scalarD f := by
  have h₁ := D_comp_le hf hg hm hK hl
  have h₂ := le_D_comp_of_surjOn hf hg hm hs hK hl
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end Values

/-- If g inverts f on the interval, the two defects are comparable using
    the distortion bounds of f alone. -/
theorem scalarD_inverse_bounds {g : ℝ → ℝ} (hf : ContinuousOn f I)
    (hg : ContinuousOn g I) (hm : MapsTo g I I) (hs : SurjOn g I I)
    (hinv : ∀ t ∈ I, f (g t) = t) (hp : 0 < m) (hK : 0 ≤ K)
    (hl : ∀ x ∈ I, ∀ y ∈ I, m * |x-y| ≤ |f x - f y| ∧ |f x - f y| ≤ K * |x-y|) :
    m * scalarD g ≤ scalarD f ∧ scalarD f ≤ K * scalarD g := by
  have hc : Defect I (f ∘ g) 0 := by
    apply defect_zero_iff_fit.mpr
    refine ⟨0,1, fun t ht => ?_⟩
    simp [hinv t ht]
  constructor
  · have h := (scalarD_le_iff hg).mpr
      (hc.inner_of_comp (defect_scalarD hf) hm hp (fun x hx y hy => by
        rw [Real.norm_eq_abs]
        exact (hl x hx y hy).1))
    rwa [zero_add, le_div_iff₀ hp, mul_comm] at h
  · have h := (scalarD_le_iff hf).mpr
      (hc.outer_of_comp (defect_scalarD hg) hm hs hK (fun x hx y hy => by
        rw [Real.norm_eq_abs]
        exact (hl x hx y hy).2))
    rwa [add_zero] at h

/-- The inverse of a normalized polynomial calibration has controlled defect.
    Its values outside the interval play no role. -/
theorem IsRamp.inverse_bounds {d : ℕ} {p : Fin d → ℝ[X]} {η : ℝ}
    (h : IsRamp p η) (i : Fin d) (hη : 0 ≤ η) (hη' : η < 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g I ∧ MapsTo g I I ∧
      (∀ t ∈ I, (p i).eval (g t) = t) ∧
      (1-η) * scalarD g ≤ scalarD (fun t => (p i).eval t) ∧
      scalarD (fun t => (p i).eval t) ≤ (1+η) * scalarD g := by
  let e := h.homeomorph i
  let g : ℝ → ℝ := fun t => if ht : t ∈ I then ↑(e.symm ⟨t,ht⟩) else 0
  have ge (t : ℝ) (ht : t ∈ I) : g t = ↑(e.symm ⟨t,ht⟩) := dif_pos ht
  have hg : ContinuousOn g I := by
    rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict I g = fun t : I => ↑(e.symm t) := funext fun t => ge t t.prop
    rw [he]
    exact continuous_subtype_val.comp e.symm.continuous
  have hm : MapsTo g I I := fun t ht => by
    rw [ge t ht]
    exact (e.symm ⟨t,ht⟩).prop
  have hs : SurjOn g I I := by
    intro t ht
    refine ⟨e ⟨t,ht⟩, (e ⟨t,ht⟩).prop, ?_⟩
    rw [ge _ (e ⟨t,ht⟩).prop]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)
  have hinv (t : ℝ) (ht : t ∈ I) : (p i).eval (g t) = t := by
    rw [ge t ht]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)
  refine ⟨g,hg,hm,hinv,scalarD_inverse_bounds (p i).continuous.continuousOn
    hg hm hs hinv (sub_pos.mpr hη') (by positivity) ?_⟩
  exact fun _ hx _ hy => h.distortion i hy hx

end Sharp
