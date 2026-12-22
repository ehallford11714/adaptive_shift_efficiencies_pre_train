import SharpBasic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-!
## A finite witness for the uniform error of a vector affine fit

A single observation cuts out a closed convex cylinder in the parameter
space of affine fits. Such a cylinder need not be compact. Helly's finite
theorem applies to each finite family. The two endpoint constraints then
give a compact set in which all of the finite intersections can be taken.

No continuity of the observations is required for this argument.
-/

set_option autoImplicit false

noncomputable section
namespace Sharp

open Set Module

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parameters of all lines fitting the specified observation to tolerance r. -/
def fitCylinder (x : ℝ) (y : E) (r : ℝ) : Set (E × E) :=
  {p | ‖y - (p.1 + x • p.2)‖ ≤ r}

theorem fitCylinder_closed (x : ℝ) (y : E) (r : ℝ) :
    IsClosed (fitCylinder x y r) := by
  exact isClosed_le
    (continuous_const.sub (continuous_fst.add (continuous_snd.const_smul x))).norm
    continuous_const

theorem fitCylinder_convex (x : ℝ) (y : E) (r : ℝ) :
    Convex ℝ (fitCylinder x y r) := by
  intro p hp q hq a b ha hb hab
  let vp := y - (p.1 + x • p.2)
  let vq := y - (q.1 + x • q.2)
  change ‖vp‖ ≤ r at hp
  change ‖vq‖ ≤ r at hq
  change ‖y - ((a • p.1 + b • q.1) + x • (a • p.2 + b • q.2))‖ ≤ r
  have hsum : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  have hv : y - ((a • p.1 + b • q.1) + x • (a • p.2 + b • q.2)) =
      a • vp + b • vq := by
    dsimp [vp, vq]
    conv_lhs => lhs; rw [← hsum]
    module
  rw [hv]
  calc
    _ ≤ ‖a • vp‖ + ‖b • vq‖ := norm_add_le _ _
    _ = a * ‖vp‖ + b * ‖vq‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)
    _ = r := by rw [← add_mul, hab, one_mul]

variable [FiniteDimensional ℝ E]

/-- The endpoint parameters determine both intercept and slope. -/
theorem compact_endpoints (y₀ y₁ : E) (r : ℝ) :
    IsCompact (fitCylinder 0 y₀ r ∩ fitCylinder 1 y₁ r) := by
  let g : E × E → E × E := fun u => (u.1, u.2 - u.1)
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
  have he : fitCylinder 0 y₀ r ∩ fitCylinder 1 y₁ r =
      g '' (Metric.closedBall y₀ r ×ˢ Metric.closedBall y₁ r) := by
    ext p
    simp only [Set.mem_inter_iff, fitCylinder, Set.mem_setOf_eq, zero_smul,
      add_zero, one_smul, Set.mem_image, Set.mem_prod, Metric.mem_closedBall, g]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨(p.1, p.1 + p.2), ⟨by simpa [dist_eq_norm_sub'] using h₀,
        by simpa [dist_eq_norm_sub'] using h₁⟩, by simp⟩
    · rintro ⟨u, ⟨h₀, h₁⟩, rfl⟩
      simpa [dist_eq_norm_sub', add_sub_cancel] using And.intro h₀ h₁
  rw [he]
  exact ((isCompact_closedBall y₀ r).prod (isCompact_closedBall y₁ r)).image hg

/-- A finite number of data points need be checked at a time, even for an
arbitrary index set. The two endpoint observations are part of the data and
do not increase the witness count. -/
theorem affine_fit_iff_small (x : ι → ℝ) (y : ι → E) (r : ℝ)
    (i₀ i₁ : ι) (h₀ : x i₀ = 0) (h₁ : x i₁ = 1) :
    (∃ a b : E, ∀ i, ‖y i - (a + x i • b)‖ ≤ r) ↔
    (∀ J : Finset ι, J.card ≤ 2 * finrank ℝ E + 1 →
      ∃ a b : E, ∀ i ∈ J, ‖y i - (a + x i • b)‖ ≤ r) := by
  classical
  constructor
  · rintro ⟨a,b,h⟩ J _
    exact ⟨a, b, fun i _ => h i⟩
  intro h
  let F := fun i => fitCylinder (x i) (y i) r
  have hfin (I : Finset ι) : (⋂ i ∈ I, F i).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun i _ => fitCylinder_convex _ _ _) ?_
    intro J _ hJ
    obtain ⟨a,b,hab⟩ := h J (by simpa [Module.finrank_prod, two_mul] using hJ)
    exact ⟨(a,b), Set.mem_biInter fun i hi => hab i hi⟩
  have hc : IsCompact (F i₀ ∩ F i₁) := by
    dsimp [F]
    rw [h₀, h₁]
    exact compact_endpoints _ _ _
  have hall : ((F i₀ ∩ F i₁) ∩ ⋂ i, F i).Nonempty := by
    apply hc.inter_iInter_nonempty F (fun i => fitCylinder_closed _ _ _)
    intro I
    obtain ⟨p,hp⟩ := hfin (insert i₀ (insert i₁ I))
    have H := Set.mem_iInter₂.mp hp
    exact ⟨p, ⟨H i₀ (by simp), H i₁ (by simp)⟩,
      Set.mem_biInter fun i hi => H i (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))⟩
  obtain ⟨p, _, hp⟩ := hall
  exact ⟨p.1, p.2, fun i => Set.mem_iInter.mp hp i⟩

/-- In d dimensions, testing all sets of at most 2d + 1 knots is sufficient.
The local-to-global direction works for curves with no regularity assumptions. -/
theorem good_of_finite {d : ℕ} {C : ℝ} (_hC : 0 ≤ C) (h : FiniteGood d C) :
    Good d C := by
  intro f δ hδ _hcont hD
  let I := Set.Icc (0 : ℝ) 1
  let x : I → ℝ := Subtype.val
  let y : I → Space d := f ∘ x
  let i₀ : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let i₁ : I := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have ha : ∀ J : Finset I, J.card ≤ 2 * finrank ℝ (Space d) + 1 →
      ∃ a b : Space d, ∀ i ∈ J, ‖y i - (a + x i • b)‖ ≤ C*δ := by
    intro J hJ
    let S := J.image x
    have hc : S.card ≤ 2*d+1 := by
      have hf : finrank ℝ (Space d) = d := by simp [Space]
      rw [hf] at hJ
      exact Finset.card_image_le.trans hJ
    have hsub : (S : Set ℝ) ⊆ I := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact i.property
    obtain ⟨a,b,hab⟩ := h S f δ hδ hc
      (fun p hp q hq z hz => hD p (hsub hp) q (hsub hq) z (hsub hz))
    exact ⟨a,b, fun i hi => hab (x i) (Finset.mem_image_of_mem x hi)⟩
  obtain ⟨a,b,hab⟩ := (affine_fit_iff_small x y (C*δ) i₀ i₁ rfl rfl).mpr ha
  exact ⟨a,b,fun t ht => hab ⟨t,ht⟩⟩

/-- For a nonempty family of simultaneously achievable error thresholds,
one line works at every threshold. This also handles a nonattained infimum
of the specified thresholds. -/
theorem fit_all_thresholds (f : ℝ → E) (s : Set ℝ)
    (hs : s.Nonempty) (h : ∀ r ∈ s, Fit (Icc (0 : ℝ) 1) f r) :
    ∃ a b : E, ∀ r ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - (a + t • b)‖ ≤ r := by
  classical
  let F : s → Set (E × E) := fun r => ⋂ t ∈ Icc (0 : ℝ) 1, fitCylinder t (f t) r.val
  have hclosed : ∀ r, IsClosed (F r) :=
    fun r => isClosed_iInter fun t => isClosed_iInter fun _ => fitCylinder_closed _ _ _
  obtain ⟨r₀,hr₀⟩ := hs
  let i₀ : s := ⟨r₀,hr₀⟩
  let K := fitCylinder 0 (f 0) r₀ ∩ fitCylinder 1 (f 1) r₀
  have hcomp : IsCompact K := compact_endpoints _ _ _
  have hI (J : Finset s) : (K ∩ ⋂ i ∈ J, F i).Nonempty := by
    obtain ⟨r, _, hr⟩ :=
      Finset.exists_min_image (insert i₀ J) Subtype.val (Finset.insert_nonempty _ _)
    obtain ⟨a,b,hab⟩ := h r.val r.property
    have hr' : r.val ≤ r₀ := hr i₀ (Finset.mem_insert_self _ _)
    refine ⟨(a,b), ⟨(hab 0 (left_mem_Icc.mpr zero_le_one)).trans hr',
      (hab 1 (right_mem_Icc.mpr zero_le_one)).trans hr'⟩, ?_⟩
    refine mem_iInter₂.mpr fun i hi => mem_iInter₂.mpr fun t ht => ?_
    exact (hab t ht).trans (hr i (Finset.mem_insert_of_mem hi))
  obtain ⟨p, _, hp⟩ := hcomp.inter_iInter_nonempty F hclosed hI
  exact ⟨p.1,p.2,fun r hr t ht => mem_iInter₂.mp (mem_iInter.mp hp ⟨r,hr⟩) t ht⟩

/-- The infimum in the definition of the sharp constant is an actual
universal error bound, provided that some nonnegative bound exists. -/
theorem good_const_of_nonempty {d : ℕ} (h : ∃ C, 0 ≤ C ∧ Good d C) :
    Good d (const d) := by
  intro f δ hδ hcont hD
  obtain ⟨C,hC,hG⟩ := h
  rcases hδ.eq_or_lt with h0 | hpos
  · subst δ
    simpa only [mul_zero] using hG f 0 le_rfl hcont hD
  let s := {r : ℝ | 0 ≤ r ∧ Good d r}
  let radii := (fun r : ℝ => r * δ) '' s
  have hs : s.Nonempty := ⟨C,hC,hG⟩
  have hr : radii.Nonempty := hs.image _
  have hf : ∀ r ∈ radii, Fit (Icc (0 : ℝ) 1) f r := by
    rintro _ ⟨c,hc,rfl⟩
    exact hc.2 f δ hδ hcont hD
  obtain ⟨a,b,hab⟩ := fit_all_thresholds f radii hr hf
  refine ⟨a,b, fun t ht => ?_⟩
  apply (div_le_iff₀ hpos).mp
  exact le_csInf hs fun c hc => (div_le_iff₀ hpos).mpr
    (hab (c*δ) ⟨c,hc,rfl⟩ t ht)

end Sharp
