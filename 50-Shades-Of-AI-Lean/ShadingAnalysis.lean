import Shading
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Geometry, topology, and integration of shade readings

The underlying swatches X need no topology for the comparison of two charts.
The coordinate spaces A and B can carry different preassigned structures.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Shading
universe u v w z
variable {X : Type u} {A : Type v} {B : Type w} {D : Type z}

namespace Chart

variable (s : Chart X A) (t : Chart X B)

/-- Fixed coordinate distances agree precisely when they give the same
    distance to every physical pair. -/
theorem isometry_iff [PseudoMetricSpace A] [PseudoMetricSpace B] :
    Isometry (change s t) ↔
    ∀ x y, dist (t.encode x) (t.encode y) = dist (s.encode x) (s.encode y) := by
  rw [isometry_iff_dist_eq]
  exact fixed_comparison_iff s t dist dist

section Topology
variable [TopologicalSpace A] [TopologicalSpace B]

/-- A physical region U appears in the first chart as s.decode ⁻¹' U. -/
def SameOpens : Prop :=
  ∀ U : Set X, IsOpen (s.decode ⁻¹' U) ↔ IsOpen (t.decode ⁻¹' U)

/-- One direction of continuity corresponds to one inclusion of open sets. -/
theorem continuous_iff :
    Continuous (change s t) ↔
    ∀ U : Set X, IsOpen (t.decode ⁻¹' U) → IsOpen (s.decode ⁻¹' U) := by
  constructor
  · intro h U hU
    have v := h.isOpen_preimage (t.decode ⁻¹' U) hU
    simpa only [Set.preimage_preimage, decode_change] using v
  · intro h
    apply continuous_def.mpr
    intro V hV
    have w : IsOpen (t.decode ⁻¹' (t.encode ⁻¹' V)) := by
      simpa only [Set.preimage_preimage, t.encode_decode, Set.preimage_id'] using hV
    exact h (t.encode ⁻¹' V) w

theorem sameOpens_iff :
    SameOpens s t ↔ Continuous (change s t) ∧ Continuous (change t s) := by
  rw [continuous_iff, continuous_iff]
  exact ⟨fun h => ⟨fun U => (h U).mpr, fun U => (h U).mp⟩,
         fun h U => ⟨h.2 U, h.1 U⟩⟩

/-- The canonical transition as a homeomorphism when the two tests agree. -/
def homeomorph (h : SameOpens s t) : A ≃ₜ B where
  toFun := change s t
  invFun := change t s
  left_inv := round_trip s t
  right_inv := round_trip t s
  continuous_toFun := ((sameOpens_iff s t).mp h).1
  continuous_invFun := ((sameOpens_iff s t).mp h).2

theorem regions (h : SameOpens s t) (U : Set A) :
    (IsOpen (change s t '' U) ↔ IsOpen U) ∧
    (IsClosed (change s t '' U) ↔ IsClosed U) ∧
    (IsCompact (change s t '' U) ↔ IsCompact U) ∧
    (IsConnected (change s t '' U) ↔ IsConnected U) := by
  let e := homeomorph s t h
  exact ⟨e.isOpen_image, e.isClosed_image, e.isCompact_image, e.isConnected_image⟩

theorem path_continuity [TopologicalSpace D] (h : SameOpens s t) (γ : D → A) :
    Continuous (change s t ∘ γ) ↔ Continuous γ :=
  (homeomorph s t h).comp_continuous_iff

end Topology

section Integration
variable [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]

/-- Pushing the swatch measure through two successive coordinate maps
    gives the same measure as encoding it directly. -/
theorem map_change (μ : Measure X) (hs : Measurable s.encode)
    (hd : Measurable s.decode) (ht : Measurable t.encode) :
    (μ.map s.encode).map (change s t) = μ.map t.encode := by
  have hc : Measurable (change s t) := ht.comp hd
  rw [Measure.map_map hc hs]
  have e : change s t ∘ s.encode = t.encode := funext (change_encode s t)
  rw [e]

/-- Integrability and the value of the integral both survive.
    We explicitly require integrability to avoid default values of divergent integrals. -/
theorem integral_observe (μ : Measure X) (hs : Measurable s.encode)
    (hd : Measurable s.decode) (f : X → ℝ) (hf : Integrable f μ) :
    Integrable (observe s f) (μ.map s.encode) ∧
    (∫ a, observe s f a ∂(μ.map s.encode)) = ∫ x, f x ∂μ := by
  let e : X ≃ᵐ A :=
    { toFun := s.encode, invFun := s.decode, left_inv := s.decode_encode,
      right_inv := s.encode_decode, measurable_toFun := hs, measurable_invFun := hd }
  have h : (observe s f) ∘ e = f := by
    funext x
    exact congrArg f (s.decode_encode x)
  constructor
  · exact (e.measurableEmbedding.integrable_map_iff (g := observe s f)).mpr (h.symm ▸ hf)
  · change (∫ a, observe s f a ∂(μ.map e)) = _
    rw [integral_map_equiv e (observe s f)]
    exact congrArg (fun g : X → ℝ => ∫ x, g x ∂μ) h

theorem integral_change (μ : Measure X) (hs : Measurable s.encode)
    (hd : Measurable s.decode) (ht : Measurable t.encode) (hu : Measurable t.decode)
    (f : X → ℝ) (hf : Integrable f μ) :
    (∫ a, observe s f a ∂(μ.map s.encode)) =
    (∫ b, observe t f b ∂(μ.map t.encode)) :=
  (integral_observe s μ hs hd f hf).2.trans (integral_observe t μ ht hu f hf).2.symm

end Integration
end Chart

/-- Even a many-to-one palette preserves the integral of an observable
    that depends only on its label, with the corresponding pushed measure. -/
theorem palette_integral [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (p : X → A) (hp : Measurable p)
    (f : X → ℝ) (g : A → ℝ) (hg : Integrable g (μ.map p))
    (h : ∀ x, g (p x) = f x) :
    Integrable f μ ∧ (∫ a, g a ∂(μ.map p)) = ∫ x, f x ∂μ := by
  have he : g ∘ p = f := funext h
  constructor
  · rw [← he]
    exact (integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable).mp hg
  · rw [integral_map hp.aemeasurable hg.aestronglyMeasurable]
    exact congrArg (fun k : X → ℝ => ∫ x, k x ∂μ) he

/-- A probability average over coordinate systems. Each inner integral is the
    same number, so no joint measurability assumption on the family is needed.
    This is an iterated integral, with no exchange of the integration order. -/
theorem average_over_charts [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace D]
    (μ : Measure X) (ν : Measure D) [IsProbabilityMeasure ν] (charts : D → Chart X A)
    (he : ∀ i, Measurable (charts i).encode) (hd : ∀ i, Measurable (charts i).decode)
    (f : X → ℝ) (hf : Integrable f μ) :
    (∫ i, (∫ a, Chart.observe (charts i) f a ∂(μ.map (charts i).encode)) ∂ν)
      = ∫ x, f x ∂μ := by
  have inner : (fun i => ∫ a, Chart.observe (charts i) f a ∂(μ.map (charts i).encode)) =
      (fun _ : D => ∫ x, f x ∂μ) :=
    funext fun i => (Chart.integral_observe (charts i) μ (he i) (hd i) f hf).2
  rw [inner]
  simp

/-! ## Mixing on a continuous blue ramp -/

namespace Calibration

abbrev Tone := ↥unitInterval

/-- The ordinary weighted mixture of readings in [0,1]. -/
def blend (x y t : Tone) : Tone :=
  ⟨(1 - t.val) * x.val + t.val * y.val, by
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) x.property y.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)⟩

theorem blend_endpoints (t : Tone) : blend 0 1 t = t := by
  apply Subtype.ext
  change (1 - t.val) * 0 + t.val * 1 = t.val
  ring

/-- A scalar calibration preserves the ordinary formula for every mixture
    exactly when its graph is the straight chord through its endpoints. -/
theorem blends_iff_affine (F : Tone → ℝ) :
    (∀ x y t, F (blend x y t) = (1 - t.val) * F x + t.val * F y) ↔
    (∀ u : Tone, F u = (1 - u.val) * F 0 + u.val * F 1) := by
  constructor
  · intro h u
    simpa only [blend_endpoints] using h 0 1 u
  · intro h x y t
    rw [h (blend x y t), h x, h y]
    simp only [blend]
    ring

/-- Fixing both endpoints leaves exactly one blend-preserving calibration. -/
theorem fixed_endpoints (F : Tone → ℝ) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (h : ∀ x y t, F (blend x y t) = (1 - t.val) * F x + t.val * F y) :
    ∀ x : Tone, F x = x.val := by
  intro x
  rw [(blends_iff_affine F).mp h x, h0, h1]
  ring

/-- Squaring intensity is a homeomorphism of the closed unit interval. -/
def square : Tone ≃ₜ Tone where
  toFun x := ⟨x.val ^ 2, by
    rw [pow_two]
    exact unitInterval.mul_mem x.property x.property⟩
  invFun y := ⟨Real.sqrt y.val, Real.sqrt_nonneg _, Real.sqrt_le_one.mpr y.property.2⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.property.1)
  right_inv y := Subtype.ext (Real.sq_sqrt y.property.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.pow 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.sqrt

theorem square_order (x y : Tone) : square x ≤ square y ↔ x ≤ y :=
  sq_le_sq₀ (a := x.val) (b := y.val) x.property.1 y.property.1

def half : Tone := ⟨1 / 2, by norm_num [unitInterval]⟩

theorem square_half : (square half).val = 1 / 4 := by
  change ((1 : ℝ) / 2) ^ 2 = 1 / 4
  norm_num

theorem square_changes_distance : dist (square 0) (square half) ≠ dist (0 : Tone) half := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, square_half]
  change |(0 : ℝ) ^ 2 - 1 / 4| ≠ |(0 : ℝ) - 1 / 2|
  norm_num [abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num),
    abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]

theorem square_changes_mix : square (blend 0 1 half) ≠ blend (square 0) (square 1) half := by
  rw [blend_endpoints]
  intro he
  have h := congrArg Subtype.val he
  rw [square_half] at h
  change (1 : ℝ) / 4 = (1 - 1 / 2) * 0 ^ 2 + (1 / 2) * 1 ^ 2 at h
  norm_num at h

end Calibration
end Shading
