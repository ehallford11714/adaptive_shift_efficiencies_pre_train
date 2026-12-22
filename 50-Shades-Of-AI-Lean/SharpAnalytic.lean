import SharpRamp

/-!
# Holomorphic traces and the topology of calibrated channels

Entire curves with values in complex Euclidean space have the same real-segment
constant as their real coordinate models. Increasing normalized real polynomial
channels are homeomorphisms of the unit interval. Their derivative estimates
give a quantitative bound on the distortion of distances.
-/
noncomputable section
set_option autoImplicit false
namespace Sharp
open Set
open scoped Polynomial

variable {d : ℕ} {C η : ℝ}

/-- Complex differentiability is required on the whole complex plane.
    Only the restriction to the real segment enters the two error bounds. -/
def VectorEntireGood (d : ℕ) (C : ℝ) : Prop :=
  ∀ (g : ℂ → EuclideanSpace ℂ (Fin d)), Differentiable ℂ g →
    ∀ (δ : ℝ), 0 ≤ δ → Defect (Icc 0 1) (fun t : ℝ => g (t : ℂ)) δ →
    Fit (Icc 0 1) (fun t : ℝ => g (t : ℂ)) (C*δ)

theorem VectorEntireGood.poly (h : VectorEntireGood d C) : VectorPolyGood ℂ d C := by
  intro p
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm
  let f : ℂ → Fin d → ℂ := fun z i => (p i).eval z
  have hf : Differentiable ℂ f := differentiable_pi.mpr fun i => (p i).differentiable
  exact h (e ∘ f) (e.differentiable.comp hf)

theorem vector_entire_iff : VectorEntireGood d C ↔ Good (2*d) C := by
  constructor
  · exact fun h => complex_vector_polynomial_iff.mp h.poly
  · intro h g hg δ hδ hd
    exact (complex_fin_iff d).mpr h _ δ hδ
      (hg.continuous.comp Complex.continuous_ofReal).continuousOn hd

theorem vector_entire_constant (d : ℕ) :
    sInf {C : ℝ | 0 ≤ C ∧ VectorEntireGood d C} = const (2*d) := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => vector_entire_iff

variable {p : Fin d → ℝ[X]}

theorem IsRamp.bijOn (h : IsRamp p η) (i : Fin d) :
    BijOn (fun t => (p i).eval t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  obtain ⟨h0,h1,hm,_⟩ := h i
  refine ⟨h.mapsTo i,hm.injOn,?_⟩
  have ht := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) (p i).continuous.continuousOn
  rw [h0,h1] at ht
  exact ht

/-- Each channel gives an order-preserving change of coordinates. -/
def IsRamp.homeomorph (h : IsRamp p η) (i : Fin d) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := by
  let f := MapsTo.restrict _ _ _ (h.mapsTo i)
  have hm : StrictMono f := fun x y hxy => (h i).2.2.1 x.prop y.prop hxy
  exact (hm.orderIsoOfSurjective f (h.bijOn i).bijective.2).toHomeomorph

theorem IsRamp.homeomorph_apply (h : IsRamp p η) (i : Fin d) (t : Icc (0 : ℝ) 1) :
    ↑(h.homeomorph i t) = (p i).eval (t : ℝ) := rfl

/-- For tolerances strictly below one the lower bound is positive on every
    nondegenerate segment, controlling the inverse calibration as well. -/
theorem IsRamp.distortion (h : IsRamp p η) (i : Fin d)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (1-η) * |y-x| ≤ |(p i).eval y - (p i).eval x| ∧
      |(p i).eval y - (p i).eval x| ≤ (1+η) * |y-x| := by
  have Ho (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
      (1-η) * |v-u| ≤ |(p i).eval v - (p i).eval u| ∧
        |(p i).eval v - (p i).eval u| ≤ (1+η) * |v-u| := by
    rw [abs_of_nonneg (sub_nonneg.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr ((h i).2.2.1.monotoneOn hu hv huv))]
    have hd := (p i).differentiable
    constructor
    · refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv
        hd.continuous.continuousOn hd.differentiableOn ?_ u hu v hv huv
      intro t ht
      rw [Polynomial.deriv]
      linarith [(abs_le.mp ((h i).2.2.2 t (interior_subset ht))).1]
    · refine (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le
        hd.continuous.continuousOn hd.differentiableOn ?_ u hu v hv huv
      intro t ht
      rw [Polynomial.deriv]
      linarith [(abs_le.mp ((h i).2.2.2 t (interior_subset ht))).2]
  rcases le_total x y with hxy|hyx
  · exact Ho _ _ hx hy hxy
  · rw [abs_sub_comm y x, abs_sub_comm ((p i).eval y) ((p i).eval x)]
    exact Ho _ _ hy hx hyx

end Sharp
