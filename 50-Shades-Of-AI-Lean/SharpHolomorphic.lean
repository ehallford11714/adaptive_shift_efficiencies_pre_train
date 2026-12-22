import SharpNormalize
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville

/-!
# Analytic rigidity, derivative control and quadratic examples

The chord test uses real mixing parameters, including for curves with
complex outputs. Analytic continuation only enters the rigidity theorem.
The derivative estimate explicitly assumes control on a complex circle.
-/
set_option autoImplicit false
noncomputable section
namespace Sharp
open Set Metric

section Rigidity
variable {K V : Type*} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]
    [NormedSpace ℝ V] [IsScalarTower ℝ K V]

/-- Zero defect on the real unit interval determines the entire analytic
map on a preconnected domain containing 0. Values along that interval
need only accumulate at 0 for the identity principle to apply. -/
theorem analytic_rigidity {U : Set K} (hU : IsPreconnected U) (h₀ : (0 : K) ∈ U)
    {f : K → V} (hf : AnalyticOnNhd K f U)
    (h : Defect (Icc (0 : ℝ) 1) (fun t : ℝ => f (t : K)) 0) :
    EqOn f (fun z => f 0 + z • (f 1 - f 0)) U := by
  have hg : AnalyticOnNhd K (fun z => f 0 + z • (f 1 - f 0)) U :=
    analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)
  apply hf.eqOn_of_preconnected_of_mem_closure hg hU h₀
  have hc : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have hmap : MapsTo (RCLike.ofReal : ℝ → K) (Ioo (0 : ℝ) 1)
      ({z | f z = f 0 + z • (f 1 - f 0)} \ {(0 : K)}) := by
    intro t ht
    refine ⟨?_, RCLike.ofReal_ne_zero.mpr ht.1.ne'⟩
    have hx := sub_eq_zero.mp (norm_le_zero_iff.mp
      (Normalize.residual_bound le_rfl h t ⟨ht.1.le,ht.2.le⟩))
    simpa only [mem_setOf_eq, RCLike.ofReal_zero, RCLike.ofReal_one,
      RCLike.real_smul_eq_coe_smul (K := K)] using hx
  simpa only [RCLike.ofReal_zero] using
    map_mem_closure RCLike.continuous_ofReal hc hmap

end Rigidity

theorem real_analytic_rigidity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set ℝ} (hU : IsPreconnected U) (h₀ : 0 ∈ U)
    {f : ℝ → V} (hf : AnalyticOnNhd ℝ f U)
    (h : Defect (Icc (0 : ℝ) 1) f 0) :
    EqOn f (fun t => f 0 + t • (f 1 - f 0)) U :=
  analytic_rigidity hU h₀ hf h

section Complex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- For holomorphic maps into a complex Banach space, zero real-trace
defect forces the complex affine identity on the full connected domain. -/
theorem holomorphic_rigidity [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
    {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U)
    {f : ℂ → V} (hf : DifferentiableOn ℂ f U)
    (h : Defect (Icc (0 : ℝ) 1) (fun t : ℝ => f (t : ℂ)) 0) :
    EqOn f (fun z => f 0 + z • (f 1 - f 0)) U :=
  analytic_rigidity hc h₀ (hf.analyticOnNhd ho) h

/-- A Cauchy estimate after removing an arbitrary affine trend.
The boundary bound is an extra hypothesis, not a consequence of small
real-trace defect. The endpoint trend has a = f 0 and b = f 1 - f 0. -/
theorem cauchy_affine_error {f : ℂ → V} {c : ℂ} {R M : ℝ} {a b : V}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z - (a + z • b)‖ ≤ M) :
    ‖deriv f c - b‖ ≤ M / R := by
  let l : ℂ → V := fun z => a + z • b
  have dl : Differentiable ℂ l :=
    (differentiable_const a).add (differentiable_id'.smul_const b)
  have dlc : HasDerivAt l b c := by
    simpa only [one_smul] using ((hasDerivAt_id' c).smul_const b).const_add a
  have dfc := hf.differentiableAt isOpen_ball (mem_ball_self hR)
  have he : HasDerivAt (f - l) (deriv f c - b) c := dfc.hasDerivAt.sub dlc
  rw [← he.deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hf.sub dl.diffContOnCl) hbound

end Complex

section Quadratic
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A vector-valued quadratic curve on the real line. -/
def quad (a b c : V) (t : ℝ) : V := a + t • b + t^2 • c

theorem quad_chord (a b c : V) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    ‖quad a b c y - ((1 - (y-x)/(z-x)) • quad a b c x +
      ((y-x)/(z-x)) • quad a b c z)‖ = (y-x)*(z-y)*‖c‖ := by
  let l := (y-x)/(z-x)
  have hl : x + l*(z-x) = y := by
    have e : l*(z-x) = y-x := div_mul_cancel₀ _ (sub_ne_zero.mpr (hxy.trans hyz).ne')
    linarith
  have he : quad a b c y - ((1-l) • quad a b c x + l • quad a b c z) =
      -(((y-x)*(z-y)) • c) := by
    calc
      _ = quad a b c (x+l*(z-x)) - ((1-l) • quad a b c x + l • quad a b c z) := by
        rw [hl]
      _ = -(((x+l*(z-x)-x)*(z-(x+l*(z-x)))) • c) := by unfold quad; module
      _ = _ := by rw [hl]
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hyz.le))]

/-- The maximal chord deviation occurs at the endpoints and midpoint. -/
theorem quad_defect_iff (a b c : V) {δ : ℝ} :
    Defect (Icc (0 : ℝ) 1) (quad a b c) δ ↔ ‖c‖ / 4 ≤ δ := by
  constructor
  · intro h
    have hm := h 0 (left_mem_Icc.mpr zero_le_one) (1/2) (by constructor <;> norm_num)
      1 (right_mem_Icc.mpr zero_le_one) (by norm_num) (by norm_num)
    rw [quad_chord a b c (by norm_num) (by norm_num)] at hm
    linarith
  · intro h x hx y hy z hz hxy hyz
    rw [quad_chord a b c hxy hyz]
    have h₁ : (y-x)*(z-y) ≤ y*(1-y) :=
      mul_le_mul (sub_le_self _ hx.1) (sub_le_sub_right hz.2 y)
        (sub_nonneg.mpr hyz.le) hy.1
    have h₂ : (y-x)*(z-y) ≤ 1/4 := by nlinarith [sq_nonneg (y-1/2)]
    linarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg c)]

/-- Shifting the endpoint chord by -c/8 attains the optimal uniform error.
The three equally spaced samples already force the matching lower bound. -/
theorem quad_fit_iff (a b c : V) {r : ℝ} :
    Fit (Icc (0 : ℝ) 1) (quad a b c) r ↔ ‖c‖ / 8 ≤ r := by
  constructor
  · rintro ⟨u,v,h⟩
    let p := fun t : ℝ => quad a b c t - (u + t • v)
    have h₀ : ‖p 0‖ ≤ r := h 0 (left_mem_Icc.mpr zero_le_one)
    have h₁ : ‖p 1‖ ≤ r := h 1 (right_mem_Icc.mpr zero_le_one)
    have hm : ‖p (1/2)‖ ≤ r := h (1/2) (by constructor <;> norm_num)
    have he : p 0 - p (1/2) + (p 1 - p (1/2)) = (1/2:ℝ) • c := by
      unfold p quad
      module
    have hsum := norm_add_le (p 0 - p (1/2)) (p 1 - p (1/2))
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hsum
    linarith [norm_sub_le (p 0) (p (1/2)), norm_sub_le (p 1) (p (1/2))]
  · intro h
    refine ⟨a - (1/8:ℝ) • c, b+c, ?_⟩
    intro t ht
    have he : quad a b c t - (a - (1/8:ℝ) • c + t • (b+c)) =
        (t^2-t+1/8) • c := by unfold quad; module
    rw [he, norm_smul, Real.norm_eq_abs]
    have hq : |t^2-t+1/8| ≤ 1/8 := by
      apply abs_le.mpr
      constructor
      · nlinarith [sq_nonneg (t-1/2)]
      · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg c)]

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- Every such quadratic in a complex target is a trace of an entire map. -/
theorem quad_entire (a b c : V) :
    ∃ f : ℂ → V, Differentiable ℂ f ∧ (fun t : ℝ => f (t : ℂ)) = quad a b c := by
  refine ⟨fun z : ℂ => a + z • b + z^2 • c, ?_, ?_⟩
  · exact ((differentiable_const a).add (differentiable_id'.smul_const b)).add
      ((differentiable_id'.pow 2).smul_const c)
  · funext t
    simp only [quad, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_pow]
    rfl

end Quadratic
end Sharp
