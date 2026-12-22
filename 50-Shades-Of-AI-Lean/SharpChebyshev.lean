import SharpReal
import SharpAlgebra
import SharpTopology

/-!
# An optimal affine approximation bound for a smoothness class

For a real normed target, interpolation at the two shifted Chebyshev nodes
certifies a uniform error at most `M/16` when the derivative is `M`-Lipschitz.
The result concerns a derivative constraint, distinct from the chord-defect
constraint defining `Sharp.const`.
-/

set_option autoImplicit false
namespace Sharp
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' f'' : ℝ → V} {M : ℝ} {s : Set ℝ}

private theorem three_point_ordered (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ M * ‖x-y‖)
    {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    ‖(z-x) • (f y - f x) - (y-x) • (f z - f x)‖ ≤ (z-x) * (M / 2 * ((y-x)*(z-y))) := by
  have hp : 0 < z-x := sub_pos.mpr (hxy.trans hyz)
  let w := (y-x)/(z-x)
  have hid : (z-x) • (f y - f x) - (y-x) • (f z - f x) =
      (z-x) • (f y - ((1-w) • f x + w • f z)) := by
    calc
      _ = (z-x) • (f y - f x) - ((z-x)*w) • (f z - f x) := by
        rw [show (z-x)*w = y-x from mul_div_cancel₀ _ hp.ne']
      _ = _ := by module
  rw [hid, norm_smul_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left (chord_error_of_deriv_lipschitz hs hf hl hx hy hz hxy hyz)
    hp.le

/-- Error of the secant through `x,z` at any point `y` of the domain,
including the two extrapolation regions. -/
theorem secant_error_of_deriv_lipschitz (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ M * ‖x-y‖)
    {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxz : x < z)
    {b : V} (hb : (z-x) • b = f z - f x) :
    ‖f y - ((f x - x • b) + y • b)‖ ≤ M / 2 * |(y-x)*(z-y)| := by
  have hp : 0 < z-x := sub_pos.mpr hxz
  have hid : (z-x) • (f y - ((f x - x • b) + y • b)) =
      (z-x) • (f y - f x) - (y-x) • (f z - f x) := by
    rw [← hb]
    module
  apply le_of_mul_le_mul_left _ hp
  rw [← norm_smul_of_nonneg hp.le, hid]
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyx.le)
      (sub_nonneg.mpr (hyx.trans hxz).le))]
    rw [show (z-x) • (f y - f x) - (y-x) • (f z - f x) =
      -((z-y) • (f x - f y) - (x-y) • (f z - f y)) by module, norm_neg]
    exact (three_point_ordered hs hf hl hy hx hz hyx hxz).trans_eq (by ring)
  · simp
  rcases lt_trichotomy y z with hyz | rfl | hzy
  · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr hyz.le))]
    exact three_point_ordered hs hf hl hx hy hz hxy hyz
  · simp
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy.le)
      (sub_nonpos.mpr hzy.le))]
    rw [← neg_sub ((y-x) • (f z - f x)), norm_neg]
    exact (three_point_ordered hs hf hl hx hz hy hxz hzy).trans_eq (by ring)

/-- The two interpolation points are `1/2 ± √2/4`. -/
theorem fit_of_deriv_lipschitz (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖f' x - f' y‖ ≤ M * ‖x-y‖) :
    Fit (Icc 0 1) f (M/16) := by
  let x := 1/2 - Real.sqrt 2/4
  let z := 1/2 + Real.sqrt 2/4
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr' : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hx : x ∈ Icc (0:ℝ) 1 := by unfold x; constructor <;> linarith
  have hz : z ∈ Icc (0:ℝ) 1 := by unfold z; constructor <;> linarith
  have hxz : x < z := by unfold x z; linarith
  let b := (z-x)⁻¹ • (f z - f x)
  have hb : (z-x) • b = f z - f x := smul_inv_smul₀ (sub_pos.mpr hxz).ne' _
  refine ⟨f x - x • b, b, fun y hy => ?_⟩
  refine (secant_error_of_deriv_lipschitz (convex_Icc _ _) hf hl hx hy hz hxz hb).trans ?_
  have hp : |(y-x)*(z-y)| ≤ 1/8 := by
    have he : (y-x)*(z-y) = y*(1-y) - 1/8 := by
      unfold x z
      nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [he]
    exact abs_le.mpr ⟨by linarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)],
      by nlinarith [sq_nonneg (y-1/2)]⟩
  exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ M/2 by positivity)).trans_eq (by ring)

/-- The curvature bound for optimal affine approximation. -/
theorem fit_of_second_deriv (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ M) :
    Fit (Icc 0 1) f (M/16) := by
  refine fit_of_deriv_lipschitz hM hf ?_
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hb (convex_Icc _ _) hy hx

/-- Quadratics attain the factor `1/16` on the unit interval. -/
theorem quadratic_fit_iff (v : V) (r : ℝ) :
    Fit (Icc 0 1) (fun t => t^2 • v) r ↔ ‖(2:ℝ) • v‖ / 16 ≤ r := by
  constructor
  · rintro ⟨a,b,h⟩
    have hd := (line_defect_zero a b).perturb h
    have hi := (quadratic_defect_iff v _).mp hd
    linarith
  · intro hr
    have h : Fit (Icc 0 1) (fun t => t^2 • v) (‖(2:ℝ) • v‖ / 16) := by
      refine fit_of_second_deriv (f' := fun t => (2*t) • v) (f'' := fun _ => (2:ℝ) • v)
        (norm_nonneg _) ?_ ?_ (fun _ _ => le_rfl)
      · intro t _
        refine HasDerivAt.hasDerivWithinAt ?_
        simpa using ((hasDerivAt_id' t).pow 2).smul_const v
      · intro t _
        refine HasDerivAt.hasDerivWithinAt ?_
        simpa using ((hasDerivAt_id' t).const_mul 2).smul_const v
    obtain ⟨a,b,ha⟩ := h
    exact ⟨a,b,fun t ht => (ha t ht).trans hr⟩

end Sharp
