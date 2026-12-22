import SharpBasic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Module

/-!
# Real-variable bounds for chord errors

A Lipschitz first derivative gives a quadratic estimate for each tangent remainder,
including at endpoints where only derivatives within the interval are required.
Barycentric averaging cancels the tangent terms. The quadratic example gives
equality in the resulting bound for the defect on the unit interval.
-/

set_option autoImplicit false

namespace Sharp
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' f'' : ℝ → V} {M : ℝ} {s : Set ℝ}

/-- The first-order Taylor error on a segment. No completeness assumption is needed. -/
theorem tangent_error (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ M * ‖x-y‖)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y - (x-y) • f' y‖ ≤ M / 2 * (x-y)^2 := by
  let l := fun t : ℝ => y + t*(x-y)
  have hin : MapsTo l (Icc 0 1) s := fun _ ht => hs.add_smul_sub_mem hy hx ht
  let g := fun t : ℝ => f (l t) - f y - (t*(x-y)) • f' y
  let dg := fun t : ℝ => (x-y) • (f' (l t) - f' y)
  let B := fun t : ℝ => M / 2 * (x-y)^2 * t^2
  let dB := fun t : ℝ => M * (x-y)^2 * t
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivWithinAt g (dg t) (Icc 0 1) t := by
    have dt : HasDerivAt (fun r : ℝ => r*(x-y)) (x-y) t := by
      simpa using (hasDerivAt_id' t).mul_const (x-y)
    have hd₁ : HasDerivAt l (x-y) t := dt.const_add y
    unfold dg
    rw [smul_sub]
    exact (((hf (l t) (hin ht)).scomp t hd₁.hasDerivWithinAt hin).sub_const (f y)).sub
      (dt.smul_const (f' y)).hasDerivWithinAt
  have hB (t : ℝ) : HasDerivAt B (dB t) t := by
    unfold dB
    convert ((hasDerivAt_id' t).pow 2).const_mul (M / 2 * (x-y)^2) using 1
    norm_num
    ring
  have hbound (t : ℝ) (ht : t ∈ Ico 0 1) : ‖dg t‖ ≤ dB t := by
    have he : l t - y = t * (x-y) := by unfold l; ring
    calc
      ‖dg t‖ = ‖x-y‖ * ‖f' (l t) - f' y‖ := norm_smul _ _
      _ ≤ ‖x-y‖ * (M * ‖l t - y‖) := mul_le_mul_of_nonneg_left
        (hl _ (hin (Ico_subset_Icc_self ht)) _ hy) (norm_nonneg _)
      _ = dB t := by
        rw [he, norm_mul, Real.norm_of_nonneg ht.1, Real.norm_eq_abs]
        unfold dB
        calc
          _ = M * |x-y|^2 * t := by ring
          _ = _ := by rw [sq_abs]
  have hstart : ‖g 0‖ ≤ B 0 := by simp [g, l, B]
  have hr := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)) hstart hB hbound (right_mem_Icc.mpr zero_le_one)
  have hend : l 1 = x := by unfold l; ring
  simpa [g, hend, B] using hr

/-- Pointwise chord error bound before maximizing over the knot locations. -/
theorem chord_error_of_deriv_lipschitz (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (f' t) s t)
    (hl : ∀ x ∈ s, ∀ y ∈ s, ‖f' x - f' y‖ ≤ M * ‖x-y‖)
    {x y z : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    ‖f y - ((1 - (y-x)/(z-x)) • f x + ((y-x)/(z-x)) • f z)‖ ≤
      M / 2 * ((y-x)*(z-y)) := by
  let w := (y-x)/(z-x)
  have hpos : 0 < z-x := by linarith
  have hw : 0 ≤ w := div_nonneg (by linarith) hpos.le
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
  have hzero : (1-w)*(x-y)+w*(z-y) = 0 := by
    unfold w
    field_simp
    ring
  let R := fun t => f t - f y - (t-y) • f' y
  have hid : f y - ((1-w) • f x + w • f z) = -((1-w) • R x + w • R z) := by
    calc
      _ = -((1-w) • R x + w • R z) - ((1-w)*(x-y)+w*(z-y)) • f' y := by
        unfold R
        module
      _ = _ := by rw [hzero, zero_smul, sub_zero]
  rw [hid, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg hw', norm_smul_of_nonneg hw]
  refine (add_le_add (mul_le_mul_of_nonneg_left (tangent_error hs hf hl hx hy) hw')
    (mul_le_mul_of_nonneg_left (tangent_error hs hf hl hz hy) hw)).trans_eq ?_
  unfold w
  field_simp
  ring

/-- A first derivative with Lipschitz constant `M` bounds the unit-interval defect. -/
theorem defect_of_deriv_lipschitz (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ‖f' x - f' y‖ ≤ M * ‖x-y‖) :
    Defect (Icc 0 1) f (M/8) := by
  intro x hx y hy z hz hxy hyz
  refine (chord_error_of_deriv_lipschitz (convex_Icc _ _) hf hl hx hy hz hxy hyz).trans ?_
  have hleng : z-x ≤ 1 := by linarith [hx.1, hz.2]
  have hp : (y-x)*(z-y) ≤ 1/4 := by
    nlinarith [sq_nonneg (y-x-(z-y)), mul_self_le_mul_self (by linarith) hleng]
  exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ M/2 by positivity)).trans_eq (by ring)

/-- A bound on the second derivative suffices, including one-sided endpoint derivatives. -/
theorem defect_of_second_deriv (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖f'' t‖ ≤ M) :
    Defect (Icc 0 1) f (M/8) := by
  refine defect_of_deriv_lipschitz hM hf ?_
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hb (convex_Icc _ _) hy hx


/-- The factor `1/8` is sharp. For `f(t) = t² v`, the second derivative is `2v` and
the chord through the endpoints gives equality at the midpoint. -/
theorem quadratic_defect_iff (v : V) (r : ℝ) :
    Defect (Icc 0 1) (fun t => t^2 • v) r ↔ ‖(2:ℝ) • v‖ / 8 ≤ r := by
  constructor
  · intro h
    have hm := h 0 (by norm_num) (1/2) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
    have he : ((1:ℝ) / 2)^2 • v -
        ((1 - ((1:ℝ)/2-0)/(1-0)) • ((0:ℝ)^2 • v) + (((1:ℝ)/2-0)/(1-0)) • ((1:ℝ)^2 • v)) =
        (-1/4:ℝ) • v := by module
    change ‖((1:ℝ) / 2)^2 • v -
        ((1 - ((1:ℝ)/2-0)/(1-0)) • ((0:ℝ)^2 • v) + (((1:ℝ)/2-0)/(1-0)) • ((1:ℝ)^2 • v))‖ ≤ r at hm
    rw [he, norm_smul] at hm
    rw [norm_smul]
    norm_num at hm ⊢
    linarith
  · intro hr
    have h : Defect (Icc 0 1) (fun t => t^2 • v) (‖(2:ℝ) • v‖ / 8) := by
      refine defect_of_second_deriv (f' := fun t => (2*t) • v) (f'' := fun _ => (2:ℝ) • v)
        (norm_nonneg _) ?_ ?_ (fun _ _ => le_rfl)
      · intro t _
        refine HasDerivAt.hasDerivWithinAt ?_
        simpa using ((hasDerivAt_id' t).pow 2).smul_const v
      · intro t _
        refine HasDerivAt.hasDerivWithinAt ?_
        simpa using ((hasDerivAt_id' t).const_mul 2).smul_const v
    exact fun x hx y hy z hz hxy hyz => (h x hx y hy z hz hxy hyz).trans hr

end Sharp
