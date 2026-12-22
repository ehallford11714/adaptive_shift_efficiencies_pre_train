import SharpBasic
import Mathlib.Tactic.Module

/-!
# Linear operations on curves and the two notions of error

These lemmas use upper bounds on the errors, so they work without continuity,
existence of best approximants, or restrictions on the dimension. They also
identify the strict-triple and all-weight formulations on the closed interval.
-/
set_option autoImplicit false
namespace Sharp
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {s : Set ℝ} {f g : ℝ → V} {r q : ℝ}

theorem Defect.add (hf : Defect s f r) (hg : Defect s g q) :
    Defect s (fun t => f t + g t) (r+q) := by
  intro x hx y hy z hz hxy hyz
  let w := (y-x)/(z-x)
  change ‖f y + g y - ((1-w) • (f x + g x) + w • (f z + g z))‖ ≤ _
  rw [show f y + g y - ((1-w) • (f x + g x) + w • (f z + g z)) =
    (f y - ((1-w) • f x + w • f z)) + (g y - ((1-w) • g x + w • g z)) by module]
  exact (norm_add_le _ _).trans (add_le_add (hf x hx y hy z hz hxy hyz)
    (hg x hx y hy z hz hxy hyz))

theorem Fit.add (hf : Fit s f r) (hg : Fit s g q) :
    Fit s (fun t => f t + g t) (r+q) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a+c,b+d,?_⟩
  intro t ht
  rw [show f t + g t - (a+c+t • (b+d)) =
    (f t - (a+t • b)) + (g t - (c+t • d)) by module]
  exact (norm_add_le _ _).trans (add_le_add (ha t ht) (hc t ht))

theorem Defect.smul (hf : Defect s f r) (k : ℝ) :
    Defect s (fun t => k • f t) (|k| * r) := by
  intro x hx y hy z hz hxy hyz
  let w := (y-x)/(z-x)
  change ‖k • f y - ((1-w) • k • f x + w • k • f z)‖ ≤ _
  rw [show k • f y - ((1-w) • k • f x + w • k • f z) =
    k • (f y - ((1-w) • f x + w • f z)) by module, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf x hx y hy z hz hxy hyz) (abs_nonneg _)

theorem Fit.smul (hf : Fit s f r) (k : ℝ) :
    Fit s (fun t => k • f t) (|k| * r) := by
  obtain ⟨a,b,ha⟩ := hf
  refine ⟨k • a, k • b, ?_⟩
  intro t ht
  rw [show k • f t - (k • a + t • k • b) = k • (f t - (a+t • b)) by module,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ha t ht) (abs_nonneg _)

theorem defect_smul_iff {k : ℝ} (hk : k ≠ 0) :
    Defect s (fun t => k • f t) (|k| * r) ↔ Defect s f r := by
  refine ⟨fun h => ?_, fun h => h.smul k⟩
  have h' := h.smul k⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul, abs_inv,
    ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hk), one_mul] using h'

theorem fit_smul_iff {k : ℝ} (hk : k ≠ 0) :
    Fit s (fun t => k • f t) (|k| * r) ↔ Fit s f r := by
  refine ⟨fun h => ?_, fun h => h.smul k⟩
  have h' := h.smul k⁻¹
  simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul, abs_inv,
    ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hk), one_mul] using h'

theorem line_defect_zero (a b : V) : Defect s (fun t => a+t • b) 0 := by
  intro x _ y _ z _ hxy hyz
  let w := (y-x)/(z-x)
  have hw : (1-w)*x + w*z = y := by
    have : w * (z-x) = y-x := div_mul_cancel₀ _ (sub_pos.mpr (hxy.trans hyz)).ne'
    linarith
  change ‖a + y • b - ((1-w) • (a + x • b) + w • (a + z • b))‖ ≤ _
  rw [show (1-w) • (a+x • b) + w • (a+z • b) = a+((1-w)*x+w*z) • b by module,
    hw, sub_self, norm_zero]

theorem Defect.add_line (hf : Defect s f r) (a b : V) :
    Defect s (fun t => f t + (a+t • b)) r := by
  simpa only [add_zero] using hf.add (line_defect_zero a b)

theorem Fit.add_line (hf : Fit s f r) (a b : V) :
    Fit s (fun t => f t + (a+t • b)) r := by
  have h : Fit s (fun t => a+t • b) 0 := ⟨a,b,fun _ _ => by simp⟩
  simpa only [add_zero] using hf.add h

theorem defect_add_line_iff (a b : V) :
    Defect s (fun t => f t + (a+t • b)) r ↔ Defect s f r := by
  refine ⟨fun h => ?_, fun h => h.add_line a b⟩
  have h' := h.add_line (-a) (-b)
  rw [show (fun t => f t + (a+t • b) + (-a+t • -b)) = f by funext; module] at h'
  exact h'

theorem fit_add_line_iff (a b : V) :
    Fit s (fun t => f t + (a+t • b)) r ↔ Fit s f r := by
  refine ⟨fun h => ?_, fun h => h.add_line a b⟩
  have h' := h.add_line (-a) (-b)
  rw [show (fun t => f t + (a+t • b) + (-a+t • -b)) = f by funext; module] at h'
  exact h'

/-- Every error bound on all chords gives a bound for every interpolation weight.
    Endpoint weights and coincident points are allowed. -/
theorem defect_unit_iff_blends (hr : 0 ≤ r) :
    Defect (Icc (0:ℝ) 1) f r ↔
    ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ‖f ((1-t)*x+t*z) - ((1-t) • f x + t • f z)‖ ≤ r := by
  constructor
  · intro h
    have ord : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        x ≤ z → ‖f ((1-t)*x+t*z) - ((1-t) • f x + t • f z)‖ ≤ r := by
      intro x hx z hz t ht hle
      rcases hle.eq_or_lt with rfl | hlt
      · rw [show (1-t)*x+t*x = x by ring, show (1-t) • f x + t • f x = f x by module]
        simpa only [sub_self, norm_zero] using hr
      rcases ht.1.eq_or_lt with h0 | ht0
      · rw [← h0]; simpa using hr
      rcases ht.2.eq_or_lt with h1 | ht1
      · rw [h1]; simpa using hr
      let y := (1-t)*x+t*z
      have hxy : x < y := by
        unfold y
        nlinarith only [mul_pos ht0 (sub_pos.mpr hlt)]
      have hyz : y < z := by
        unfold y
        nlinarith only [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hlt)]
      have hj : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
      have heq : (y-x)/(z-x) = t :=
        (div_eq_iff (sub_pos.mpr hlt).ne').mpr (by unfold y; ring)
      have ha := h x hx y hj z hz hxy hyz
      rw [heq] at ha
      exact ha
    intro x hx z hz t ht
    rcases le_total x z with hxz|hzx
    · exact ord x hx z hz t ht hxz
    · have ha := ord z hz x hx (1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ hzx
      rw [sub_sub_cancel, add_comm (t*z), add_comm (t • f z)] at ha
      exact ha
  · intro h x hx y _ z hz hxy hyz
    let w := (y-x)/(z-x)
    have hd := sub_pos.mpr (hxy.trans hyz)
    have hw : w ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hxy.le) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    have heq : (1-w)*x+w*z = y := by
      have : w*(z-x) = y-x := div_mul_cancel₀ _ hd.ne'
      linarith
    have ha := h x hx z hz w hw
    rw [heq] at ha
    exact ha

/-- Zero chord error is equivalent to an exact affine fit. -/
theorem defect_zero_iff_fit :
    Defect (Icc (0:ℝ) 1) f 0 ↔ Fit (Icc (0:ℝ) 1) f 0 := by
  rw [defect_unit_iff_blends le_rfl]
  constructor
  · intro h
    refine ⟨f 0,f 1-f 0,?_⟩
    intro t ht
    have hh := h 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ t ht
    rw [mul_zero, mul_one, zero_add,
      show (1-t) • f 0 + t • f 1 = f 0 + t • (f 1-f 0) by module] at hh
    exact hh
  · rintro ⟨a,b,hab⟩ x hx z hz t ht
    have hm : (1-t)*x + t*z ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hz.1)
      · linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left hz.2 ht.1]
    have he (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : f w = a + w • b :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (hab w hw))
    rw [he _ hm, he x hx, he z hz,
      show (1-t) • (a+x • b)+t • (a+z • b) = a+((1-t)*x+t*z) • b by module,
      sub_self, norm_zero]
end Sharp
