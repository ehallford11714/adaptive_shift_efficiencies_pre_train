import SharpBasic
import Mathlib.Tactic.Module

/-!
# Perturbing affine interpolation data

Rounding the parameter values and the readings need not preserve a small
chord's relative weights. For these short chords we first compare each
pair of readings by extending the interval to a far endpoint.
-/

set_option autoImplicit false
namespace Sharp
namespace Round
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A convex combination of vectors of norm at most R has norm at most R. -/
theorem blend_bound {r w : ℝ} {x y : V} (hw : w ∈ Set.Icc (0:ℝ) 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(1-w) • x + w • y‖ ≤ r := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hw.2), abs_of_nonneg hw.1]
  calc
    _ ≤ (1-w)*r + w*r := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw.2))
      (mul_le_mul_of_nonneg_left hy hw.1)
    _ = r := by ring

omit [NormedSpace ℝ V] in
theorem diff_bound {x y : V} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x-y‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans (by norm_num))

theorem shift_bound {x y : V} {h w : ℝ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hw : |w| ≤ 2*h) :
    ‖w • (x-y)‖ ≤ 4*h := by
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |w| * 2 := mul_le_mul_of_nonneg_left (diff_bound hx hy) (abs_nonneg _)
    _ ≤ 4*h := by linarith

/-- A pair at distance at most h has output separation at most 1 + 4h. -/
theorem short_pair {f : ℝ → V} {h x y : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/16)
    (hf : Defect (Set.Icc (0 : ℝ) 1) f 1)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x < y) (hs : y-x ≤ h) :
    ‖f y - f x‖ ≤ 1+4*h := by
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hmid : x ≤ 1/2
  · have hden : 0 < 1-x := by linarith
    have hw : |(y-x)/(1-x)| ≤ 2*h := by
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy.le) hden.le)]
      exact (div_le_iff₀ hden).mpr (by nlinarith)
    let w := (y-x)/(1-x)
    have hc := hf x hx y hy 1 h1 hxy (by linarith)
    have ha := shift_bound (hb 1 h1) (hb x hx) hw
    rw [show f y - f x = (f y - ((1-w) • f x + w • f 1)) + w • (f 1-f x) by module]
    exact (norm_add_le _ _).trans (add_le_add hc ha)
  · have hy0 : 0 < y := by linarith
    have hw : |1-x/y| ≤ 2*h := by
      rw [one_sub_div hy0.ne', abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy.le) hy0.le)]
      exact (div_le_iff₀ hy0).mpr (by nlinarith)
    have hc := hf 0 h0 x hx y hy (by linarith) hxy
    simp only [sub_zero] at hc
    have ha := shift_bound (hb 0 h0) (hb y hy) hw
    rw [norm_sub_rev,
      show f x - f y = (f x - ((1-x/y) • f 0 + (x/y) • f y)) +
        (1-x/y) • (f 0-f y) by module]
    exact (norm_add_le _ _).trans (add_le_add hc ha)

/-- For a long chord, perturbing all three inputs by at most h²
    changes the interpolation weight by at most 2h. -/
theorem weight_bound {x y z x' y' z' h : ℝ} (hh : 0 < h)
    (hspan : h ≤ z-x) (h₁ : x' < y') (h₂ : y' < z')
    (hx : |x'-x| ≤ h^2) (hy : |y'-y| ≤ h^2) (hz : |z'-z| ≤ h^2) :
    |(y'-x')/(z'-x') - (y-x)/(z-x)| ≤ 2*h := by
  have hden := lt_of_lt_of_le hh hspan
  have hd := sub_pos.mpr (h₁.trans h₂)
  let w := (y'-x')/(z'-x')
  have hw : w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₁.le) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
  have eq : w*(z'-x') = y'-x' := div_mul_cancel₀ _ hd.ne'
  have blend : ‖(1-w) • (x'-x) + w • (z'-z)‖ ≤ h^2 :=
    blend_bound hw (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])
  rw [smul_eq_mul, smul_eq_mul] at blend
  have he : (w - (y-x)/(z-x))*(z-x) = (y'-y) - ((1-w)*(x'-x)+w*(z'-z)) := by
    rw [sub_mul, div_mul_cancel₀ _ hden.ne']
    linarith only [eq]
  apply le_of_not_gt
  intro bad
  have low := mul_lt_mul_of_pos_right bad hden
  rw [← abs_of_pos hden, ← abs_mul, abs_of_pos hden] at low
  have hi : |(w - (y-x)/(z-x))*(z-x)| ≤ h^2 + h^2 := by
    rw [he, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (by rwa [Real.norm_eq_abs]) blend)
  change 2*h*(z-x) < |(w - (y-x)/(z-x))*(z-x)| at low
  nlinarith only [low, hi, mul_le_mul_of_nonneg_left hspan hh.le]

end Round

open Round in
theorem defect_round {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {s : Set ℝ} {φ : ℝ → ℝ} {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/16) (hs : s ⊆ Set.Icc (0 : ℝ) 1)
    (hf : Defect (Set.Icc (0 : ℝ) 1) f 1)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ 1)
    (hφ : StrictMonoOn φ s) (hp : ∀ t ∈ s, |φ t - t| ≤ h^2)
    (hg : ∀ t ∈ s, ‖f t - g (φ t)‖ ≤ h) : Defect (φ '' s) g (1+10*h) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ h₁ h₂
  have hxy := (hφ.lt_iff_lt hx hy).mp h₁
  have hyz := (hφ.lt_iff_lt hy hz).mp h₂
  let w := (φ y-φ x)/(φ z-φ x)
  let u := (y-x)/(z-x)
  have hd := sub_pos.mpr (h₁.trans h₂)
  have hw : w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h₁.le) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
  have main : ‖f y - ((1-w) • f x + w • f z)‖ ≤ 1+4*h := by
    rcases le_or_gt h (z-x) with hspan | hspan
    · have ha := weight_bound hh hspan h₁ h₂ (hp x hx) (hp y hy) (hp z hz)
      have he := shift_bound (hb x (hs hx)) (hb z (hs hz)) ha
      have hc := hf x (hs hx) y (hs hy) z (hs hz) hxy hyz
      rw [show f y - ((1-w) • f x + w • f z) =
        (f y - ((1-u) • f x + u • f z)) + (w-u) • (f x-f z) by module]
      exact (norm_add_le _ _).trans (add_le_add hc he)
    · have ha := short_pair hh hh' hf hb (hs hx) (hs hy) hxy (by linarith)
      have hb' := short_pair hh hh' hf hb (hs hy) (hs hz) hyz (by linarith)
      rw [norm_sub_rev] at hb'
      rw [show f y - ((1-w) • f x + w • f z) =
        (1-w) • (f y-f x) + w • (f y-f z) by module]
      exact blend_bound hw ha hb'
  have ha := blend_bound hw (hg x hx) (hg z hz)
  have hm := hg y hy
  rw [norm_sub_rev] at hm
  change ‖g (φ y) - ((1-w) • g (φ x) + w • g (φ z))‖ ≤ _
  rw [show g (φ y) - ((1-w) • g (φ x) + w • g (φ z)) =
    ((g (φ y) - f y) + (f y - ((1-w) • f x + w • f z))) +
      ((1-w) • (f x - g (φ x)) + w • (f z - g (φ z))) by module]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hm main)) ha).trans (by linarith)

end Sharp
