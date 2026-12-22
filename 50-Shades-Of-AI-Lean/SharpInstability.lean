import SharpTopology
import SharpHolomorphic

/-!
# Failure of uniform quantitative continuation

A sequence of explicit polynomials can have trace converging uniformly to
zero on [0,1] and any prescribed values at one exterior point. This explains
why a zero-defect identity theorem can coexist with arbitrarily large
errors of extrapolation at every fixed positive defect tolerance.
-/
set_option autoImplicit false
namespace Sharp
open Set

/-- A linear or quadratic polynomial separates every point outside the
real segment from that segment. Over the strip 0 ≤ Re(p) ≤ 1 the
quadratic 1 - (z-Re(p))² works because (p-Re(p))² = -Im(p)². -/
theorem exists_separator {p : ℂ} (hp : p ∉ Complex.ofReal '' Icc (0 : ℝ) 1) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖q (t : ℂ)‖ ≤ 1) ∧
      1 < ‖q p‖ := by
  rcases lt_or_ge p.re 0 with hneg | h₀
  · refine ⟨fun z => 1-z, differentiable_id'.const_sub 1, ?_, ?_⟩
    · intro t ht
      change ‖1 - (t : ℂ)‖ ≤ 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact sub_le_self _ ht.1
    · apply lt_of_lt_of_le _ (Complex.re_le_norm (1-p))
      rw [Complex.sub_re, Complex.one_re]
      linarith
  rcases lt_or_ge 1 p.re with hpos | h₁
  · refine ⟨fun z => z, differentiable_id', ?_, hpos.trans_le (Complex.re_le_norm p)⟩
    intro t ht
    rw [Complex.norm_of_nonneg ht.1]
    exact ht.2
  have hIm : p.im ≠ 0 := by
    intro h
    apply hp
    exact ⟨p.re, ⟨h₀,h₁⟩, Complex.ext (by simp) (by simp [h])⟩
  refine ⟨fun z => 1-(z-p.re)^2,
    ((differentiable_id'.sub_const (p.re : ℂ)).pow 2).const_sub 1, ?_, ?_⟩
  · intro t ht
    have hu : (t-p.re)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-(t-p.re) by linarith [ht.2])
        (show 0 ≤ 1+(t-p.re) by linarith [ht.1])]
    change ‖1 - ((t : ℂ) - p.re)^2‖ ≤ 1
    rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ (sq_nonneg _)
  · have he : p - (p.re : ℂ) = (p.im : ℂ) * Complex.I :=
      sub_eq_iff_eq_add'.mpr (Complex.re_add_im p).symm
    change 1 < ‖1 - (p - p.re)^2‖
    rw [he, mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hIm)

/-- For every point outside the real unit segment and every prescribed output,
one can realize that output by an entire map with vanishing endpoints and
arbitrarily small real-interval trace and defect. -/
theorem continuation_unbounded {p : ℂ} (hp : p ∉ Complex.ofReal '' Icc (0 : ℝ) 1) (w : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 = 0 ∧ f 1 = 0 ∧ f p = w ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖f (t : ℂ)‖ ≤ ε/2) ∧
      Defect (Icc (0 : ℝ) 1) (fun t : ℝ => f (t : ℂ)) ε := by
  obtain ⟨q,hq,htraceq,hpbound⟩ := exists_separator hp
  have hp' : 0 < ‖q p‖ := zero_lt_one.trans hpbound
  have hq₀ := norm_pos_iff.mp hp'
  have hp₀ : p ≠ 0 := by
    intro h
    exact hp ⟨0, left_mem_Icc.mpr zero_le_one, by simp [h]⟩
  have hp₁ : p ≠ 1 := by
    intro h
    exact hp ⟨1, right_mem_Icc.mpr zero_le_one, by simp [h]⟩
  let a := w / (p * (p-1))
  have ha : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) ha)
    ((div_lt_one hp').mpr hpbound)
  let f : ℂ → ℂ := fun z => ((q z/q p)^n * (z * (z-1))) * a
  have htrace : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t : ℂ)‖ ≤ ε/2 := by
    intro t ht
    have h₁ : ‖(t : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]
    have h₂ : ‖(t : ℂ) * ((t : ℂ)-1)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg _) h₁
    have h₃ : ‖q (t : ℂ)/q p‖ ≤ 1/‖q p‖ := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right (htraceq _ ht) hp'.le
    unfold f
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ ((1/‖q p‖)^n * 1) * (‖a‖+1) := by
        apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) (norm_nonneg a) (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₃ n) h₂ (norm_nonneg _)
          (by positivity)
      _ ≤ ε/2 := by rw [mul_one]; exact ((lt_div_iff₀ ha).mp hn).le
  refine ⟨f, ?_, by simp [f], by simp [f], ?_, htrace, ?_⟩
  · exact (((hq.div_const (q p)).pow n).mul
      (differentiable_id'.mul (differentiable_id'.sub_const 1))).mul_const a
  · unfold f a
    rw [div_self hq₀, one_pow, one_mul, mul_div_cancel₀ _ (mul_ne_zero hp₀ (sub_ne_zero.mpr hp₁))]
  · have hzero : Defect (Icc (0 : ℝ) 1) (fun _ => (0:ℂ)) 0 := by
      intro x _ y _ z _ _ _
      simp
    have h := hzero.perturb (g := fun t : ℝ => f (t : ℂ)) (ε := ε/2)
      (by simpa using htrace)
    rwa [zero_add, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

end Sharp
