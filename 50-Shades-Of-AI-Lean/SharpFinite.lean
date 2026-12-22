import SharpPolygon

/-!
# Transfer a continuous universal estimate to arbitrary finite samples

The original knot coordinates may be anywhere on the real line. Affine
rescaling of their span leaves every relative chord parameter unchanged.
-/
namespace Sharp
open Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Rescale a nondegenerate span to the unit interval. -/
theorem defect_rescale {m M : ℝ} (hm : m < M) (g : ℝ → V) {δ : ℝ}
    (hD : Defect (Icc m M) g δ) :
    Defect (Icc 0 1) (fun t => g (m + (M-m)*t)) δ := by
  have hp : 0 < M-m := sub_pos.mpr hm
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, m + (M-m)*t ∈ Icc m M := by
    intro t ht
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hp.le ht.1)
    · linarith [mul_le_mul_of_nonneg_left ht.2 hp.le]
  intro x hx y hy z hz hxy hyz
  have e : (m + (M-m)*y - (m + (M-m)*x)) / (m + (M-m)*z - (m + (M-m)*x)) =
      (y-x)/(z-x) := by
    rw [show m + (M-m)*y - (m + (M-m)*x) = (M-m)*(y-x) by ring,
        show m + (M-m)*z - (m + (M-m)*x) = (M-m)*(z-x) by ring]
    exact mul_div_mul_left _ _ hp.ne'
  have hh := hD _ (hs x hx) _ (hs y hy) _ (hs z hz)
    (add_lt_add_left (mul_lt_mul_of_pos_left hxy hp) m)
    (add_lt_add_left (mul_lt_mul_of_pos_left hyz hp) m)
  rw [e] at hh
  exact hh

/-- A fit in normalized coordinates supplies a fit in the original ones. -/
theorem fit_rescale {m M : ℝ} (hm : m < M) (g : ℝ → V) {r : ℝ}
    (h : Fit (Icc 0 1) (fun t => g (m + (M-m)*t)) r) :
    Fit (Icc m M) g r := by
  obtain ⟨a,b,hfit⟩ := h
  have hp : 0 < M-m := sub_pos.mpr hm
  refine ⟨a - m • ((M-m)⁻¹ • b), (M-m)⁻¹ • b, ?_⟩
  intro x hx
  have ht : (x-m)/(M-m) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right hx.2 m)⟩
  have hh := hfit _ ht
  dsimp only at hh
  rw [mul_div_cancel₀ _ hp.ne', show m + (x-m) = x by ring, div_eq_mul_inv, mul_smul] at hh
  rw [show a - m • ((M-m)⁻¹ • b) + x • ((M-m)⁻¹ • b)
      = a + (x-m) • ((M-m)⁻¹ • b) by module]
  exact hh

/-- Any estimate for continuous curves holds at every finite family of knots. -/
theorem good_fit {d : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : Good d C) (s : Finset ℝ)
    (f : ℝ → Space d) (δ : ℝ) (hδ : 0 ≤ δ) (hD : Defect (s : Set ℝ) f δ) :
    Fit (s : Set ℝ) f (C*δ) := by
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    let M := s.max' hs
    have hm : m ∈ s := s.min'_mem hs
    have hM : M ∈ s := s.max'_mem hs
    have hsub : (s : Set ℝ) ⊆ Icc m M :=
      fun x hx => ⟨s.min'_le x hx,s.le_max' x hx⟩
    rcases (show m ≤ M from s.min'_le _ hM).eq_or_lt with he|hlt
    · refine ⟨f m, 0, ?_⟩
      intro x hx
      have hxm : x = m := le_antisymm ((hsub hx).2.trans he.ge) (hsub hx).1
      simpa only [hxm, smul_zero, add_zero, sub_self, norm_zero] using mul_nonneg hc hδ
    obtain ⟨g,hg,heq,hspan⟩ := polygon s f hδ hD
    have hfit := h _ δ hδ
      (hg.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
      (defect_rescale hlt g (hspan m hm M hM))
    obtain ⟨a,b,hab⟩ := fit_rescale hlt g hfit
    exact ⟨a,b,fun x hx => by rw [← heq hx]; exact hab x (hsub hx)⟩
  · have emp := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨0,0,by simp [emp]⟩

theorem finite_of_good {d : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : Good d C) : FiniteGood d C :=
  fun s f δ hδ _ hD => good_fit hc h s f δ hδ hD
end Sharp
