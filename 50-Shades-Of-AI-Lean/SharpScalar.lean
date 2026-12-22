import SharpContact

/-!
# The scalar constant and the common half lower bound

At most three observations in any normed space are fitted to half their
chord defect by a line parallel to the endpoint chord. In one dimension,
Helly's theorem lifts this fit to an arbitrary curve. Conversely a tent
curve gives a sharp obstruction in every positive dimension.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma only_middle {s : Finset ℝ} (hc : s.card ≤ 3) {x y t z : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (ht : t ∈ s) (hz : z ∈ s)
    (hxy : x < y) (hyz : y < z) (hxt : x < t) (htz : t < z) :
    t = y := by
  by_contra hne
  have hsub : ({x,y,t,z} : Finset ℝ) ⊆ s := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have hn := (Finset.card_le_card hsub).trans hc
  simp [Finset.card_insert_of_not_mem, hxy.ne, hxt.ne, (hxy.trans hyz).ne,
    Ne.symm hne, hyz.ne, htz.ne] at hn

/-- Up to three observations have a simultaneous fit with half the defect
as uniform error, regardless of their output dimension. -/
theorem fit_three {s : Finset ℝ} {f : ℝ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : s.card ≤ 3) (hD : Defect (s : Set ℝ) f δ) :
    Fit (s : Set ℝ) f ((1/2)*δ) := by
  have hr : 0 ≤ (1/2 : ℝ)*δ := by positivity
  by_cases hs : s.Nonempty
  · let x := s.min' hs
    let z := s.max' hs
    have hx : x ∈ s := s.min'_mem hs
    have hz : z ∈ s := s.max'_mem hs
    have hl (t : ℝ) (ht : t ∈ s) : x ≤ t := s.min'_le _ ht
    have hu (t : ℝ) (ht : t ∈ s) : t ≤ z := s.le_max' _ ht
    rcases (hl z hz).eq_or_lt with he|hxz
    · refine ⟨f x, 0, fun t ht => ?_⟩
      have : t = x := le_antisymm ((hu t ht).trans he.ge) (hl t ht)
      simpa [this] using hr
    let b : E := (z-x)⁻¹ • (f z - f x)
    let a := f x - x • b
    let v (t : ℝ) := f t - (a + t • b)
    have hvx : v x = 0 := by simp [v,a]
    have hvz : v z = 0 := by
      have he : a + z • b = f x + (z-x) • b := by unfold a; module
      dsimp [v]
      rw [he]
      simp [b, smul_inv_smul₀ (sub_ne_zero.mpr hxz.ne')]
    have hv : ∃ w : E, ‖w‖ ≤ δ ∧ ∀ t ∈ s, v t = 0 ∨ v t = w := by
      by_cases hi : ∃ y ∈ s, x < y ∧ y < z
      · obtain ⟨y,hy,hxy,hyz⟩ := hi
        refine ⟨v y, ?_, ?_⟩
        · have he : a + y • b =
              (1 - (y-x)/(z-x)) • f x + ((y-x)/(z-x)) • f z := by
            unfold a b
            simp only [div_eq_mul_inv]
            module
          dsimp [v]
          rw [he]
          exact hD x hx y hy z hz hxy hyz
        · intro t ht
          rcases (hl t ht).eq_or_lt with eq|hxt
          · exact Or.inl (eq ▸ hvx)
          rcases (hu t ht).eq_or_lt with eq|htz
          · exact Or.inl (congrArg v eq |>.trans hvz)
          exact Or.inr (congrArg v (only_middle hc hx hy ht hz hxy hyz hxt htz))
      · refine ⟨0, by simpa using hδ, ?_⟩
        intro t ht
        rcases (hl t ht).eq_or_lt with eq|hxt
        · exact Or.inl (eq ▸ hvx)
        rcases (hu t ht).eq_or_lt with eq|htz
        · exact Or.inl (congrArg v eq |>.trans hvz)
        exact (hi ⟨t,ht,hxt,htz⟩).elim
    obtain ⟨w,hw,hv⟩ := hv
    have hw' : ‖(1/2 : ℝ) • w‖ ≤ (1/2)*δ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
    refine ⟨a + (1/2 : ℝ) • w, b, fun t ht => ?_⟩
    have he : f t - (a + (1/2 : ℝ) • w + t • b) = v t - (1/2 : ℝ) • w := by
      unfold v
      module
    rw [he]
    rcases hv t ht with h|h
    · rwa [h, zero_sub, norm_neg]
    · have hh : w - (1/2 : ℝ) • w = (1/2 : ℝ) • w := by module
      rwa [h, hh]
  · exact ⟨0,0, fun t ht => (hs ⟨t,ht⟩).elim⟩

/-- The interval affine stability bound in one dimension. -/
theorem good_half : Good 1 (1/2) := by
  refine good_of_finite (by norm_num) ?_
  intro s f δ hδ hc hD
  exact fit_three hδ hc hD

private lemma tent_defect {u : E} (hu : ‖u‖ = 1) :
    Defect (Icc (0 : ℝ) 1) (fun t : ℝ => |2*t-1| • u) 1 := by
  intro x hx y hy z hz hxy hyz
  have ht : 0 ≤ (y-x)/(z-x) := div_nonneg (sub_nonneg.mpr hxy.le)
    (sub_nonneg.mpr (hxy.trans hyz).le)
  have ht' : (y-x)/(z-x) ≤ 1 := (div_le_one (sub_pos.mpr (hxy.trans hyz))).mpr
    (sub_le_sub_right hyz.le x)
  have hu' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |2*t-1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [smul_smul, smul_smul, ← add_smul, ← sub_smul, norm_smul, hu, mul_one,
    Real.norm_eq_abs]
  apply abs_le.mpr
  have htx := mul_le_mul_of_nonneg_left (hu' x hx) (sub_nonneg.mpr ht')
  have htz := mul_le_mul_of_nonneg_left (hu' z hz) ht
  exact ⟨by linarith [abs_nonneg (2*y-1)],
    by linarith [hu' y hy, mul_nonneg (sub_nonneg.mpr ht') (abs_nonneg (2*x-1)),
      mul_nonneg ht (abs_nonneg (2*z-1))]⟩

/-- One coordinate is enough to obstruct a better universal constant. -/
theorem half_le_good {d : ℕ} (hd : 0 < d) {C : ℝ} (_hc : 0 ≤ C) (h : Good d C) :
    1 / 2 ≤ C := by
  let u : Space d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hcont : Continuous (fun t : ℝ => |2*t-1| • u) :=
    ((continuous_const.mul continuous_id).sub continuous_const).abs.smul continuous_const
  obtain ⟨a,b,hab⟩ := h _ 1 zero_le_one hcont.continuousOn (tent_defect hu)
  have h₀ := hab 0 (by simp)
  have h₁ := hab 1 (by simp)
  have hm := hab (1/2) (by norm_num)
  norm_num at h₀ h₁ hm
  rw [← neg_add_rev, norm_neg] at hm
  have he : u = (1/2 : ℝ) • (u-a) + (1/2 : ℝ) • (u-(a+b)) + (a+(1/2 : ℝ) • b) := by
    module
  have hn : ‖u‖ ≤ (1/2)*‖u-a‖ + (1/2)*‖u-(a+b)‖ + ‖a+(1/2 : ℝ) • b‖ := by
    conv_lhs => rw [he]
    apply le_trans (norm_add_le _ _)
    apply add_le_add_right
    apply le_trans (norm_add_le _ _)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

end Sharp
