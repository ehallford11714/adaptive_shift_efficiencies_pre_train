import FlowFrontier

/-!
# Robust aperture control under bounded displacement error

The controller first chooses a signed translation s. An unknown additive
perturbation δ may then take any value in [-r,r], including zero. The
perturbation is not charged to the controller. M and h stay fixed. This is
an interval uncertainty model for total displacement, and does not assume a
probability distribution, pointwise-in-time force bound or feedback law.

The loss from uncertainty is exact. In the half-period centered on the
origin, the worst phase retreats by r toward the nearest trough, stopping
at that trough. Periodicity handles arbitrarily large translations. The
same proof therefore gives the unconstrained and action-limited optima.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowGust
open Real FlowFrontier

variable {M h r s δ B T : ℝ}

/-- Values the adversary can realize once s is fixed. -/
def outcomes (M h s r : ℝ) : Set ℝ :=
  {z | ∃ δ : ℝ, |δ| ≤ r ∧ z = score M h (s+δ)}

/-- Distance from the trough that survives an adverse gust on a central phase. -/
def retreat (s r : ℝ) : ℝ := max 0 (|s| - r)

/-- Exact maximin value without a translation budget. -/
def robust (M h r : ℝ) : ℝ :=
  M * (1 + h * Real.cos (4 * π * min r (1/4)))

theorem half_period (M h s : ℝ) (n : ℤ) :
    score M h (s - n/2) = score M h s := by
  unfold score
  rw [show 4 * π * (s - n/2) = 4 * π * s - n * (2*π) by ring,
      Real.cos_sub_int_mul_two_pi]

theorem reflection (M h x : ℝ) : score M h (1/2 - x) = score M h x := by
  rw [show (1:ℝ)/2 - x = -(x-1/2) by ring]
  have he : score M h (-(x-1/2)) = score M h (x-1/2) := by
    rw [← score_abs M h (-(x-1/2)), abs_neg, score_abs]
  rw [he]
  simpa using half_period M h x 1

/-- A central representative that preserves every perturbed score for the
same gust and never increases the absolute displacement. -/
theorem fold_center (M h s : ℝ) :
    ∃ t : ℝ, |t| ≤ 1/4 ∧ |t| ≤ |s| ∧
       ∀ δ, score M h (s+δ) = score M h (t+δ) := by
  by_cases hs : |s| ≤ 1/4
  · exact ⟨s,hs,le_rfl,fun _ => rfl⟩
  let n : ℤ := ⌊2*s+1/2⌋
  have ha : (n:ℝ) ≤ 2*s+1/2 := Int.floor_le _
  have hb : 2*s+1/2 < (n:ℝ)+1 := Int.lt_floor_add_one _
  have ht : |s - n/2| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨s - n/2,ht,ht.trans (le_of_not_ge hs),?_⟩
  intro δ
  rw [show s - n/2 + δ = s + δ - n/2 by ring, half_period]

theorem retreat_bounds (hr : 0 ≤ r) (hs : |s| ≤ 1/4) :
    0 ≤ retreat s r ∧ retreat s r ≤ 1/4 :=
  ⟨le_max_left _ _,max_le (by norm_num) ((sub_le_self _ hr).trans hs)⟩

/-- The adverse displacement may fall strictly inside the error interval. -/
theorem adverse (M h s : ℝ) (hr : 0 ≤ r) :
    score M h (retreat s r) ∈ outcomes M h s r := by
  unfold retreat
  rcases le_total |s| r with hs | hs
  · refine ⟨-s,by simpa using hs,?_⟩
    rw [max_eq_left (sub_nonpos.mpr hs), add_neg_cancel]
  · rw [max_eq_right (sub_nonneg.mpr hs)]
    rcases le_total 0 s with hs0 | hs0
    · exact ⟨-r,by rw [abs_neg, abs_of_nonneg hr],by rw [abs_of_nonneg hs0,sub_eq_add_neg]⟩
    · refine ⟨r,by rw [abs_of_nonneg hr],?_⟩
      rw [abs_of_nonpos hs0, show -s - r = -(s+r) by ring,
        ← score_abs M h (-(s+r)),abs_neg,score_abs]

/-- The reflected distance from the other trough is at least |s|-r as well.
This is the step needed for gusts whose radius exceeds an eighth of a unit. -/
theorem central_bound (hm : 0 ≤ M) (hh : 0 ≤ h) (hs : |s| ≤ 1/4)
    (hd : |δ| ≤ r) : score M h (retreat s r) ≤ score M h (s+δ) := by
  rcases le_total |s| r with ht | ht
  · unfold retreat
    rw [max_eq_left (sub_nonpos.mpr ht)]
    simpa [score] using (score_bounds hm hh (s+δ)).1
  have ha : |s| ≤ |s+δ| + |δ| := by
    simpa using abs_sub (s+δ) δ
  have hb := abs_add_le s δ
  unfold retreat
  rw [max_eq_right (sub_nonneg.mpr ht), ← score_abs M h (s+δ)]
  rcases le_total |s+δ| (1/4) with hx | hx
  · exact score_mono hm hh (sub_nonneg.mpr ht) hx (by linarith only [ha,hd])
  · rw [← reflection M h |s+δ|]
    exact score_mono hm hh (sub_nonneg.mpr ht) (by linarith only [hx])
      (by linarith only [hb,hs,hd])

theorem central_worst (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r) (hs : |s| ≤ 1/4) :
    IsLeast (outcomes M h s r) (score M h (retreat s r)) := by
  refine ⟨adverse M h s hr, ?_⟩
  rintro _ ⟨_,hd,rfl⟩
  exact central_bound hm hh hs hd

theorem worst_exists (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r) (s : ℝ) :
    ∃ z, IsLeast (outcomes M h s r) z := by
  obtain ⟨u,hu,_,he⟩ := fold_center M h s
  have hhset : outcomes M h s r = outcomes M h u r := by
    unfold outcomes
    simp_rw [he]
  rw [hhset]
  exact ⟨_,central_worst hm hh hr hu⟩

theorem quarter_value (M h r : ℝ) : score M h (retreat (1/4) r) = robust M h r := by
  have he : retreat (1/4) r = 1/4 - min r (1/4) := by
    unfold retreat
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    rcases le_total r (1/4) with hr | hr
    · rw [min_eq_left hr, max_eq_right (sub_nonneg.mpr hr)]
    · rw [min_eq_right hr, max_eq_left (sub_nonpos.mpr hr), sub_self]
  unfold score robust
  rw [he, show 4 * π * (1/4 - min r (1/4)) = π - 4 * π * min r (1/4) by ring,
      Real.cos_pi_sub]
  ring

theorem quarter_worst (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    IsLeast (outcomes M h (1/4) r) (robust M h r) := by
  rw [← quarter_value]
  exact central_worst hm hh hr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)])

theorem worst_upper (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r)
    {z t : ℝ} (hz : IsLeast (outcomes M h s r) z)
    (ht : |t| ≤ 1/4) (hs : |s| ≤ |t| ∨ 1/4 ≤ |t|) :
    z ≤ score M h (retreat t r) := by
  obtain ⟨u,hu,hus,he⟩ := fold_center M h s
  have hut : |u| ≤ |t| := hs.elim hus.trans hu.trans
  obtain ⟨δ,hd,hv⟩ := adverse M h u hr
  have hl : z ≤ score M h (retreat u r) := hz.2 ⟨δ,hd,by rw [he,hv]⟩
  exact hl.trans (score_mono hm hh (retreat_bounds hr hu).1 (retreat_bounds hr ht).2
    (max_le_max le_rfl (sub_le_sub_right hut r)))

/-- The value is achieved by the quarter shift and no center can guarantee
more. The inner and outer optima are attained. -/
theorem maximin (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    IsGreatest {z : ℝ | ∃ s, IsLeast (outcomes M h s r) z} (robust M h r) := by
  refine ⟨⟨1/4,quarter_worst hm hh hr⟩, ?_⟩
  rintro z ⟨s,hz⟩
  rw [← quarter_value]
  exact worst_upper hm hh hr hz (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)])
    (Or.inr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]))

theorem bestShift_central (B T : ℝ) :
    0 ≤ bestShift B T ∧ |bestShift B T| ≤ 1/4 := by
  have hn : 0 ≤ bestShift B T := le_min (Real.sqrt_nonneg _) (by norm_num)
  exact ⟨hn, by rw [abs_of_nonneg hn]; exact min_le_right _ _⟩

theorem budget_maximin (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hb : 0 ≤ B) (ht : 0 < T) :
    IsGreatest {z : ℝ | ∃ s : ℝ, s^2 ≤ B*T ∧ IsLeast (outcomes M h s r) z}
      (score M h (retreat (bestShift B T) r)) := by
  obtain ⟨hn,hc⟩ := bestShift_central B T
  refine ⟨⟨_,shift_feasible hb ht,central_worst hm hh hr hc⟩, ?_⟩
  rintro z ⟨s,hs,hz⟩
  apply worst_upper hm hh hr hz hc
  rw [abs_of_nonneg hn, bestShift]
  rcases le_total (Real.sqrt (B*T)) (1/4) with hl | hl
  · rw [min_eq_left hl]; exact Or.inl (Real.abs_le_sqrt hs)
  · rw [min_eq_right hl]; exact Or.inr le_rfl

theorem action_maximin {I : Type*} [Fintype I] {τ : I → ℝ}
    (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (ht : 0 < T)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    IsGreatest {z : ℝ | ∃ v : I → ℝ, action τ v ≤ B ∧ IsLeast (outcomes M h (shift τ v) r) z}
      (score M h (retreat (bestShift B T) r)) := by
  have HG := budget_maximin hm hh hr hb ht
  obtain ⟨s,hs,hz⟩ := HG.1
  obtain ⟨v,hv,ha⟩ := (feasible_iff hτ hT ht).mpr hs
  refine ⟨⟨v,ha,by rw [hv]; exact hz⟩, ?_⟩
  rintro z ⟨v,ha,hz⟩
  exact HG.2 ⟨_,(feasible_iff hτ hT ht).mp ⟨v,rfl,ha⟩,hz⟩

theorem saturated_gust (M h : ℝ) (hr : 1/4 ≤ r) : robust M h r = M*(1-h) := by
  rw [← quarter_value, retreat, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    max_eq_left (sub_nonpos.mpr hr)]
  simp [score]

theorem eighth_neutral (M h : ℝ) : score M h (1/8) = M := by
  rw [score,show 4 * π * (1/8) = π/2 by ring,Real.cos_pi_div_two]
  ring

theorem above_neutral (hm : 0 < M) (hh : 0 < h) (hr : 0 ≤ r) (hs : |s| ≤ 1/4) :
    M < score M h (retreat s r) ↔ r + 1/8 < |s| := by
  have hx := retreat_bounds hr hs
  have hiff : M < score M h (retreat s r) ↔ 1/8 < retreat s r := by
    constructor
    · intro hp
      by_contra! hle
      have he := score_mono hm.le hh.le hx.1 (by norm_num) hle
      rw [eighth_neutral] at he
      exact (not_lt.mpr he) hp
    · intro hp
      have he := score_strict hm hh (by norm_num) hx.2 hp
      rwa [eighth_neutral] at he
  rw [hiff,retreat,lt_max_iff]
  constructor
  · rintro (hl | hl) <;> linarith
  · intro hl; exact Or.inr (by linarith)

theorem robust_above_neutral (hm : 0 < M) (hh : 0 < h) (hr : 0 ≤ r) :
    M < robust M h r ↔ r < 1/8 := by
  rw [← quarter_value, above_neutral hm hh hr (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  constructor <;> intro hl <;> linarith

theorem budget_above_neutral (hm : 0 < M) (hh : 0 < h) (hr : 0 ≤ r) :
    M < score M h (retreat (bestShift B T) r) ↔ r < 1/8 ∧ (r + 1/8)^2 < B*T := by
  have hc := bestShift_central B T
  rw [above_neutral hm hh hr hc.2,abs_of_nonneg hc.1,bestShift,lt_min_iff,
    Real.lt_sqrt (by positivity)]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

/-- A robust strict gain can be guaranteed for every perturbation in the
interval exactly when both the gust and the action tests pass. -/
theorem guaranteed_gain_iff (hm : 0 < M) (hh : 0 < h) (hr : 0 ≤ r)
    (hb : 0 ≤ B) (ht : 0 < T) :
    (∃ s : ℝ, s^2 ≤ B*T ∧ ∀ δ : ℝ, |δ| ≤ r → M < score M h (s+δ)) ↔
      r < 1/8 ∧ (r + 1/8)^2 < B*T := by
  have hmax := budget_maximin hm.le hh.le hr hb ht
  rw [← budget_above_neutral hm hh hr]
  constructor
  · rintro ⟨s,hs,hg⟩
    obtain ⟨z,hz⟩ := worst_exists hm.le hh.le hr s
    obtain ⟨δ,hd,he⟩ := hz.1
    have hopt := hmax.2 ⟨s,hs,hz⟩
    exact lt_of_lt_of_le (show M < z by rw [he]; exact hg δ hd) hopt
  · intro hgain
    obtain ⟨s,hs,hz⟩ := hmax.1
    exact ⟨s,hs,fun δ hd => lt_of_lt_of_le hgain (hz.2 ⟨δ,hd,rfl⟩)⟩

end ShadeInfo.FlowGust
