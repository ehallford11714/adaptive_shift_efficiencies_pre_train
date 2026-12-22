import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact translation frontier for the sinusoidal aperture

This proof starts with the explicit score for a translated pattern. The
parameters M and h are fixed while optimizing the displacement. The score
bound uses only nonnegativity. The upper bound h ≤ 1 guarantees that even
the trough is nonnegative. Strict necessity of the peak budget requires
positive contrast M*h.

Piecewise constant velocities may have unequal nonnegative durations.
Their integrated squared speed is minimized at constant velocity, so the
attainable displacements are exactly the interval described by s² ≤ B*T.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowFrontier
open Finset Real

variable {T B M h s t : ℝ}

def score (M h s : ℝ) : ℝ := M * (1 - h * Real.cos (4 * π * s))

def bestShift (B T : ℝ) : ℝ := min (Real.sqrt (B*T)) (1/4)

theorem score_abs (M h s : ℝ) : score M h |s| = score M h s := by
  have ht : 4 * π * |s| = |4 * π * s| := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 4 * π by positivity)]
  rw [score, ht, Real.cos_abs, score]

theorem score_bounds (hm : 0 ≤ M) (hh : 0 ≤ h) (s : ℝ) :
    M*(1-h) ≤ score M h s ∧ score M h s ≤ M*(1+h) := by
  unfold score
  constructor
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_of_le_one_right hh (Real.cos_le_one _)) _) hm
  · have hb := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (4 * π * s)) hh
    exact mul_le_mul_of_nonneg_left (by linarith only [hb]) hm

theorem score_nonneg (hm : 0 ≤ M) (hh : h ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    0 ≤ score M h s :=
  (mul_nonneg hm (sub_nonneg.mpr hh.2)).trans (score_bounds hm hh.1 s).1

theorem quarter_peak (M h : ℝ) : score M h (1/4) = M*(1+h) := by
  rw [score, show (4:ℝ) * π * (1/4) = π by ring, Real.cos_pi]
  ring

theorem score_mono (hm : 0 ≤ M) (hh : 0 ≤ h) (hs : 0 ≤ s) (ht : t ≤ 1/4)
    (hst : s ≤ t) : score M h s ≤ score M h t := by
  have hp : (0:ℝ) < 4 * π := by positivity
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (mul_nonneg hp.le hs) (show 4 * π * t ≤ π by
      simpa only [show (4:ℝ) * π * (1/4) = π by ring] using mul_le_mul_of_nonneg_left ht hp.le)
    (mul_le_mul_of_nonneg_left hst hp.le)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hcos hh) _) hm

theorem score_strict (hm : 0 < M) (hh : 0 < h) (hs : 0 ≤ s) (ht : t ≤ 1/4)
    (hst : s < t) : score M h s < score M h t := by
  have hp : (0:ℝ) < 4 * π := by positivity
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg hp.le hs) (show 4 * π * t ≤ π by
      simpa only [show (4:ℝ) * π * (1/4) = π by ring] using mul_le_mul_of_nonneg_left ht hp.le)
    (mul_lt_mul_of_pos_left hst hp)
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hcos hh) _) hm

theorem shift_feasible (hb : 0 ≤ B) (ht : 0 < T) :
    (bestShift B T)^2 ≤ B*T := by
  have hn : 0 ≤ bestShift B T := le_min (Real.sqrt_nonneg _) (by norm_num)
  exact (Real.le_sqrt hn (mul_nonneg hb ht.le)).mp (min_le_left _ _)

theorem score_le_optimum (hm : 0 ≤ M) (hh : 0 ≤ h) (hs : s^2 ≤ B*T) :
    score M h s ≤ score M h (bestShift B T) := by
  unfold bestShift
  rcases le_total (Real.sqrt (B*T)) (1/4) with hr | hr
  · rw [min_eq_left hr, ← score_abs M h s]
    exact score_mono hm hh (abs_nonneg _) hr (Real.abs_le_sqrt hs)
  · rw [min_eq_right hr, quarter_peak]
    exact (score_bounds hm hh s).2

theorem optimum (hm : 0 ≤ M) (hh : 0 ≤ h) (hb : 0 ≤ B) (ht : 0 < T) :
    IsGreatest {v : ℝ | ∃ s : ℝ, s^2 ≤ B*T ∧ v = score M h s}
      (score M h (bestShift B T)) := by
  refine ⟨⟨_, shift_feasible hb ht, rfl⟩, ?_⟩
  rintro _ ⟨_,hs,rfl⟩
  exact score_le_optimum hm hh hs

/-- When contrast is positive, a peak requires at least a quarter unit
of absolute displacement. This is a requirement on the chosen shift, not
a claim that all larger shifts are optimal. -/
theorem peak_requires_quarter (hm : 0 < M) (hh : 0 < h)
    (hp : score M h s = M*(1+h)) : 1/4 ≤ |s| := by
  by_contra! hl
  have hs := score_strict hm hh (abs_nonneg _) le_rfl hl
  rw [score_abs,quarter_peak,hp] at hs
  exact lt_irrefl _ hs

theorem peak_iff (hm : 0 < M) (hh : 0 < h) :
    (∃ s : ℝ, s^2 ≤ B*T ∧ score M h s = M*(1+h)) ↔ 1/16 ≤ B*T := by
  constructor
  · rintro ⟨s,hs,hp⟩
    have hl := peak_requires_quarter hm hh hp
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hl 2
    rw [sq_abs] at hq
    linarith only [hq,hs]
  · intro hu
    exact ⟨1/4,by linarith only [hu],quarter_peak _ _⟩

variable {I : Type*} [Fintype I] {τ : I → ℝ}

def shift (τ v : I → ℝ) : ℝ := ∑ i, τ i * v i

def action (τ v : I → ℝ) : ℝ := ∑ i, τ i * v i ^ 2

theorem action_bound (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (v : I → ℝ) :
    (shift τ v)^2 ≤ action τ v * T := by
  rw [← hT]
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r := fun i => τ i * v i) (f := fun i => τ i * v i ^ 2) (g := τ)
    (fun i _ => mul_nonneg (hτ i) (sq_nonneg _)) (fun i _ => hτ i) (fun i _ => by ring)

theorem constant_velocity (hT : ∑ i, τ i = T) (ht : 0 < T) (s : ℝ) :
    shift τ (fun _ => s/T) = s ∧ action τ (fun _ => s/T) = s^2/T := by
  unfold shift action
  rw [← sum_mul, hT, ← sum_mul, hT]
  constructor
  · field_simp
  · field_simp
    ring

theorem least_action (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (ht : 0 < T) (s : ℝ) :
    IsLeast {a : ℝ | ∃ v : I → ℝ, shift τ v = s ∧ a = action τ v} (s^2/T) := by
  have hs := constant_velocity hT ht s
  refine ⟨⟨_, hs.1, hs.2.symm⟩, ?_⟩
  rintro _ ⟨v,rfl,rfl⟩
  exact (div_le_iff₀ ht).mpr (action_bound hτ hT v)

theorem feasible_iff (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (ht : 0 < T) :
    (∃ v : I → ℝ, shift τ v = s ∧ action τ v ≤ B) ↔ s^2 ≤ B*T := by
  constructor
  · rintro ⟨v,rfl,hb⟩
    exact (action_bound hτ hT v).trans (mul_le_mul_of_nonneg_right hb ht.le)
  · intro hs
    have hu := constant_velocity hT ht s
    exact ⟨_, hu.1, hu.2.trans_le ((div_le_iff₀ ht).mpr hs)⟩

theorem action_frontier (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (ht : 0 < T)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (hh : 0 ≤ h) :
    IsGreatest {z : ℝ | ∃ v : I → ℝ, action τ v ≤ B ∧ z = score M h (shift τ v)}
      (score M h (bestShift B T)) := by
  obtain ⟨v,hv,ha⟩ := (feasible_iff hτ hT ht).mpr (shift_feasible hb ht)
  refine ⟨⟨v,ha,by rw [hv]⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact score_le_optimum hm hh ((feasible_iff hτ hT ht).mp ⟨u,rfl,hu⟩)

theorem action_peak_iff (hτ : ∀ i, 0 ≤ τ i) (hT : ∑ i, τ i = T) (ht : 0 < T)
    (hm : 0 < M) (hh : 0 < h) :
    (∃ v : I → ℝ, action τ v ≤ B ∧ score M h (shift τ v) = M*(1+h)) ↔ 1/16 ≤ B*T := by
  rw [← peak_iff hm hh]
  constructor
  · rintro ⟨v,hb,hp⟩
    exact ⟨_,(feasible_iff hτ hT ht).mp ⟨v,rfl,hb⟩,hp⟩
  · rintro ⟨s,hs,hp⟩
    obtain ⟨v,hv,ha⟩ := (feasible_iff hτ hT ht).mpr hs
    exact ⟨v,ha,by rw [hv,hp]⟩

end ShadeInfo.FlowFrontier
