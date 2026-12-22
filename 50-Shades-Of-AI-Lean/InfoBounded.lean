import InfoLipschitz

/-!
# What bounded scalar tasks reveal about a reading

The allowed tasks take values in [0,R]. The Lipschitz budget remains
unchanged. Comparison over these tasks recovers exactly the distances
truncated at R. The directed maximum is attained by a capped distance
task. No strict positivity or injectivity hypotheses are needed.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip
open Finset

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L R ε η : ℝ}

def Bounded (R : ℝ) (q : X → ℝ) : Prop := ∀ x, 0 ≤ q x ∧ q x ≤ R

def cappedProbe (p : X → A) (K R : ℝ) (y : X) (x : X) : ℝ :=
  min R (K * dist (p x) (p y))

theorem cappedProbe_bounded (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (y : X) :
    Bounded R (cappedProbe p K R y) :=
  fun _ => ⟨le_min hR (mul_nonneg hK dist_nonneg), min_le_left _ _⟩

theorem bounded_diff {q : X → ℝ} (hq : Bounded R q) (x y : X) : |q x - q y| ≤ R := by
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [(hq x).1,(hq x).2,(hq y).1,(hq y).2]

theorem cappedProbe_dist (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (x y : X) :
    |cappedProbe p K R y x - cappedProbe p K R y y| = min R (K * dist (p x) (p y)) := by
  simp only [cappedProbe, dist_self, mul_zero, min_eq_right hR, sub_zero]
  exact abs_of_nonneg (le_min hR (mul_nonneg hK dist_nonneg))

variable [Fintype X] [Nonempty X]

theorem cappedProbe_exact (p : X → A) (hK : 0 ≤ K) (R : ℝ) (y : X) :
    error p (cappedProbe p K R y) K = 0 := by
  have d (x z : X) : cappedProbe p K R y x - cappedProbe p K R y z ≤
      K * dist (p x) (p z) := by
    apply sub_le_iff_le_add.mpr
    unfold cappedProbe
    rw [add_min]
    refine le_min (min_le_of_left_le (le_add_of_nonneg_left (mul_nonneg hK dist_nonneg))) ?_
    apply min_le_of_right_le
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle (p x) (p z) (p y)) hK
  apply (error_eq_zero_iff p _ hK).mpr
  intro x z
  exact abs_sub_le_iff.mpr ⟨d x z, by rw [dist_comm]; exact d z x⟩

theorem bounded_pair_le (p : X → A) {q : X → ℝ} (hK : 0 ≤ K) (hq : Bounded R q)
    (x y : X) :
    |q x - q y| - min R (K * dist (p x) (p y)) ≤ 2 * error p q K := by
  rw [sub_le_iff_le_add, add_min]
  exact le_min ((bounded_diff hq x y).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (error_nonneg p q hK))))
    (sub_le_iff_le_add.mp (pair_le p q hK x y))

/-- Only the scaled distances below the available task range can be recovered. -/
theorem bounded_reconstruct (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (x y : X) :
    IsGreatest ((fun q : X → ℝ => |q x - q y| - 2 * error p q K) '' {q | Bounded R q})
        (min R (K * dist (p x) (p y))) := by
  constructor
  · exact ⟨cappedProbe p K R y, cappedProbe_bounded p hK hR y,
      by dsimp only; rw [cappedProbe_exact p hK R y, mul_zero, sub_zero,
        cappedProbe_dist p hK hR x y]⟩
  · rintro _ ⟨q,hq,rfl⟩
    dsimp only
    linarith only [bounded_pair_le p hK hq x y]

theorem bounded_profile_le_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Bounded R q → error p q K ≤ error r q L + η) ↔
    ∀ x y, min R (L * dist (r x) (r y)) - min R (K * dist (p x) (p y)) ≤ 2 * η := by
  constructor
  · intro h x y
    have b := cappedProbe_bounded r hL hR y
    have e := h _ b
    rw [cappedProbe_exact r hL R y, zero_add] at e
    have v := bounded_pair_le p hK b x y
    rw [cappedProbe_dist r hL hR x y] at v
    linarith only [e,v]
  · intro h q hq
    rw [error_le_iff p q hK, fits_iff p q hK]
    intro x y
    linarith only [bounded_pair_le r hL hq x y, h x y,
      min_le_right R (K * dist (p x) (p y))]

theorem bounded_profile_abs_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Bounded R q → |error p q K - error r q L| ≤ η) ↔
    ∀ x y, |min R (K * dist (p x) (p y)) - min R (L * dist (r x) (r y))| ≤ 2 * η := by
  constructor
  · intro h x y
    apply abs_sub_le_iff.mpr
    exact ⟨(bounded_profile_le_iff r p hL hK hR).mp (fun q hq => by
      linarith only [(abs_sub_le_iff.mp (h q hq)).2]) x y,
      (bounded_profile_le_iff p r hK hL hR).mp (fun q hq => by
      linarith only [(abs_sub_le_iff.mp (h q hq)).1]) x y⟩
  · intro h q hq
    apply abs_sub_le_iff.mpr
    have e₁ := (bounded_profile_le_iff p r hK hL hR).mpr
      (fun x y => (abs_sub_le_iff.mp (h x y)).2) q hq
    have e₂ := (bounded_profile_le_iff r p hL hK hR).mpr
      (fun x y => (abs_sub_le_iff.mp (h x y)).1) q hq
    constructor <;> linarith only [e₁,e₂]

theorem bounded_profile_eq_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Bounded R q → error p q K = error r q L) ↔
    ∀ x y, min R (K * dist (p x) (p y)) = min R (L * dist (r x) (r y)) := by
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using
    (bounded_profile_abs_iff (η := 0) p r hK hL hR)

/-- A one-sided cap suffices for the directed maximum. -/
def boundedDeficit (p : X → A) (r : X → B) (K L R : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun xy : X × X =>
    min R (L * dist (r xy.1) (r xy.2)) - K * dist (p xy.1) (p xy.2))

theorem bounded_error_gap_le (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    {q : X → ℝ} (hq : Bounded R q) :
    error p q K - error r q L ≤ boundedDeficit p r K L R / 2 := by
  apply sub_le_iff_le_add.mpr
  rw [error_le_iff p q hK, fits_iff p q hK]
  intro x y
  have hd : min R (L * dist (r x) (r y)) - K * dist (p x) (p y)
      ≤ boundedDeficit p r K L R :=
    le_sup' (fun xy : X × X => min R (L * dist (r xy.1) (r xy.2)) -
      K * dist (p xy.1) (p xy.2)) (mem_univ (x,y))
  linarith only [hd, bounded_pair_le r hL hq x y]

theorem exists_cappedProbe_gap (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    ∃ y, error p (cappedProbe r L R y) K = boundedDeficit p r K L R / 2 := by
  obtain ⟨⟨x,y⟩,_,hd⟩ := exists_mem_eq_sup' (univ_nonempty (α := X × X))
    (fun xy => min R (L * dist (r xy.1) (r xy.2)) - K * dist (p xy.1) (p xy.2))
  change boundedDeficit p r K L R = min R (L * dist (r x) (r y)) - K * dist (p x) (p y) at hd
  refine ⟨y, le_antisymm ?_ ?_⟩
  · simpa only [cappedProbe_exact r hL R y, sub_zero] using
      bounded_error_gap_le p r hK hL (cappedProbe_bounded r hL hR y)
  · have hx := pair_le p (cappedProbe r L R y) hK x y
    rw [cappedProbe_dist r hL hR x y] at hx
    linarith only [hx,hd]

theorem bounded_profile_gap_max (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    IsGreatest ((fun q : X → ℝ => error p q K - error r q L) '' {q | Bounded R q})
      (boundedDeficit p r K L R / 2) := by
  constructor
  · obtain ⟨y,hy⟩ := exists_cappedProbe_gap p r hK hL hR
    exact ⟨cappedProbe r L R y, cappedProbe_bounded r hL hR y,
      by dsimp only; rw [cappedProbe_exact r hL R y, sub_zero, hy]⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact bounded_error_gap_le p r hK hL hq

theorem bounded_profile_abs_max (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    IsGreatest ((fun q : X → ℝ => |error p q K - error r q L|) '' {q | Bounded R q})
      (max (boundedDeficit p r K L R / 2) (boundedDeficit r p L K R / 2)) := by
  constructor
  · rcases le_total (boundedDeficit r p L K R / 2) (boundedDeficit p r K L R / 2) with h|h
    · obtain ⟨y,hy⟩ := exists_cappedProbe_gap p r hK hL hR
      exact ⟨cappedProbe r L R y, cappedProbe_bounded r hL hR y,
        by dsimp only; rw [cappedProbe_exact r hL R y, sub_zero,
          abs_of_nonneg (error_nonneg p _ hK), hy, max_eq_left h]⟩
    · obtain ⟨y,hy⟩ := exists_cappedProbe_gap r p hL hK hR
      exact ⟨cappedProbe p K R y, cappedProbe_bounded p hK hR y,
        by dsimp only; rw [abs_sub_comm, cappedProbe_exact p hK R y, sub_zero,
          abs_of_nonneg (error_nonneg r _ hL), hy, max_eq_right h]⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(bounded_error_gap_le p r hK hL hq).trans (le_max_left _ _),
       (bounded_error_gap_le r p hL hK hq).trans (le_max_right _ _)⟩

end ShadeInfo.Lip
