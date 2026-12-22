import SharpBasic

/-!
# Recovering distances from restricted scalar decoding

For a finite nonempty source, the best uniform error under a Lipschitz
constraint is half the maximal pairwise violation. A finite maximum of
lower cones attains it. The entire family of errors determines the
pullback pseudometric. Only the original state set must be finite.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip
open Finset

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L ε η : ℝ}

def IsDecoder (K : ℝ) (g : A → ℝ) : Prop :=
  ∀ a b, |g a - g b| ≤ K * dist a b

def Fits (p : X → A) (q : X → ℝ) (K ε : ℝ) : Prop :=
  ∃ g : A → ℝ, IsDecoder K g ∧ ∀ x, |q x - g (p x)| ≤ ε

def error (p : X → A) (q : X → ℝ) (K : ℝ) : ℝ :=
  sInf {ε : ℝ | Fits p q K ε}

def score (p : X → A) (q : X → ℝ) (K : ℝ) (xy : X × X) : ℝ :=
  |q xy.1 - q xy.2| - K * dist (p xy.1) (p xy.2)

variable [Fintype X] [Nonempty X]

def peak (p : X → A) (q : X → ℝ) (K : ℝ) : ℝ :=
  univ.sup' univ_nonempty (score p q K)

def cone (p : X → A) (q : X → ℝ) (K ε : ℝ) (a : A) : ℝ :=
  univ.sup' univ_nonempty (fun x => q x - ε - K * dist a (p x))

theorem cone_lower (p : X → A) (q : X → ℝ) (K ε : ℝ) (a : A) (x : X) :
    q x - ε - K * dist a (p x) ≤ cone p q K ε a :=
  le_sup' (fun i => q i - ε - K * dist a (p i)) (mem_univ x)

theorem cone_isDecoder (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) (ε : ℝ) :
    IsDecoder K (cone p q K ε) := by
  have dir (a b : A) : cone p q K ε a - cone p q K ε b ≤ K * dist a b := by
    apply sub_le_iff_le_add.mpr
    refine sup'_le _ _ (fun x _ => ?_)
    have h := mul_le_mul_of_nonneg_left (dist_triangle b a (p x)) hK
    rw [dist_comm b a, mul_add] at h
    linarith only [h, cone_lower p q K ε b x]
  intro a b
  exact abs_sub_le_iff.mpr ⟨dir a b, by rw [dist_comm]; exact dir b a⟩

theorem fits_iff (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    Fits p q K ε ↔ ∀ x y, |q x - q y| - K * dist (p x) (p y) ≤ 2 * ε := by
  constructor
  · rintro ⟨g,hg,hfit⟩ x y
    have hx := abs_sub_le_iff.mp (hfit x)
    have hy := abs_sub_le_iff.mp (hfit y)
    have h := abs_sub_le_iff.mp (hg (p x) (p y))
    apply sub_le_iff_le_add.mpr
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,h.1,h.2]
  · intro h
    refine ⟨cone p q K ε, cone_isDecoder p q hK ε, ?_⟩
    intro x
    apply abs_sub_le_iff.mpr
    constructor
    · have h₀ := cone_lower p q K ε (p x) x
      rw [dist_self, mul_zero, sub_zero] at h₀
      linarith only [h₀]
    · apply sub_le_iff_le_add.mpr
      refine sup'_le _ _ (fun y _ => ?_)
      linarith only [h x y, (abs_sub_le_iff.mp (le_refl |q x - q y|)).2]

theorem fits_iff_peak (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    Fits p q K ε ↔ peak p q K / 2 ≤ ε := by
  rw [fits_iff p q hK, div_le_iff₀ (show (0:ℝ) < 2 by norm_num), mul_comm ε]
  unfold peak
  rw [sup'_le_iff]
  exact ⟨fun h xy _ => h xy.1 xy.2, fun h x y => h (x,y) (mem_univ _)⟩

theorem error_eq_half_peak (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    error p q K = peak p q K / 2 := by
  have hc : Fits p q K (peak p q K / 2) := (fits_iff_peak p q hK).mpr le_rfl
  have hlo : ∀ ε, Fits p q K ε → peak p q K / 2 ≤ ε :=
    fun _ => (fits_iff_peak p q hK).mp
  exact le_antisymm (csInf_le ⟨_,fun _ h => hlo _ h⟩ hc)
    (le_csInf ⟨_,hc⟩ (fun _ h => hlo _ h))

theorem error_le_iff (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    error p q K ≤ ε ↔ Fits p q K ε := by
  rw [error_eq_half_peak p q hK, fits_iff_peak p q hK]

theorem fits_error (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    Fits p q K (error p q K) :=
  (error_le_iff p q hK).mp le_rfl

theorem error_nonneg (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    0 ≤ error p q K := by
  obtain ⟨g,_,hf⟩ := fits_error p q hK
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (abs_nonneg _).trans (hf x)

theorem pair_le (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) (x y : X) :
    |q x - q y| - K * dist (p x) (p y) ≤ 2 * error p q K :=
  (fits_iff p q hK).mp (fits_error p q hK) x y

theorem error_eq_zero_iff (p : X → A) (q : X → ℝ) (hK : 0 ≤ K) :
    error p q K = 0 ↔ ∀ x y, |q x - q y| ≤ K * dist (p x) (p y) := by
  have step : error p q K = 0 ↔ error p q K ≤ 0 :=
    ⟨fun h => h.le, fun h => le_antisymm h (error_nonneg p q hK)⟩
  rw [step, error_le_iff p q hK, fits_iff p q hK]
  simp only [mul_zero, sub_nonpos]

/-- The distance to a single anchor, scaled to the decoder budget. -/
def probe (r : X → B) (L : ℝ) (y : X) (x : X) : ℝ :=
  L * dist (r x) (r y)

theorem probe_exact (r : X → B) (hL : 0 ≤ L) (y : X) :
    error r (probe r L y) L = 0 := by
  apply (error_eq_zero_iff r _ hL).mpr
  intro x z
  unfold probe
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le (r x) (r z) (r y)) hL

/-- The excess in decoding every real task is bounded by η exactly
when every distance deficit, after scaling, is bounded by twice η. -/
theorem profile_le_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (∀ q : X → ℝ, error p q K ≤ error r q L + η) ↔
    ∀ x y, L * dist (r x) (r y) - K * dist (p x) (p y) ≤ 2 * η := by
  constructor
  · intro h x y
    have hq := h (probe r L y)
    rw [probe_exact r hL y, zero_add] at hq
    have hxy := (fits_iff p _ hK).mp ((error_le_iff p _ hK).mp hq) x y
    simpa only [probe, dist_self, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hL (dist_nonneg (x := r x) (y := r y)))] using hxy
  · intro h q
    rw [error_le_iff p q hK, fits_iff p q hK]
    intro x y
    linarith only [pair_le r q hL x y, h x y]

/-- The full comparison is certified by just one distance task per anchor. -/
theorem profile_iff_probes (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (∀ q : X → ℝ, error p q K ≤ error r q L + η) ↔
    ∀ y, error p (probe r L y) K ≤ η := by
  constructor
  · intro h y
    simpa only [probe_exact r hL y, zero_add] using h (probe r L y)
  · intro h
    apply (profile_le_iff p r hK hL).mpr
    intro x y
    have hxy := (fits_iff p _ hK).mp ((error_le_iff p _ hK).mp (h y)) x y
    simpa only [probe, dist_self, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hL (dist_nonneg (x := r x) (y := r y)))] using hxy

theorem profile_abs_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (∀ q : X → ℝ, |error p q K - error r q L| ≤ η) ↔
    ∀ x y, |K * dist (p x) (p y) - L * dist (r x) (r y)| ≤ 2 * η := by
  constructor
  · intro h x y
    apply abs_sub_le_iff.mpr
    exact ⟨(profile_le_iff r p hL hK).mp (fun q => by
      linarith only [(abs_sub_le_iff.mp (h q)).2]) x y,
      (profile_le_iff p r hK hL).mp (fun q => by
      linarith only [(abs_sub_le_iff.mp (h q)).1]) x y⟩
  · intro h q
    apply abs_sub_le_iff.mpr
    have e₁ := (profile_le_iff p r hK hL).mpr
      (fun x y => (abs_sub_le_iff.mp (h x y)).2) q
    have e₂ := (profile_le_iff r p hL hK).mpr
      (fun x y => (abs_sub_le_iff.mp (h x y)).1) q
    constructor <;> linarith only [e₁, e₂]

theorem profile_eq_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    (∀ q : X → ℝ, error p q K = error r q L) ↔
    ∀ x y, K * dist (p x) (p y) = L * dist (r x) (r y) := by
  simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using
    (profile_abs_iff (η := 0) p r hK hL)

/-- Directed deficit of scaled distances. Both orders use the same state set. -/
def deficit (p : X → A) (r : X → B) (K L : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun xy : X × X =>
    L * dist (r xy.1) (r xy.2) - K * dist (p xy.1) (p xy.2))

theorem deficit_le_iff (p : X → A) (r : X → B) :
    deficit p r K L ≤ ε ↔ ∀ x y, L * dist (r x) (r y) - K * dist (p x) (p y) ≤ ε := by
  unfold deficit
  rw [sup'_le_iff]
  exact ⟨fun h x y => h (x,y) (mem_univ _), fun h xy _ => h xy.1 xy.2⟩

theorem error_gap_le (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) (q : X → ℝ) :
    error p q K - error r q L ≤ deficit p r K L / 2 := by
  have hr : ∀ q : X → ℝ, error p q K ≤ error r q L + deficit p r K L / 2 :=
    (profile_le_iff p r hK hL).mpr (fun x y => by
      rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      exact (deficit_le_iff p r).mp le_rfl x y)
  linarith only [hr q]

theorem exists_probe_gap (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    ∃ y, error p (probe r L y) K = deficit p r K L / 2 := by
  obtain ⟨⟨x,y⟩,_,hd⟩ := exists_mem_eq_sup' (univ_nonempty (α := X × X))
    (fun xy => L * dist (r xy.1) (r xy.2) - K * dist (p xy.1) (p xy.2))
  change deficit p r K L = L * dist (r x) (r y) - K * dist (p x) (p y) at hd
  refine ⟨y, le_antisymm ?_ ?_⟩
  · simpa only [probe_exact r hL y, sub_zero] using error_gap_le p r hK hL (probe r L y)
  · have hx := pair_le p (probe r L y) hK x y
    simp only [probe, dist_self, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hL (dist_nonneg (x := r x) (y := r y)))] at hx
    linarith only [hx, hd]

theorem profile_gap_max (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IsGreatest (Set.range fun q : X → ℝ => error p q K - error r q L)
      (deficit p r K L / 2) := by
  constructor
  · obtain ⟨y,hy⟩ := exists_probe_gap p r hK hL
    exact ⟨probe r L y, by dsimp only; rw [probe_exact r hL y, sub_zero, hy]⟩
  · rintro _ ⟨q,rfl⟩
    exact error_gap_le p r hK hL q

theorem profile_abs_max (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    IsGreatest (Set.range fun q : X → ℝ => |error p q K - error r q L|)
      (max (deficit p r K L / 2) (deficit r p L K / 2)) := by
  constructor
  · rcases le_total (deficit r p L K / 2) (deficit p r K L / 2) with h|h
    · obtain ⟨y,hy⟩ := exists_probe_gap p r hK hL
      exact ⟨probe r L y, by dsimp only; rw [probe_exact r hL y, sub_zero,
        abs_of_nonneg (error_nonneg p _ hK), hy, max_eq_left h]⟩
    · obtain ⟨y,hy⟩ := exists_probe_gap r p hL hK
      exact ⟨probe p K y, by dsimp only; rw [abs_sub_comm, probe_exact p hK y, sub_zero,
        abs_of_nonneg (error_nonneg r _ hL), hy, max_eq_right h]⟩
  · rintro _ ⟨q,rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(error_gap_le p r hK hL q).trans (le_max_left _ _),
       (error_gap_le r p hL hK q).trans (le_max_right _ _)⟩

/-- Each scaled distance can be reconstructed directly from the errors.
The task given by distance to the second state attains the maximum. -/
theorem reconstruct (p : X → A) (hK : 0 ≤ K) (x y : X) :
    IsGreatest (Set.range fun q : X → ℝ => |q x - q y| - 2 * error p q K)
      (K * dist (p x) (p y)) := by
  constructor
  · refine ⟨probe p K y, ?_⟩
    dsimp only
    rw [probe_exact p hK y]
    simp only [probe, dist_self, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hK (dist_nonneg (x := p x) (y := p y)))]
  · rintro _ ⟨q,rfl⟩
    dsimp only
    linarith only [pair_le p q hK x y]

end ShadeInfo.Lip
