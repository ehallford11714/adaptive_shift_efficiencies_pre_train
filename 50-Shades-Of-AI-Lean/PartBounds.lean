import InfoNoisy

/-!
# Alphabet size for approximate preservation of the finite-grid profile

A candidate may use an arbitrary pseudometric host and an arbitrary
nonnegative decoder slope. Its reading must factor through the chosen
alphabet. Packing and coloring bounds hold for every candidate.
A cover by source states supplies an explicit representative construction.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.PartBounds

open Lip

universe u
variable {X : Type*} {A : Type u} {B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ η t : ℝ} {m k : ℕ}

def clipped (p : X → A) (K Δ : ℝ) (m : ℕ) (x y : X) : ℝ :=
  min (Δ * m) (K * dist (p x) (p y))

/-- Proper coloring of the graph whose edges are the pairs at distance > t. -/
def Proper (d : X → X → ℝ) (t : ℝ) (c : X → Fin k) : Prop :=
  ∀ x y, t < d x y → c x ≠ c y

def chromatic (d : X → X → ℝ) (t : ℝ) : ℕ :=
  sInf {k | ∃ c : X → Fin k, Proper d t c}

def Covers (d : X → X → ℝ) (η : ℝ) (S : Finset X) : Prop :=
  ∀ x, ∃ y ∈ S, d x y ≤ η

def coverNumber (d : X → X → ℝ) (η : ℝ) : ℕ :=
  sInf {k | ∃ S : Finset X, S.card = k ∧ Covers d η S}

theorem packing_le_colors {d : X → X → ℝ} {c : X → Fin k} (hc : Proper d t c)
    (S : Finset X) (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t < d x y) :
    S.card ≤ k := by
  have hi : Function.Injective (fun a : ↥S => c a.val) := by
    intro a b hab
    apply Subtype.ext
    by_contra hn
    exact hc _ _ (hs _ a.property _ b.property hn) hab
  simpa using Fintype.card_le_of_injective _ hi

theorem clipped_self (p : X → A) (K : ℝ) (hΔ : 0 ≤ Δ) (m : ℕ) (x : X) :
    clipped p K Δ m x x = 0 := by
  simp [clipped, min_eq_right (mul_nonneg hΔ (Nat.cast_nonneg m))]

theorem clipped_triangle (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (m : ℕ)
    (x z y : X) :
    clipped p K Δ m x y ≤ clipped p K Δ m x z + clipped p K Δ m z y := by
  have hR : 0 ≤ Δ * (m : ℝ) := mul_nonneg hΔ (Nat.cast_nonneg m)
  have hn (a b : X) : 0 ≤ K * dist (p a) (p b) := mul_nonneg hK dist_nonneg
  unfold clipped
  rcases le_total (Δ * m) (K * dist (p x) (p z)) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hR (hn z y)))
  rw [min_eq_right h]
  rcases le_total (Δ * m) (K * dist (p z) (p y)) with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (hn x z))
  rw [min_eq_right h', ← mul_add]
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hK)

variable [Fintype X] [Nonempty X]

def Accurate (p : X → A) (r : X → B) (K L Δ : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  ∀ b : X → ℕ, (∀ z, b z ≤ m) → |error p (level Δ b) K - error r (level Δ b) L| ≤ η

/-- The finite-grid resolution term plus the allowance for profile noise. -/
def threshold (n : ℕ) (Δ η : ℝ) : ℝ :=
  Δ * ((n : ℝ) - 2) / ((n : ℝ) - 1) + 2 * η

/-- The candidate host is allowed to differ from the original. Alphabet
symbols may be unused. The last condition means the reading is constant
on every color class. -/
def Admits (p : X → A) (K Δ : ℝ) (m : ℕ) (η : ℝ) (k : ℕ) : Prop :=
  ∃ (B : Type u) (_ : PseudoMetricSpace B) (r : X → B) (L : ℝ) (c : X → Fin k),
    0 ≤ L ∧ Accurate p r K L Δ m η ∧ ∀ x y, c x = c y → r x = r y

def alphabet (p : X → A) (K Δ : ℝ) (m : ℕ) (η : ℝ) : ℕ :=
  sInf {k | Admits p K Δ m η k}

theorem accurate_coloring (p : X → A) (r : X → B) (c : X → Fin k)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hη : 0 ≤ η)
    (hn : 2 ≤ Fintype.card X) (he : Accurate p r K L Δ m η)
    (hc : ∀ x y, c x = c y → r x = r y) :
    Proper (clipped p K Δ m) (threshold (Fintype.card X) Δ η) c := by
  intro x y hxy hsame
  have hh := noisy_resolution p r m hK hL hΔ hη hn he x y
  rw [hc x y hsame, dist_self, mul_zero,
    min_eq_right (mul_nonneg hΔ.le (Nat.cast_nonneg m)), sub_zero] at hh
  exact (not_lt_of_ge ((le_abs_self _).trans hh)) hxy

omit [Nonempty X] in
theorem alphabet_attained (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (hη : 0 ≤ η) :
    Admits p K Δ m η (alphabet p K Δ m η) := by
  have h : {k | Admits p K Δ m η k}.Nonempty := by
    refine ⟨Fintype.card X, A, inferInstance, p, K, Fintype.equivFin X, hK, ?_, ?_⟩
    · intro b _
      simpa using hη
    · intro x y hxy
      exact congrArg p ((Fintype.equivFin X).injective hxy)
  exact Nat.sInf_mem h

/-- A uniform displacement certificate gives a guarantee for *every*
bounded real probe, hence for all the probes on the finite grid. -/
theorem representative_accurate (p : X → A) (f : X → X)
    (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hf : ∀ x, clipped p K Δ m x (f x) ≤ η) :
    Accurate p (p ∘ f) K K Δ m η := by
  have control (x y : X) :
      |clipped p K Δ m x y - clipped p K Δ m (f x) (f y)| ≤ 2 * η := by
    have hr (z : X) : clipped p K Δ m (f z) z ≤ η := by
      simpa only [clipped, dist_comm (p z) (p (f z))] using hf z
    have tri := clipped_triangle p hK hΔ m
    apply abs_sub_le_iff.mpr
    constructor
    · linarith only [tri x (f x) y, tri (f x) (f y) y, hf x, hr y]
    · linarith only [tri (f x) x (f y), tri x y (f y), hr x, hf y]
  intro b hb
  apply (bounded_profile_abs_iff p (p ∘ f) hK hK
    (mul_nonneg hΔ (Nat.cast_nonneg m))).mpr control (level Δ b)
  intro x
  exact ⟨mul_nonneg hΔ (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left (by exact_mod_cast hb x) hΔ⟩

theorem cover_admits (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (S : Finset X) (hs : Covers (clipped p K Δ m) η S) :
    Admits p K Δ m η S.card := by
  choose f hf hdist using hs
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨A, inferInstance, p ∘ f, K, fun x => e ⟨f x, hf x⟩, hK,
    representative_accurate p f hK hΔ hdist, ?_⟩
  intro x y hxy
  exact congrArg p (congrArg Subtype.val (e.injective hxy))

theorem alphabet_coloring (p : X → A) (m : ℕ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hη : 0 ≤ η) (hn : 2 ≤ Fintype.card X) :
    ∃ c : X → Fin (alphabet p K Δ m η),
      Proper (clipped p K Δ m) (threshold (Fintype.card X) Δ η) c := by
  obtain ⟨B, inst, r, L, c, hL, he, hc⟩ := alphabet_attained p hK Δ m hη
  exact ⟨c, accurate_coloring p r c hK hL hΔ hη hn he hc⟩

theorem packing_le_alphabet (p : X → A) (m : ℕ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hη : 0 ≤ η) (hn : 2 ≤ Fintype.card X)
    (S : Finset X) (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      threshold (Fintype.card X) Δ η < clipped p K Δ m x y) :
    S.card ≤ alphabet p K Δ m η := by
  obtain ⟨_, hc⟩ := alphabet_coloring p m hK hΔ hη hn
  exact packing_le_colors hc S hs

theorem alphabet_le_cover (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    alphabet p K Δ m η ≤ coverNumber (clipped p K Δ m) η := by
  have hs : {k | ∃ S : Finset X, S.card = k ∧ Covers (clipped p K Δ m) η S}.Nonempty := by
    refine ⟨_, Finset.univ, rfl, fun x => ⟨x, Finset.mem_univ _, ?_⟩⟩
    rw [clipped_self p K hΔ]
    exact hη
  obtain ⟨S, hcard, hcover⟩ := Nat.sInf_mem hs
  unfold coverNumber
  rw [← hcard]
  exact Nat.sInf_le (s := {k | Admits p K Δ m η k}) (cover_admits p hK hΔ S hcover)

/-- The alphabet minimum is bracketed by a chromatic number at the
necessary scale and an internal covering number at the sufficient scale. -/
theorem alphabet_bounds (p : X → A) (m : ℕ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hη : 0 ≤ η) (hn : 2 ≤ Fintype.card X) :
    chromatic (clipped p K Δ m) (threshold (Fintype.card X) Δ η) ≤ alphabet p K Δ m η ∧
    alphabet p K Δ m η ≤ coverNumber (clipped p K Δ m) η := by
  refine ⟨?_, alphabet_le_cover p m hK hΔ.le hη⟩
  exact Nat.sInf_le (s := {k | ∃ c : X → Fin k,
      Proper (clipped p K Δ m) (threshold (Fintype.card X) Δ η) c})
    (alphabet_coloring p m hK hΔ hη hn)

omit [Fintype X] [Nonempty X] in
/-- When the grid spans more than the threshold, the original scaled
metric gives exactly the same incompatibility graph as its clipping. -/
theorem proper_unclip (p : X → A) (K : ℝ) (c : X → Fin k) (ht : t < Δ * m) :
    Proper (clipped p K Δ m) t c ↔ Proper (fun x y => K * dist (p x) (p y)) t c := by
  simp only [Proper, clipped, lt_min_iff, ht, true_and]

theorem chromatic_unclipped_le (p : X → A) (m : ℕ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hη : 0 ≤ η) (hn : 2 ≤ Fintype.card X)
    (ht : threshold (Fintype.card X) Δ η < Δ * m) :
    chromatic (fun x y => K * dist (p x) (p y)) (threshold (Fintype.card X) Δ η)
      ≤ alphabet p K Δ m η := by
  obtain ⟨c, hc⟩ := alphabet_coloring p m hK hΔ hη hn
  exact Nat.sInf_le (s := {k | ∃ c : X → Fin k,
      Proper (fun x y => K * dist (p x) (p y)) (threshold (Fintype.card X) Δ η) c})
    ⟨c, (proper_unclip p K c ht).mp hc⟩

end ShadeInfo.PartBounds
