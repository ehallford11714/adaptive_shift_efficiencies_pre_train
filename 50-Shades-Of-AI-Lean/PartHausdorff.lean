import InfoBounded

/-!
# An exact partition criterion by Hausdorff recoding

For a partition c of the source states, encode each occupied cell by its
distance-to-cell function on the source. Its ambient norm is the finite
supremum norm. This realizes the Hausdorff distances between the cells
in the scaled pullback pseudometric. No representative need be chosen.

The same codebook is optimal simultaneously for every cap R (including
zero) on the range of the scalar tasks and also for unrestricted tasks.
The number of labels is the resource here. Computing the codebook and
storing its distance coordinates are not priced by that number.
-/

noncomputable section
set_option autoImplicit false
namespace ShadeInfo.Hausdorff
open scoped Classical
open Finset Lip

variable {X A C B : Type*} [Fintype X] [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L R η δ : ℝ}

def cell (c : X → C) (a : C) : Finset X := univ.filter fun x => c x = a

theorem mem_cell (c : X → C) (a : C) (x : X) : x ∈ cell c a ↔ c x = a := by
  simp [cell]

theorem occupied (c : X → C) (x : X) : (cell c (c x)).Nonempty :=
  ⟨x,(mem_cell c (c x) x).mpr rfl⟩

/-- Coordinates of unoccupied labels are immaterial. -/
def row (c : X → C) (p : X → A) (K : ℝ) (a : C) (z : X) : ℝ :=
  if h : (cell c a).Nonempty then
    (cell c a).inf' h fun u => K * dist (p z) (p u)
  else 0

theorem row_witness (c : X → C) (p : X → A) (K : ℝ) (x z : X) :
    ∃ u, c u = c x ∧ row c p K (c x) z = K * dist (p z) (p u) := by
  obtain ⟨u,hu,he⟩ := exists_mem_eq_inf' (occupied c x) fun i => K * dist (p z) (p i)
  exact ⟨u,(mem_cell _ _ _).mp hu,by rw [row,dif_pos (occupied c x),he]⟩

theorem row_le (c : X → C) (p : X → A) (K : ℝ) (z : X) {a : C} {u : X} (hu : c u = a) :
    row c p K a z ≤ K * dist (p z) (p u) := by
  subst a
  rw [row,dif_pos (occupied c u)]
  exact inf'_le (fun i => K * dist (p z) (p i)) ((mem_cell _ _ _).mpr rfl)

theorem row_nonneg (c : X → C) (p : X → A) (hK : 0 ≤ K) (x z : X) :
    0 ≤ row c p K (c x) z := by
  obtain ⟨u,_,he⟩ := row_witness c p K x z
  exact he.symm ▸ mul_nonneg hK dist_nonneg

theorem row_zero (c : X → C) (p : X → A) (hK : 0 ≤ K) (x : X) :
    row c p K (c x) x = 0 := by
  exact le_antisymm (by simpa using row_le c p K x (u:=x) rfl)
    (row_nonneg c p hK x x)

/-- Every point of the first cell has a match in the second. -/
def Matches (c : X → C) (p : X → A) (K δ : ℝ) (x y : X) : Prop :=
  ∀ u, c u = c x → ∃ v, c v = c y ∧ K * dist (p u) (p v) ≤ δ

theorem matches_of_dist (c : X → C) (p : X → A) (hK : 0 ≤ K) {x y : X}
    (h : dist (row c p K (c x)) (row c p K (c y)) ≤ δ) :
    Matches c p K δ x y := by
  intro u hu
  obtain ⟨v,hv,he⟩ := row_witness c p K y u
  refine ⟨v,hv,?_⟩
  have hc := (dist_le_pi_dist (row c p K (c x)) (row c p K (c y)) u).trans h
  rw [← hu,Real.dist_eq,row_zero c p hK,zero_sub,abs_neg,he,
    abs_of_nonneg (mul_nonneg hK dist_nonneg)] at hc
  exact hc

theorem row_diff (c : X → C) (p : X → A) (hK : 0 ≤ K) {x y : X}
    (h : Matches c p K δ x y) (z : X) :
    row c p K (c y) z - row c p K (c x) z ≤ δ := by
  obtain ⟨u,hu,he⟩ := row_witness c p K x z
  obtain ⟨v,hv,hv'⟩ := h u hu
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (p z) (p u) (p v)) hK
  rw [mul_add] at ht
  linarith only [he,ht,hv',row_le c p K z hv]

/-- Exact finite Hausdorff characterization by two directed matchings. -/
theorem hausdorff_iff (c : X → C) (p : X → A) (hK : 0 ≤ K) (x y : X) :
    dist (row c p K (c x)) (row c p K (c y)) ≤ δ ↔
    Matches c p K δ x y ∧ Matches c p K δ y x := by
  constructor
  · intro h
    exact ⟨matches_of_dist c p hK h,matches_of_dist c p hK ((dist_comm _ _).le.trans h)⟩
  · rintro ⟨h,g⟩
    obtain ⟨v,_,hv⟩ := h x rfl
    have hδ : 0 ≤ δ := (mul_nonneg hK dist_nonneg).trans hv
    refine (dist_pi_le_iff hδ).mpr fun z => ?_
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨row_diff c p hK g z,row_diff c p hK h z⟩

/-- The pairwise distortion uses one diameter, not two. -/
theorem distortion (c : X → C) (p : X → A) (hK : 0 ≤ K)
    (hd : ∀ x y, c x = c y → K * dist (p x) (p y) ≤ δ) (x y : X) :
    |K * dist (p x) (p y) - dist (row c p K (c x)) (row c p K (c y))| ≤ δ := by
  have hm (a b : X) : Matches c p K (K * dist (p a) (p b) + δ) a b := by
    intro u hu
    refine ⟨b,rfl,?_⟩
    have ht := mul_le_mul_of_nonneg_left (dist_triangle (p u) (p a) (p b)) hK
    rw [mul_add] at ht
    linarith only [ht,hd u a hu]
  have hmax := (hausdorff_iff c p hK x y).mpr ⟨hm x y,by rw [dist_comm (p x)]; exact hm y x⟩
  obtain ⟨v,hv,hv'⟩ := matches_of_dist c p hK
    (show dist (row c p K (c x)) (row c p K (c y)) ≤ _ from le_rfl) x rfl
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (p x) (p v) (p y)) hK
  rw [mul_add] at ht
  rw [abs_sub_le_iff]
  constructor <;> linarith only [ht,hv',hd v y hv,hmax]

/-- The capped bound handles the trivial regime δ ≥ R, too. -/
theorem capped_distortion (c : X → C) (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hd : ∀ x y, c x = c y → min R (K * dist (p x) (p y)) ≤ δ) (x y : X) :
    |min R (K * dist (p x) (p y)) -
      min R (dist (row c p K (c x)) (row c p K (c y)))| ≤ δ := by
  by_cases hr : R ≤ δ
  · have ht := bounded_diff (q := fun b : Bool => if b then min R (K * dist (p x) (p y))
      else min R (dist (row c p K (c x)) (row c p K (c y)))) (R:=R)
      (by intro b; cases b
          · exact ⟨le_min hR dist_nonneg,min_le_left _ _⟩
          · exact ⟨le_min hR (mul_nonneg hK dist_nonneg),min_le_left _ _⟩) true false
    exact ht.trans hr
  have hf (u v : X) (h : c u = c v) : K * dist (p u) (p v) ≤ δ :=
    (min_le_iff.mp (hd u v h)).resolve_left hr
  have hb := distortion c p hK hf x y
  have hh (a b : ℝ) : |min R a - min R b| ≤ |a-b| := by
    rw [abs_sub_le_iff]
    constructor <;> rcases le_total R a with ha|ha <;> rcases le_total R b with hb'|hb' <;>
      simp only [min_eq_left, min_eq_right, ha, hb'] <;>
      linarith only [ha,hb',le_abs_self (a-b),neg_le_abs (a-b)]
  exact (hh _ _).trans hb

variable [Nonempty X]

theorem necessary (c : X → C) (p : X → A) (g : C → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : ∀ q, |error p q K - error (g ∘ c) q L| ≤ η) :
    ∀ x y, c x = c y → K * dist (p x) (p y) ≤ 2 * η := by
  intro x y hxy
  have ht := (profile_abs_iff p (g ∘ c) hK hL).mp h x y
  simpa only [Function.comp_apply,hxy,dist_self,mul_zero,sub_zero,
    abs_of_nonneg (mul_nonneg hK dist_nonneg)] using ht

theorem bounded_necessary (c : X → C) (p : X → A) (g : C → B)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : ∀ q, Bounded R q → |error p q K - error (g ∘ c) q L| ≤ η) :
    ∀ x y, c x = c y → min R (K * dist (p x) (p y)) ≤ 2 * η := by
  intro x y hxy
  have ht := (bounded_profile_abs_iff p (g ∘ c) hK hL hR).mp h x y
  simpa only [Function.comp_apply,hxy,dist_self,mul_zero,min_eq_right hR,sub_zero,
    abs_of_nonneg (le_min hR (mul_nonneg hK dist_nonneg))] using ht

theorem profile_iff (c : X → C) (p : X → A) (hK : 0 ≤ K) :
    (∀ q, |error p q K - error (row c p K ∘ c) q 1| ≤ η) ↔
    ∀ x y, c x = c y → K * dist (p x) (p y) ≤ 2 * η := by
  refine ⟨necessary c p _ hK zero_le_one,fun hd => ?_⟩
  apply (profile_abs_iff p _ hK zero_le_one).mpr
  simpa only [Function.comp_apply,one_mul] using distortion c p hK hd

theorem bounded_profile_iff (c : X → C) (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    (∀ q, Bounded R q → |error p q K - error (row c p K ∘ c) q 1| ≤ η) ↔
    ∀ x y, c x = c y → min R (K * dist (p x) (p y)) ≤ 2 * η := by
  refine ⟨bounded_necessary c p _ hK zero_le_one hR,fun hd => ?_⟩
  apply (bounded_profile_abs_iff p _ hK zero_le_one hR).mpr
  simpa only [Function.comp_apply,one_mul] using capped_distortion c p hK hR hd

theorem unrestricted_iff (c : X → C) (p : X → A) (hK : 0 ≤ K) :
    (∃ g : C → X → ℝ, ∀ q, |error p q K - error (g ∘ c) q 1| ≤ η) ↔
    ∀ x y, c x = c y → K * dist (p x) (p y) ≤ 2 * η := by
  constructor
  · rintro ⟨g,hg⟩
    exact necessary c p g hK zero_le_one hg
  · exact fun hd => ⟨row c p K,(profile_iff c p hK).mpr hd⟩

theorem bounded_iff (c : X → C) (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    (∃ g : C → X → ℝ, ∀ q, Bounded R q → |error p q K - error (g ∘ c) q 1| ≤ η) ↔
    ∀ x y, c x = c y → min R (K * dist (p x) (p y)) ≤ 2 * η := by
  constructor
  · rintro ⟨g,hg⟩
    exact bounded_necessary c p g hK zero_le_one hR hg
  · exact fun hd => ⟨row c p K,(bounded_profile_iff c p hK hR).mpr hd⟩

end ShadeInfo.Hausdorff
