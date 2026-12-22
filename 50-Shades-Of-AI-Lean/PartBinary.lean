import PartBounds
import PartExact

/-!
# Optimal alphabet for binary profiles with additive error

The closed balls of the single-linkage pseudoultrametric at radius twice
the tolerance form a partition. Every accurate representation must keep
distinct balls apart. A representation by the rows of a cut ultrametric
attains this bound for binary probes. Restricting a larger grid to its
endpoints gives a lower bound for every grid.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.PartBounds

open Lip
universe u
variable {X : Type*} {A : Type u} {B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
  {K L Δ R η : ℝ} {m k : ℕ}

def cluster (p : X → A) (K R η : ℝ) (x : X) : Set X :=
  {y | singleLink p K R x y ≤ 2 * η}

def clusterCount (p : X → A) (K R η : ℝ) : ℕ :=
  Nat.card (Set.range (cluster p K R η))

private def cut (η d : ℝ) : ℝ := if d ≤ 2 * η then 0 else d

private theorem cut_mono (hη : 0 ≤ η) : Monotone (cut η) := by
  intro d e h
  unfold cut
  by_cases he : e ≤ 2 * η
  · rw [if_pos he, if_pos (h.trans he)]
  · rw [if_neg he]
    split
    · linarith only [he,hη]
    · exact h

variable [Fintype X] [Nonempty X]

/-- One-sided stability in the binary profile is equivalent to one-sided
stability of the reconstructed ultrametric, with sharp factor two. -/
theorem binary_shift_iff (p : X → A) (r : X → B) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Binary R q → error r q L ≤ error p q K + η) ↔
      ∀ x y, singleLink p K R x y ≤ singleLink r L R x y + 2 * η := by
  constructor
  · intro h x y
    obtain ⟨q,hq,he⟩ := (binary_reconstruct p K R x y).1
    have hr : |q x - q y| - 2 * error r q L ≤ singleLink r L R x y :=
      (binary_reconstruct r L R x y).2 ⟨q,hq,rfl⟩
    dsimp only at he
    linarith only [hr,he,h q hq]
  · intro h q hq
    rw [error_le_iff r q hL, fits_iff r q hL]
    intro x y
    have hp : |q x - q y| - 2 * error p q K ≤ singleLink p K R x y :=
      (binary_reconstruct p K R x y).2 ⟨q,hq,rfl⟩
    linarith only [hp,h x y,(singleLink_le r hL hR x y).trans (min_le_right _ _)]

theorem binary_abs_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Binary R q → |error p q K - error r q L| ≤ η) ↔
      ∀ x y, |singleLink p K R x y - singleLink r L R x y| ≤ 2 * η := by
  constructor
  · intro h x y
    have hp := (binary_shift_iff (K := K) (η := η) p r hL hR).mp
      (fun q hq => by linarith only [(abs_sub_le_iff.mp (h q hq)).2]) x y
    have hr := (binary_shift_iff (K := L) (η := η) r p hK hR).mp
      (fun q hq => by linarith only [(abs_sub_le_iff.mp (h q hq)).1]) x y
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [hp,hr]
  · intro h q hq
    have hp := (binary_shift_iff (K := K) (η := η) p r hL hR).mpr
      (fun x y => by linarith only [(abs_sub_le_iff.mp (h x y)).1]) q hq
    have hr := (binary_shift_iff (K := L) (η := η) r p hK hR).mpr
      (fun x y => by linarith only [(abs_sub_le_iff.mp (h x y)).2]) q hq
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [hp,hr]

theorem cluster_eq_iff (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (x y : X) :
    cluster p K R η x = cluster p K R η y ↔ singleLink p K R x y ≤ 2 * η := by
  constructor
  · intro h
    change y ∈ cluster p K R η x
    rw [h]
    change singleLink p K R y y ≤ 2 * η
    rw [singleLink_self p hK hR]
    exact mul_nonneg (by norm_num) hη
  · intro h
    have hr : singleLink p K R y x ≤ 2 * η := by rwa [singleLink_comm]
    ext z
    exact ⟨fun hx => (singleLink_strong_triangle p hK hR y x z).trans (max_le hr hx),
      fun hy => (singleLink_strong_triangle p hK hR x y z).trans (max_le h hy)⟩

omit [Fintype X] [Nonempty X] in
/-- Any finite grid contains its two extreme levels. -/
theorem Accurate.endpoints {p : X → A} {r : X → B} (ha : Accurate p r K L Δ m η)
    (q : X → ℝ) (hq : Binary (Δ * m) q) :
    |error p q K - error r q L| ≤ η := by
  obtain ⟨b,hb,rfl⟩ := PartExact.binary_grid hq
  exact ha b hb

/-- This obstruction applies even if the candidate can use a new geometry. -/
theorem clusterCount_le_admits (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (hη : 0 ≤ η) (ha : Admits p K Δ m η k) :
    clusterCount p K (Δ * m) η ≤ k := by
  obtain ⟨B,inst,r,L,c,hL,he,hc⟩ := ha
  have hR := mul_nonneg hΔ (Nat.cast_nonneg (α := ℝ) m)
  let f := cluster p K (Δ * m) η
  have hf (x y : X) (hs : c x = c y) : f x = f y := by
    apply (cluster_eq_iff p hK hR hη x y).mpr
    have h := (binary_abs_iff p r hK hL hR).mp he.endpoints x y
    have hu := (singleLink_le r hL hR x y).trans (min_le_right _ _)
    rw [hc x y hs, dist_self, mul_zero] at hu
    linarith only [hu,(abs_sub_le_iff.mp h).1]
  let g : Set.range f → Fin k := fun a => c (Set.rangeSplitting f a)
  have hi : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact (Set.apply_rangeSplitting f a).symm.trans
      ((hf _ _ hab).trans (Set.apply_rangeSplitting f b))
  simpa only [clusterCount, f, Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective g hi

theorem clusterCount_le_alphabet (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (m : ℕ) (hη : 0 ≤ η) :
    clusterCount p K (Δ * m) η ≤ alphabet p K Δ m η :=
  clusterCount_le_admits p hK hΔ hη (alphabet_attained p hK Δ m hη)


/-- Row representation of the ultrametric obtained by collapsing each ball.
The finite coordinate index and universe lift keep the host in the same
universe as A, even if the source has a different universe. -/
def binaryCode (p : X → A) (K R η : ℝ) (x : X) (i : Fin (Fintype.card X)) :
    ULift.{u} ℝ :=
  ULift.up (cut η (singleLink p K R x ((Fintype.equivFin X).symm i)))

theorem binaryCode_dist (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (x y : X) :
    dist (binaryCode p K R η x) (binaryCode p K R η y) =
      if singleLink p K R x y ≤ 2 * η then 0 else singleLink p K R x y := by
  let d := fun i j => cut η (singleLink p K R i j)
  have hn (i j : X) : 0 ≤ d i j := by
    unfold d cut
    split
    · exact le_rfl
    · exact singleLink_nonneg p hK R i j
  have hd (i j z : X) : d i z - d j z ≤ d i j := by
    have ht : d i z ≤ max (d i j) (d j z) := by
      rcases le_max_iff.mp (singleLink_strong_triangle p hK hR i j z) with h|h
      · exact le_max_of_le_left (cut_mono hη h)
      · exact le_max_of_le_right (cut_mono hη h)
    exact sub_le_iff_le_add.mpr (ht.trans
      (max_le (le_add_of_nonneg_right (hn j z)) (le_add_of_nonneg_left (hn i j))))
  change dist (binaryCode p K R η x) (binaryCode p K R η y) = d x y
  apply le_antisymm
  · apply (dist_pi_le_iff (hn x y)).mpr
    intro i
    rw [ULift.dist_eq,Real.dist_eq]
    let z := (Fintype.equivFin X).symm i
    change |d x z - d y z| ≤ d x y
    have hc : d x y = d y x := by unfold d; rw [singleLink_comm]
    exact abs_sub_le_iff.mpr ⟨hd x y z,(hd y x z).trans_eq hc.symm⟩
  · have h := dist_le_pi_dist (binaryCode p K R η x)
      (binaryCode p K R η y) (Fintype.equivFin X y)
    rw [ULift.dist_eq, Real.dist_eq] at h
    simp only [binaryCode, Equiv.symm_apply_apply] at h
    have hyy : d y y = 0 := by
      unfold d cut
      rw [singleLink_self p hK hR, if_pos (mul_nonneg (by norm_num) hη)]
    change |d x y - d y y| ≤ _ at h
    rw [hyy,sub_zero,abs_of_nonneg (hn x y)] at h
    exact h

theorem binaryCode_eq_iff (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (x y : X) :
    binaryCode p K R η x = binaryCode p K R η y ↔
      cluster p K R η x = cluster p K R η y := by
  rw [← dist_eq_zero, binaryCode_dist p hK hR hη, cluster_eq_iff p hK hR hη]
  by_cases h : singleLink p K R x y ≤ 2 * η
  · simp [h]
  · rw [if_neg h]
    exact iff_of_false (by linarith only [h,hη]) h

/-- The construction worsens no binary probe by more than η, and improves none. -/
theorem binaryCode_error (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η)
    {q : X → ℝ} (hq : Binary R q) :
    error p q K ≤ error (binaryCode p K R η) q 1 ∧
      error (binaryCode p K R η) q 1 ≤ error p q K + η := by
  constructor
  · rw [error_le_iff p q hK, fits_iff p q hK]
    intro x y
    have hle := (singleLink_le p hK hR x y).trans (min_le_right _ _)
    have hp := pair_le (binaryCode p K R η) q zero_le_one x y
    rw [one_mul,binaryCode_dist p hK hR hη] at hp
    split at hp
    · exact le_trans (sub_le_sub_left (mul_nonneg hK dist_nonneg) _) hp
    · exact le_trans (sub_le_sub_left hle _) hp
  · rw [error_le_iff _ _ zero_le_one, fits_iff _ _ zero_le_one]
    intro x y
    have hp : |q x - q y| - 2 * error p q K ≤ singleLink p K R x y :=
      (binary_reconstruct p K R x y).2 ⟨q,hq,rfl⟩
    rw [one_mul,binaryCode_dist p hK hR hη]
    split
    · rename_i h
      linarith only [h,hp]
    · linarith only [hη,hp]

theorem binaryCode_accurate (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    Accurate p (binaryCode p K Δ η) K 1 Δ 1 η := by
  intro b hb
  have hq : Binary Δ (level Δ b) := by
    intro x
    have h : b x = 0 ∨ b x = 1 := by have := hb x; omega
    rcases h with h|h <;> simp [level,h]
  obtain ⟨hl,hu⟩ := binaryCode_error p hK hΔ hη hq
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [hl,hu,hη]

theorem binary_cluster_admits (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    Admits p K Δ 1 η (clusterCount p K Δ η) := by
  let f := cluster p K Δ η
  letI := (Set.finite_range f).fintype
  let e : Set.range f ≃ Fin (clusterCount p K Δ η) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  refine ⟨_,inferInstance, binaryCode p K Δ η, 1, fun x => e (Set.rangeFactorization f x),
    zero_le_one,binaryCode_accurate p hK hΔ hη,?_⟩
  intro x y h
  exact (binaryCode_eq_iff p hK hΔ hη x y).mpr (congrArg Subtype.val (e.injective h))

/-- Exact minimum number of symbols for uniform binary-profile error η. -/
theorem binary_alphabet_eq (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    alphabet p K Δ 1 η = clusterCount p K Δ η := by
  apply le_antisymm
  · exact Nat.sInf_le (binary_cluster_admits p hK hΔ hη)
  · simpa only [Nat.cast_one,mul_one] using clusterCount_le_alphabet p hK hΔ 1 hη


/-- Existence criterion for every requested alphabet size, allowing unused symbols. -/
theorem binary_admits_iff (p : X → A) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) (hη : 0 ≤ η) :
    Admits p K Δ 1 η k ↔ clusterCount p K Δ η ≤ k := by
  constructor
  · intro ha
    simpa only [Nat.cast_one,mul_one] using clusterCount_le_admits p hK hΔ hη ha
  · intro hk
    obtain ⟨B,inst,r,L,c,hL,he,hc⟩ := binary_cluster_admits p hK hΔ hη
    refine ⟨B,inst,r,L,fun x => Fin.castLE hk (c x),hL,he,?_⟩
    intro x y hxy
    exact hc x y (Fin.ext (congrArg (fun a : Fin k => a.val) hxy))

/-- Below half the task range the balls are the components of the
closed sublevel graph of the original scaled distances. -/
theorem cluster_eq_iff_chain (p : X → A) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hcap : 2 * η < R) (x y : X) :
    cluster p K R η x = cluster p K R η y ↔ PartExact.Chain p K (2 * η) x y := by
  have hR : 0 ≤ R := by linarith only [hη,hcap]
  constructor
  · intro h
    have he : PartExact.Excess p K (binaryCode p K R η) 1 R 1 η := by
      intro b hb
      have ha := binaryCode_accurate p hK hR hη b hb
      linarith only [(abs_sub_le_iff.mp ha).2]
    apply PartExact.merge_component hK zero_le_one hη (by simpa using hcap) he x y
    rw [(binaryCode_eq_iff p hK hR hη x y).mpr h,dist_self,mul_zero]
  · intro h
    apply (cluster_eq_iff p hK hR hη x y).mpr
    induction h with
    | refl =>
      rw [singleLink_self p hK hR]
      exact mul_nonneg (by norm_num) hη
    | @tail i j _ hij ih =>
      exact (singleLink_strong_triangle p hK hR x i j).trans (max_le ih
        (((singleLink_le p hK hR i j).trans (min_le_right _ _)).trans hij))

/-- At and above half the range every task tolerates a constant reading. -/
theorem clusterCount_eq_one (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hcap : R ≤ 2 * η) : clusterCount p K R η = 1 := by
  let x := Classical.arbitrary X
  have h : Set.range (cluster p K R η) = {cluster p K R η x} := by
    ext u
    constructor
    · rintro ⟨y,rfl⟩
      exact (cluster_eq_iff p hK hR hη y x).mpr
        (((singleLink_le p hK hR y x).trans (min_le_left _ _)).trans hcap)
    · intro hu
      exact ⟨x,(Set.mem_singleton_iff.mp hu).symm⟩
  unfold clusterCount
  rw [h]
  simp

end ShadeInfo.PartBounds
