import InfoBounded

/-!
# Binary tasks, threshold graphs, and single linkage

For tasks with values in {0,R}, the error profile determines which source
states connect along chains of edges shorter than t, for every 0 < t ≤ R.
The reconstructed quantity is the greatest pseudoultrametric below the
scaled distances truncated at R. All results permit repeated readings.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip
open Relation

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L R t : ℝ}

def Binary (R : ℝ) (q : X → ℝ) : Prop := ∀ x, q x = 0 ∨ q x = R

/-- Connectivity in the graph on states with strict sublevel edges. -/
def ConnectedAt (p : X → A) (K t : ℝ) : X → X → Prop :=
  ReflTransGen (fun x y => K * dist (p x) (p y) < t)

theorem Binary.bounded {q : X → ℝ} (hq : Binary R q) (hR : 0 ≤ R) : Bounded R q := by
  intro x
  rcases hq x with hx|hx <;> rw [hx] <;> exact ⟨by linarith, by linarith⟩

theorem Binary.jump {q : X → ℝ} (hq : Binary R q) (hR : 0 ≤ R) {x y : X}
    (hxy : q x ≠ q y) : |q x - q y| = R := by
  rcases hq x with hx|hx <;> rcases hq y with hy|hy
  · exact False.elim (hxy (hx.trans hy.symm))
  · rw [hx,hy,zero_sub,abs_neg,abs_of_nonneg hR]
  · rw [hx,hy,sub_zero,abs_of_nonneg hR]
  · exact False.elim (hxy (hx.trans hy.symm))

variable [Fintype X] [Nonempty X]

theorem binary_threshold (p : X → A) {q : X → ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hq : Binary R q) (ht : t ≤ R) :
    error p q K ≤ (R-t)/2 ↔
      ∀ x y, K * dist (p x) (p y) < t → q x = q y := by
  rw [error_le_iff p q hK, fits_iff p q hK]
  constructor
  · intro h x y hxy
    by_contra hne
    linarith only [hq.jump hR hne, h x y, hxy]
  · intro h x y
    by_cases he : q x = q y
    · rw [he, sub_self, abs_zero]
      linarith only [ht, mul_nonneg hK (dist_nonneg (x := p x) (y := p y))]
    · rw [hq.jump hR he]
      linarith only [not_lt.mp (mt (h x y) he)]

theorem binary_connected (p : X → A) (hK : 0 ≤ K) (ht : 0 < t) (htR : t ≤ R) (x y : X) :
    ConnectedAt p K t x y ↔
    ∀ q : X → ℝ, Binary R q → error p q K ≤ (R-t)/2 → q x = q y := by
  classical
  have hR := ht.le.trans htR
  constructor
  · intro h q hq he
    have hed := (binary_threshold p hK hR hq htR).mp he
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (hed _ _ e)
  · intro h
    let q : X → ℝ := fun z => if ConnectedAt p K t x z then 0 else R
    have hq : Binary R q := by
      intro z
      unfold q
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    have he : error p q K ≤ (R-t)/2 := by
      apply (binary_threshold p hK hR hq htR).mpr
      intro i j hij
      have hc : ConnectedAt p K t x i ↔ ConnectedAt p K t x j := by
        constructor
        · exact fun hi => ReflTransGen.tail hi hij
        · have hji : K * dist (p j) (p i) < t := by rwa [dist_comm]
          exact fun hj => ReflTransGen.tail hj hji
      simp only [q, hc]
    have hx : ConnectedAt p K t x x := ReflTransGen.refl
    by_contra hy
    have hxy := h q hq he
    simp only [q, if_pos hx, if_neg hy] at hxy
    linarith only [hxy, ht, htR]

theorem binary_profile_le_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Binary R q → error p q K ≤ error r q L) ↔
    ∀ t : ℝ, 0 < t → t ≤ R → ∀ x y, ConnectedAt p K t x y → ConnectedAt r L t x y := by
  constructor
  · intro h t ht htR x y hc
    apply (binary_connected r hL ht htR x y).mpr
    intro q hq he
    exact (binary_connected p hK ht htR x y).mp hc q hq ((h q hq).trans he)
  · intro h q hq
    let t := R - 2 * error r q L
    have ht : t ≤ R := by unfold t; linarith only [error_nonneg r q hL]
    have hb : error r q L = (R-t)/2 := by unfold t; ring
    rw [hb, binary_threshold p hK hR hq ht]
    intro x y hxy
    have hp := lt_of_le_of_lt (mul_nonneg hK dist_nonneg) hxy
    have hc := h t hp ht x y (ReflTransGen.single hxy)
    exact (binary_connected r hL hp ht x y).mp hc q hq hb.le

theorem binary_profile_eq_iff (p : X → A) (r : X → B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) :
    (∀ q : X → ℝ, Binary R q → error p q K = error r q L) ↔
    ∀ t : ℝ, 0 < t → t ≤ R → ∀ x y, ConnectedAt p K t x y ↔ ConnectedAt r L t x y := by
  constructor
  · intro h t ht htR x y
    exact ⟨(binary_profile_le_iff p r hK hL hR).mp (fun q hq => (h q hq).le) t ht htR x y,
      (binary_profile_le_iff r p hL hK hR).mp (fun q hq => (h q hq).ge) t ht htR x y⟩
  · intro h q hq
    exact le_antisymm
      ((binary_profile_le_iff p r hK hL hR).mpr
        (fun t ht htR x y => (h t ht htR x y).mp) q hq)
      ((binary_profile_le_iff r p hL hK hR).mpr
        (fun t ht htR x y => (h t ht htR x y).mpr) q hq)

/-- The reconstructed distance for binary tasks. -/
def singleLink (p : X → A) (K R : ℝ) (x y : X) : ℝ :=
  sSup ((fun q : X → ℝ => |q x - q y| - 2 * error p q K) '' {q | Binary R q})

omit [Nonempty X] in
theorem binary_reconstruct (p : X → A) (K R : ℝ) (x y : X) :
    IsGreatest ((fun q : X → ℝ => |q x - q y| - 2 * error p q K) '' {q | Binary R q})
      (singleLink p K R x y) := by
  classical
  let S := {q : X → ℝ // Binary R q}
  letI : Fintype S := Fintype.ofInjective
    (fun q : S => fun x : X => decide (q.val x = 0)) (by
      intro u v huv
      apply Subtype.ext
      funext z
      have h : u.val z = 0 ↔ v.val z = 0 := decide_eq_decide.mp (congrFun huv z)
      rcases u.property z with h₁|h₁
      · exact h₁.trans (h.mp h₁).symm
      · rcases v.property z with h₂|h₂
        · exact (h.mpr h₂).trans h₂.symm
        · exact h₁.trans h₂.symm)
  letI : Nonempty S := ⟨⟨fun _ => 0, fun _ => Or.inl rfl⟩⟩
  let val : S → ℝ := fun q => |q.val x - q.val y| - 2 * error p q.val K
  have best : IsGreatest ((fun q : X → ℝ => |q x - q y| - 2 * error p q K) ''
      {q | Binary R q}) (Finset.univ.sup' Finset.univ_nonempty val) := by
    constructor
    · obtain ⟨q,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty val
      exact ⟨q.val,q.property,h.symm⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact Finset.le_sup' val (Finset.mem_univ (⟨q,hq⟩ : S))
  unfold singleLink
  rw [best.csSup_eq]
  exact best

theorem singleLink_nonneg (p : X → A) (hK : 0 ≤ K) (R : ℝ) (x y : X) :
    0 ≤ singleLink p K R x y := by
  let q : X → ℝ := fun _ => 0
  have hq : Binary R q := fun _ => Or.inl rfl
  have h0 : error p q K = 0 := by
    apply (error_eq_zero_iff p q hK).mpr
    intro i j
    simpa only [q, sub_self, abs_zero] using
      mul_nonneg hK (dist_nonneg (x := p i) (y := p j))
  have h := (binary_reconstruct p K R x y).2 (Set.mem_image_of_mem _ hq)
  simpa only [h0, q, sub_self, abs_zero, mul_zero] using h

theorem singleLink_le (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (x y : X) :
    singleLink p K R x y ≤ min R (K * dist (p x) (p y)) := by
  obtain ⟨q,hq,h⟩ := (binary_reconstruct p K R x y).1
  rw [← h]
  exact (bounded_reconstruct p hK hR x y).2 ⟨q, Binary.bounded hq hR, rfl⟩

theorem singleLink_lt_iff (p : X → A) (hK : 0 ≤ K) (ht : 0 < t) (htR : t ≤ R)
    (x y : X) :
    singleLink p K R x y < t ↔ ConnectedAt p K t x y := by
  rw [binary_connected p hK ht htR]
  constructor
  · intro h q hq he
    by_contra hne
    have hh : |q x - q y| - 2 * error p q K ≤ singleLink p K R x y :=
      (binary_reconstruct p K R x y).2 ⟨q,hq,rfl⟩
    rw [hq.jump (ht.le.trans htR) hne] at hh
    linarith only [h, he, hh]
  · intro h
    obtain ⟨q,hq,hv⟩ := (binary_reconstruct p K R x y).1
    dsimp only at hv
    by_cases hxy : q x = q y
    · rw [hxy,sub_self,abs_zero] at hv
      linarith only [ht,hv,error_nonneg p q hK]
    · have he := not_le.mp (mt (h q hq) hxy)
      rw [Binary.jump hq (ht.le.trans htR) hxy] at hv
      linarith only [he,hv]

theorem singleLink_self (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (x : X) :
    singleLink p K R x x = 0 := by
  have h := singleLink_le p hK hR x x
  rw [dist_self, mul_zero, min_eq_right hR] at h
  exact le_antisymm h (singleLink_nonneg p hK R x x)

omit [Fintype X] [Nonempty X] in
theorem singleLink_comm (p : X → A) (K R : ℝ) (x y : X) :
    singleLink p K R x y = singleLink p K R y x := by
  unfold singleLink
  have hf : (fun q : X → ℝ => |q x - q y| - 2 * error p q K) =
      (fun q : X → ℝ => |q y - q x| - 2 * error p q K) := by
    funext q
    rw [abs_sub_comm]
  rw [hf]

theorem singleLink_strong_triangle (p : X → A) (hK : 0 ≤ K) (hR : 0 ≤ R) (x y z : X) :
    singleLink p K R x z ≤ max (singleLink p K R x y) (singleLink p K R y z) := by
  by_contra! h
  let t := singleLink p K R x z
  have ht : 0 < t := lt_of_le_of_lt
    ((singleLink_nonneg p hK R x y).trans (le_max_left _ _)) h
  have htR : t ≤ R := (singleLink_le p hK hR x z).trans (min_le_left _ _)
  have hxy := (singleLink_lt_iff p hK ht htR x y).mp (lt_of_le_of_lt (le_max_left _ _) h)
  have hyz := (singleLink_lt_iff p hK ht htR y z).mp (lt_of_le_of_lt (le_max_right _ _) h)
  exact lt_irrefl t ((singleLink_lt_iff p hK ht htR x z).mpr (ReflTransGen.trans hxy hyz))

/-- Maximality in the pointwise order. Only the strong triangle inequality
and the pointwise upper bound on the competing function are required. -/
theorem singleLink_greatest (p : X → A) (hK : 0 ≤ K) (R : ℝ) (u : X → X → ℝ)
    (hle : ∀ x y, u x y ≤ min R (K * dist (p x) (p y)))
    (htri : ∀ x y z, u x z ≤ max (u x y) (u y z)) (x y : X) :
    u x y ≤ singleLink p K R x y := by
  by_contra! h
  let t := u x y
  have ht : 0 < t := lt_of_le_of_lt (singleLink_nonneg p hK R x y) h
  have htR : t ≤ R := (hle x y).trans (min_le_left _ _)
  have hc := (singleLink_lt_iff p hK ht htR x y).mp h
  have hchain : ∀ z, ConnectedAt p K t x z → u x z < t := by
    intro z hz
    induction hz with
    | refl =>
      have hxx := (hle x x).trans (min_le_right _ _)
      rw [dist_self, mul_zero] at hxx
      exact hxx.trans_lt ht
    | @tail i j _ e ih =>
      have hij := ((hle i j).trans (min_le_right _ _)).trans_lt e
      exact (htri x i j).trans_lt (max_lt ih hij)
  exact lt_irrefl t (hchain y hc)

namespace Three

/-- The same three real positions in two different orders. -/
def p : Fin 3 → ℝ := ![0,1,2]
def r : Fin 3 → ℝ := ![0,2,1]

/-- A unit-spaced alphabet with a center within one of every point. -/
theorem nonconstant_error (s : X → A) (c : X)
    (hsep : ∀ i j, i ≠ j → 1 ≤ dist (s i) (s j))
    (hcover : ∀ i, dist (s i) (s c) ≤ 1)
    {q : X → ℝ} (hq : Binary 2 q) (hn : ¬ ∀ i j, q i = q j) :
    error s q 1 = 1/2 := by
  apply le_antisymm
  · rw [error_le_iff s q zero_le_one, fits_iff s q zero_le_one]
    intro i j
    by_cases h : i = j
    · subst i
      norm_num
    · linarith only [bounded_diff (hq.bounded (by norm_num)) i j, hsep i j h]
  · have hne : ∃ i, q i ≠ q c := by
      by_contra! he
      exact hn (fun i j => (he i).trans (he j).symm)
    obtain ⟨i, hi⟩ := hne
    have h := pair_le s q zero_le_one i c
    rw [hq.jump (by norm_num) hi] at h
    linarith only [h, hcover i]

theorem two_nonconstant {q : Fin 3 → ℝ} (hq : Binary 2 q) (hn : ¬ ∀ i j, q i = q j) :
    error p q 1 = 1/2 ∧ error r q 1 = 1/2 := by
  constructor
  · apply nonconstant_error p 1 _ _ hq hn
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [p, Real.dist_eq] at hij ⊢
    · intro i
      fin_cases i <;> norm_num [p,Real.dist_eq]
  · apply nonconstant_error r 2 _ _ hq hn
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [r, Real.dist_eq] at hij ⊢
    · intro i
      rw [show r 2 = 1 by rfl]
      fin_cases i <;> norm_num [r,Real.dist_eq]

theorem same_binary (q : Fin 3 → ℝ) (hq : Binary 2 q) :
    error p q 1 = error r q 1 := by
  by_cases he : ∀ i j, q i = q j
  · have hz (s : Fin 3 → ℝ) : error s q 1 = 0 := by
      apply (error_eq_zero_iff s q zero_le_one).mpr
      intro i j
      rw [he i j, sub_self, abs_zero, one_mul]
      exact dist_nonneg
    rw [hz p, hz r]
  · exact (two_nonconstant hq he).1.trans (two_nonconstant hq he).2.symm

theorem different_ternary : Bounded 2 p ∧ error p p 1 = 0 ∧ error r p 1 = 1/2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [p]
  · apply (error_eq_zero_iff p p zero_le_one).mpr
    intro i j
    rw [one_mul, Real.dist_eq]
  · apply le_antisymm
    · rw [error_le_iff r p zero_le_one, fits_iff r p zero_le_one]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [p,r,Real.dist_eq]
    · have h := pair_le r p zero_le_one 0 2
      rw [show p 2 = 2 by rfl, show r 2 = 1 by rfl, show p 0 = 0 by rfl, show r 0 = 0 by rfl] at h
      norm_num [Real.dist_eq] at h
      linarith only [h]

end Three

end ShadeInfo.Lip
