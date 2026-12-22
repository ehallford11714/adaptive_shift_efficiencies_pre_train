import DynInterpolation
import Shading

/-!
# Deterministic optimal paths

Each approximate anchor coordinate is raised to the common cost if it
falls below it. The true anchor is zero at its own state, so this makes
that state a minimum of the fitted coordinate and prevents premature
identifications along the interpolating Alignment.segment.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Factor
open Finset ShadeInfo.Alignment ShadeInfo.Path Shading

variable {X A : Type*} [Fintype X] [Nonempty X] [MetricSpace A]

/-- Choose approximations attaining a common minimum at the anchor. -/
theorem fitted_min (p r : X → A) :
    ∃ g : X → X → ℝ, (∀ x y, dist (g x) (g y) ≤ dist (p x) (p y)) ∧
      (∀ x, dist (anchor r x) (g x) ≤ cost p r) ∧ ∀ x y, g y y ≤ g x y := by
  obtain ⟨f,hf,he⟩ := fit_anchors p r
  let c := cost p r
  have hc : 0 ≤ c := cost_nonneg p r
  have hx (x z : X) : |anchor r x z - f x z| ≤ c := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff hc).mp (he x) z
  refine ⟨fun x z => max c (f x z), ?_, ?_, ?_⟩
  · intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro z
    have h (a b : X) : max c (f a z) - max c (f b z) ≤ dist (p a) (p b) := by
      have hab := (dist_pi_le_iff dist_nonneg).mp (hf a b) z
      rw [Real.dist_eq] at hab
      rw [sub_le_iff_le_add, max_le_iff]
      exact ⟨(le_max_left _ _).trans (le_add_of_nonneg_left dist_nonneg),
        by linarith only [(abs_sub_le_iff.mp hab).1, le_max_right c (f b z)]⟩
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨h x y, by rw [dist_comm]; exact h y x⟩
  · intro x
    apply (dist_pi_le_iff hc).mpr
    intro z
    rw [Real.dist_eq]
    have h := abs_sub_le_iff.mp (hx x z)
    refine abs_sub_le_iff.mpr ⟨?_,?_⟩
    · linarith only [h.1, le_max_right c (f x z)]
    · apply sub_le_iff_le_add.mpr
      exact max_le (le_add_of_nonneg_right dist_nonneg) (sub_le_iff_le_add.mp h.2)
  · intro x y
    have hy := (abs_sub_le_iff.mp (hx y y)).2
    rw [anchor,dist_self,sub_zero] at hy
    exact (max_le le_rfl hy).trans (le_max_left _ _)

/- At every positive source coefficient, each nonzero source distance
appears as a positive separation in at least one coordinate. -/
omit [Fintype X] [Nonempty X] in
theorem block_separation (p : X → A) (f : X → X → ℝ) (hf : ∀ x y, f y y ≤ f x y)
    (x y : X) (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (h : s * anchor p x y + t * f x y = s * anchor p y y + t * f y y) : p x = p y := by
  rw [anchor,anchor,dist_self,mul_zero,zero_add] at h
  by_contra hne
  have hd := mul_pos hs (dist_pos.mpr hne)
  linarith only [h,hd,mul_le_mul_of_nonneg_left (hf x y) ht]

theorem aligned_blocks (p r : X → A) :
    ∃ P R : X → Chart X,
      Preserves p P ∧ Preserves r R ∧ movement P R = cost p r ∧
      (∀ s t : ℝ, 0 < s → 0 ≤ t → Refines (fun x => s • P x + t • R x) p) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 < t → Refines (fun x => s • P x + t • R x) r) := by
  obtain ⟨f,hf,he,hminf⟩ := fitted_min p r
  obtain ⟨g,hg,hd,hming⟩ := fitted_min r p
  let P : X → Chart X := fun x => (anchor p x,f x)
  let R : X → Chart X := fun x => (g x,anchor r x)
  have hp : Preserves p P := by
    intro x y
    change dist (anchor p x, f x) (anchor p y, f y) = _
    rw [Prod.dist_eq]
    exact (congrArg (fun a => max a (dist (f x) (f y))) (anchor_dist p x y)).trans
      (max_eq_left (hf x y))
  have hr : Preserves r R := by
    intro x y
    change dist (g x, anchor r x) (g y, anchor r y) = _
    rw [Prod.dist_eq]
    exact (congrArg (fun a => max (dist (g x) (g y)) a) (anchor_dist r x y)).trans
      (max_eq_right (hg x y))
  refine ⟨P,R,hp,hr,le_antisymm ?_ (movement_lower hp hr),?_,?_⟩
  · apply sup'_le
    intro x _
    change dist (anchor p x, f x) (g x, anchor r x) ≤ _
    rw [Prod.dist_eq]
    exact max_le (by simpa only [cost,max_comm] using hd x)
      (by rw [dist_comm]; exact he x)
  · intro s t hs ht x y hxy
    exact block_separation p g hming x y s t hs ht
      (congrArg (fun z : Chart X => z.1 y) hxy)
  · intro s t hs ht x y hxy
    apply block_separation r f hminf x y t s ht hs
    rw [add_comm (t * _),add_comm (t * _)]
    exact congrArg (fun z : Chart X => z.2 y) hxy


/- The endpoint clouds preserve exactly the original information. -/
omit [Nonempty X] in
theorem same_fibers {p : X → A} {P : X → Chart X} (hp : Preserves p P)
    (x y : X) : P x = P y ↔ p x = p y := by
  rw [← dist_eq_zero, hp x y, dist_eq_zero]

/-- With a deterministic endpoint, every intermediate reading may be
chosen to retain exactly the initial partition until the final update. -/
theorem deterministic_path (p r : X → A) (href : Refines p r) {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ → X → Chart X, Preserves p (u 0) ∧ Preserves r (u n) ∧
      (∀ t, Refines p (u t)) ∧
      ∀ t < n, Refines (u t) p ∧ Refines (u t) (u (t+1)) ∧
        cost (u t) (u (t+1)) = cost p r / n ∧
        movement (u t) (u (t+1)) = cost p r / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨P,R,hp,hr,hm,hleft,_⟩ := aligned_blocks p r
  let u := Alignment.segment P R n
  have h₀ : u 0 = P := by
    funext x
    simp only [u,Alignment.segment,Nat.cast_zero,zero_div,zero_smul,add_zero]
  have hₙ : u n = R := by
    funext x
    simp only [u,Alignment.segment,div_self hn'.ne',one_smul,add_sub_cancel]
  have hp' : Preserves p (u 0) := h₀.symm ▸ hp
  have hr' : Preserves r (u n) := hₙ.symm ▸ hr
  have hu (t : ℕ) : Refines p (u t) := by
    intro x y h
    unfold u Alignment.segment
    rw [(same_fibers hp x y).mpr h, (same_fibers hr x y).mpr (href x y h)]
  have hu' (t : ℕ) (ht : t < n) : Refines (u t) p := by
    have ht' : (t : ℝ) < n := by exact_mod_cast ht
    have hs : 0 < 1 - (t : ℝ) / n := sub_pos.mpr ((div_lt_one hn').mpr ht')
    have hrepr : u t = fun x => (1 - (t:ℝ) / n) • P x + ((t:ℝ) / n) • R x := by
      funext x
      unfold u Alignment.segment
      rw [sub_smul,one_smul,smul_sub,sub_add_eq_add_sub,add_sub_assoc]
    rw [hrepr]
    exact hleft _ _ hs (div_nonneg (Nat.cast_nonneg _) hn'.le)
  have hstep (t : ℕ) : movement (u t) (u (t+1)) ≤ cost p r / n := by
    apply sup'_le
    intro x _
    rw [← hm]
    exact (segment_step P R n t x).le.trans
      (div_le_div_of_nonneg_right (displacement_le P R x) hn'.le)
  have hb (t : ℕ) : cost (u t) (u (t+1)) ≤ cost p r / n :=
    (cost_le_movement _ _).trans (hstep t)
  have he : total cost u n = ∑ _t ∈ range n, cost p r / n := by
    apply le_antisymm (sum_le_sum (fun i _ => hb i))
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne',
      ← cost_preserved hp' hr']
    exact endpoint_cost_le_total _ _
  have hs := (sum_eq_sum_iff_of_le (s := range n) (fun i _ => hb i)).mp he
  refine ⟨u,hp',hr',hu,fun t ht => ?_⟩
  have h := hs t (mem_range.mpr ht)
  exact ⟨hu' t ht, fun x y hxy => hu (t+1) x y (hu' t ht x y hxy),
    h, le_antisymm (hstep t) (h.symm.le.trans (cost_le_movement _ _))⟩

theorem deterministic_iff (p r : X → A) {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∃ u : ℕ → X → Chart X, Preserves p (u 0) ∧ Preserves r (u n) ∧
      ∀ t < n, Refines (u t) (u (t+1)) ∧ movement (u t) (u (t+1)) ≤ b)
    ↔ Refines p r ∧ cost p r ≤ (n:ℝ) * b := by
  constructor
  · rintro ⟨u,hp,hr,h⟩
    refine ⟨?_,(per_step_iff p r hn b).mp ⟨u,hp,hr,fun t ht => (h t ht).2⟩⟩
    intro x y hxy
    have hh (i : ℕ) (hi : i ≤ n) : u i x = u i y := by
      induction i with
      | zero => exact (same_fibers hp x y).mpr hxy
      | succ i ih => exact (h i hi).1 x y (ih (Nat.le_of_succ_le hi))
    exact (same_fibers hr x y).mp (hh n le_rfl)
  · rintro ⟨href,hc⟩
    obtain ⟨u,hp,hr,_,h⟩ := deterministic_path p r href hn
    refine ⟨u,hp,hr,fun t ht => ⟨(h t ht).2.1,?_⟩⟩
    rw [(h t ht).2.2.2,div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn),mul_comm b]
    exact hc

end ShadeInfo.Factor
