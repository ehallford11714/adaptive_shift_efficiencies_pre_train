import DynPath

/-!
# Optimal simultaneous embeddings and interpolating paths

The symmetric profile cost equals the least worst displacement when the
two endpoint clouds may be embedded isometrically in a common space.
The finite supremum norm on two copies of the state set suffices. The
embeddings use the full pair of endpoint clouds when choosing coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Alignment
open Finset ShadeInfo.Lip ShadeInfo.Path

variable {X A B : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A] [PseudoMetricSpace B]

/-- Pairwise preservation on the labelled source. -/
def Preserves (p : X → A) (P : X → B) : Prop :=
  ∀ x y, dist (P x) (P y) = dist (p x) (p y)

theorem cost_preserved {p r : X → A} {P R : X → B}
    (hp : Preserves p P) (hr : Preserves r R) : cost P R = cost p r := by
  apply le_antisymm
  · apply (cost_le_iff _ _ _).mpr
    intro x y
    rw [hp x y,hr x y]
    exact (cost_le_iff _ _ _).mp le_rfl x y
  · apply (cost_le_iff _ _ _).mpr
    intro x y
    rw [← hp x y,← hr x y]
    exact (cost_le_iff _ _ _).mp le_rfl x y

/-- Any common ambient space must pay the intrinsic cost. -/
theorem movement_lower {p r : X → A} {P R : X → B}
    (hp : Preserves p P) (hr : Preserves r R) : cost p r ≤ movement P R :=
  (cost_preserved hp hr).symm.le.trans (cost_le_movement _ _)

abbrev Chart (X : Type*) := (X → ℝ) × (X → ℝ)

/-- Anchor distances embed a finite cloud isometrically. -/
def anchor (p : X → A) (x y : X) : ℝ := dist (p x) (p y)

omit [Nonempty X] in
theorem anchor_dist (p : X → A) (x y : X) :
    dist (anchor p x) (anchor p y) = dist (p x) (p y) := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro z
    rw [Real.dist_eq]
    exact abs_dist_sub_le _ _ _
  · have h := dist_le_pi_dist (anchor p x) (anchor p y) y
    simp only [Real.dist_eq,anchor,dist_self,sub_zero,abs_of_nonneg dist_nonneg] at h
    exact h

/-- Fit the whole target anchor chart using scalar unit-slope coordinates. -/
theorem fit_anchors (p r : X → A) :
    ∃ f : X → X → ℝ, (∀ x y, dist (f x) (f y) ≤ dist (p x) (p y)) ∧
      ∀ x, dist (anchor r x) (f x) ≤ cost p r := by
  have h (z : X) : Fits p (probe r 1 z) 1 (cost p r) := by
    apply (error_le_iff _ _ zero_le_one).mp
    have ht := fixed_task_bound p r (probe r 1 z)
    rw [probe_exact _ zero_le_one,sub_zero] at ht
    exact ht.trans (le_max_left _ _)
  let g := fun z => Classical.choose (h z)
  have hg (z : X) : IsDecoder 1 (g z) ∧
      ∀ x, |probe r 1 z x - g z (p x)| ≤ cost p r := Classical.choose_spec (h z)
  refine ⟨fun x z => g z (p x), ?_, ?_⟩
  · intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro z
    simpa only [Real.dist_eq, one_mul] using (hg z).1 (p x) (p y)
  · intro x
    apply (dist_pi_le_iff (cost_nonneg _ _)).mpr
    intro z
    simpa only [Real.dist_eq,anchor,probe,one_mul] using (hg z).2 x

theorem optimal_alignment (p r : X → A) :
    ∃ P R : X → Chart X,
      Preserves p P ∧ Preserves r R ∧ movement P R = cost p r := by
  obtain ⟨f,hf,he⟩ := fit_anchors p r
  obtain ⟨g,hg,hd⟩ := fit_anchors r p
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
  refine ⟨P,R,hp,hr,le_antisymm ?_ (movement_lower hp hr)⟩
  apply sup'_le
  intro x _
  change dist (anchor p x, f x) (g x, anchor r x) ≤ _
  rw [Prod.dist_eq]
  exact max_le (by simpa only [cost,max_comm] using hd x)
    (by rw [dist_comm]; exact he x)

theorem least_movement (p r : X → A) :
    IsLeast {b : ℝ | ∃ P R : X → Chart X, Preserves p P ∧ Preserves r R ∧ movement P R = b}
      (cost p r) := by
  refine ⟨optimal_alignment p r,?_⟩
  rintro _ ⟨P,R,hp,hr,rfl⟩
  exact movement_lower hp hr

/-- The straight segment is taken after aligning the endpoint coordinates. -/
def segment (P R : X → Chart X) (n t : ℕ) (x : X) : Chart X :=
  P x + ((t : ℝ) / n) • (R x - P x)

omit [Nonempty X] in
theorem segment_step (P R : X → Chart X) (n t : ℕ) (x : X) :
    dist (segment P R n t x) (segment P R n (t+1) x) = dist (P x) (R x) / n := by
  unfold segment
  rw [dist_comm,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Nat.cast_add,Nat.cast_one,
    add_div,add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    ← dist_eq_norm,dist_comm (R x) (P x)]
  ring

theorem interpolation (p r : X → A) {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ → X → Chart X,
      Preserves p (u 0) ∧ Preserves r (u n) ∧
      ∀ t < n, cost (u t) (u (t+1)) = cost p r / n ∧
        movement (u t) (u (t+1)) = cost p r / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨P,R,hp,hr,hm⟩ := optimal_alignment p r
  let u := segment P R n
  have h₀ : u 0 = P := by
    funext x
    simp only [u,segment,Nat.cast_zero,zero_div,zero_smul,add_zero]
  have hₙ : u n = R := by
    funext x
    simp only [u,segment,div_self hn'.ne',one_smul,add_sub_cancel]
  have hp' : Preserves p (u 0) := h₀.symm ▸ hp
  have hr' : Preserves r (u n) := hₙ.symm ▸ hr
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
  refine ⟨u,hp',hr',fun t ht => ?_⟩
  have h := hs t (mem_range.mpr ht)
  exact ⟨h, le_antisymm (hstep t) (h.symm.le.trans (cost_le_movement _ _))⟩

/-- A per-update movement cap is feasible precisely at the endpoint threshold,
when the endpoint embeddings and all intermediate geometries are free. -/
theorem per_step_iff (p r : X → A) {n : ℕ} (hn : 0 < n) (b : ℝ) :
    (∃ u : ℕ → X → Chart X,
      Preserves p (u 0) ∧ Preserves r (u n) ∧
      ∀ t < n, movement (u t) (u (t+1)) ≤ b) ↔ cost p r ≤ (n:ℝ) * b := by
  constructor
  · rintro ⟨u,hp,hr,h⟩
    have hsum : total movement u n ≤ ∑ _i ∈ range n, b :=
      sum_le_sum (fun i hi => h i (mem_range.mp hi))
    rw [sum_const,card_range,nsmul_eq_mul] at hsum
    rw [← cost_preserved hp hr]
    exact (endpoint_cost_le_total u n).trans ((total_cost_le_movement u n).trans hsum)
  · intro hc
    obtain ⟨u,hp,hr,h⟩ := interpolation p r hn
    refine ⟨u,hp,hr,fun t ht => ?_⟩
    rw [(h t ht).2, div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn),mul_comm b]
    exact hc

end ShadeInfo.Alignment
