import InfoSynthesis

/-!
# Optimal expansion of a deterministic reading under movement constraints

The initial chart encodes each observed value by distances to every labeled
state. It is isometric in the finite supremum norm. A single deterministic
movement of that chart optimizes every scalar unit-Lipschitz task at once,
including when movement allowances vary by observed value.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Frontier
open scoped Classical
open ShadeInfo.Lip ShadeInfo.Synthesis
variable {X A B : Type*} [MetricSpace A] [PseudoMetricSpace B]

/-- Move the distance coordinates of each state in prescribed directions.
Coordinates indexed by a member of the state's own fiber move down, all
others move up. Allowances are functions on readings, never on hidden labels. -/
def chart (p : X → A) (a : A → ℝ) (x z : X) : ℝ :=
  if p x = p z then -a (p x) else dist (p x) (p z) + a (p x)

theorem chart_refines (p : X → A) (a : A → ℝ) : Shading.Refines p (chart p a) := by
  intro x y h
  funext z
  simp only [chart,h]

theorem chart_bounds (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u) (x z : X) :
    dist (p x) (p z) - a (p x) ≤ chart p a x z ∧
    chart p a x z ≤ dist (p x) (p z) + a (p x) := by
  by_cases h : p x = p z
  · simp only [chart, if_pos h, h, dist_self, if_true]
    constructor <;> linarith only [ha (p z)]
  · simp only [chart, if_neg h]
    constructor <;> linarith only [ha (p x)]

variable [Fintype X]

/-- The common chart measures each individual's displacement exactly. -/
theorem chart_motion (p : X → A) (a c : A → ℝ) (x : X) :
    dist (chart p a x) (chart p c x) = |a (p x) - c (p x)| := by
  have h (z : X) : dist (chart p a x z) (chart p c x z) = |a (p x) - c (p x)| := by
    rw [Real.dist_eq]
    by_cases hz : p x = p z
    · simp only [chart, if_pos hz, neg_sub_neg, abs_sub_comm (c (p x))]
    · simp only [chart, if_neg hz, add_sub_add_left_eq_sub]
  apply le_antisymm
  · exact (dist_pi_le_iff (abs_nonneg _)).mpr (fun z => (h z).le)
  · exact (h x).ge.trans (dist_le_pi_dist _ _ x)

theorem chart_dist (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u) {x y : X}
    (hne : p x ≠ p y) :
    dist (chart p a x) (chart p a y) = dist (p x) (p y) + a (p x) + a (p y) := by
  have hd : 0 ≤ dist (p x) (p y) + a (p x) + a (p y) :=
    add_nonneg (add_nonneg dist_nonneg (ha _)) (ha _)
  apply le_antisymm
  · refine (dist_pi_le_iff hd).mpr ?_
    intro z
    have hi := chart_bounds p ha x z
    have hj := chart_bounds p ha y z
    have h₁ := dist_triangle (p x) (p y) (p z)
    have h₂ := dist_triangle (p y) (p x) (p z)
    rw [dist_comm (p y) (p x)] at h₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,h₁,h₂]
  · have h := dist_le_pi_dist (chart p a x) (chart p a y) y
    simp only [Real.dist_eq,chart,if_neg hne,if_true,sub_neg_eq_add,abs_of_nonneg hd] at h
    exact h

theorem chart_isometry (p : X → A) (x y : X) :
    dist (chart p (fun _ => 0) x) (chart p (fun _ => 0) y) = dist (p x) (p y) := by
  by_cases h : p x = p y
  · rw [chart_refines p (fun _ => 0) x y h, h, dist_self, dist_self]
  · simpa only [add_zero] using chart_dist p (a := fun _ => 0) (fun _ => le_rfl) h

theorem chart_preserves (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u) :
    Shading.Refines (chart p a) p := by
  intro x y h
  by_contra hne
  have hdist := chart_dist p ha hne
  rw [h,dist_self] at hdist
  linarith only [hdist,dist_pos.mpr hne,ha (p x),ha (p y)]

/-- An allowance per reading may be spent independently, subject to
determinism of the updated representation. -/
def Allowed (p : X → A) (a : A → ℝ) (r : X → X → ℝ) : Prop :=
  Shading.Refines p r ∧ ∀ x, dist (r x) (chart p (fun _ => 0) x) ≤ a (p x)

theorem chart_allowed (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u) :
    Allowed p a (chart p a) := by
  refine ⟨chart_refines _ _, fun x => ?_⟩
  rw [chart_motion,sub_zero,abs_of_nonneg (ha _)]

theorem allowed_dist {p : X → A} {a : A → ℝ} {r : X → X → ℝ}
    (hr : Allowed p a r) (x y : X) :
    dist (r x) (r y) ≤ dist (p x) (p y) + a (p x) + a (p y) := by
  let v := chart p (fun _ => 0)
  have h := dist_triangle4 (r x) (v x) (v y) (r y)
  dsimp only [v] at h
  rw [chart_isometry,dist_comm (chart p (fun _ => 0) y) (r y)] at h
  linarith only [h,hr.2 x,hr.2 y]

variable [Nonempty X]

/-- This bound also covers competitors in a different metric space.
All that matters is preservation of the old identifications and the
upper bound on each new distance. -/
theorem chart_best (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u)
    (r : X → B) (href : Shading.Refines p r)
    (hd : ∀ x y, dist (r x) (r y) ≤ dist (p x) (p y) + a (p x) + a (p y))
    (q : X → ℝ) : error (chart p a) q 1 ≤ error r q 1 := by
  suffices h : ∀ u : X → ℝ, error (chart p a) u 1 ≤ error r u 1 + 0 by
    simpa only [add_zero] using h q
  apply (profile_le_iff _ _ zero_le_one zero_le_one).mpr
  intro x y
  simp only [one_mul, mul_zero, sub_nonpos]
  by_cases h : p x = p y
  · rw [href x y h, dist_self]
    exact dist_nonneg
  · rw [chart_dist p ha h]
    exact hd x y

theorem chart_test (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u)
    (q : X → ℝ) (ε : ℝ) :
    error (chart p a) q 1 ≤ ε ↔ radius p q ≤ ε ∧
      ∀ x y, p x ≠ p y →
        |q x - q y| - dist (p x) (p y) - 2 * ε ≤ a (p x) + a (p y) := by
  rw [error_le_iff _ _ zero_le_one, fits_iff _ _ zero_le_one, radius_le_iff]
  simp only [one_mul]
  constructor
  · intro h
    constructor
    · intro x y he
      simpa only [chart_refines p a x y he,dist_self,sub_zero] using h x y
    · intro x y hn
      have hxy := h x y
      rw [chart_dist p ha hn] at hxy
      linarith only [hxy]
  · rintro ⟨hs,hd⟩ x y
    by_cases h : p x = p y
    · rw [chart_refines p a x y h,dist_self,sub_zero]
      exact hs x y h
    · rw [chart_dist p ha h]
      linarith only [hd x y h]

/-- A whole collection of tasks with task-dependent tolerances may be
solved by one common deterministic update if and only if its pairwise
movement constraints hold simultaneously. The index set can be infinite. -/
theorem simultaneous_iff {I : Type*} (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u)
    (q : I → X → ℝ) (ε : I → ℝ) :
    (∃ r, Allowed p a r ∧ ∀ i, error r (q i) 1 ≤ ε i) ↔
    ∀ i, radius p (q i) ≤ ε i ∧ ∀ x y, p x ≠ p y →
      |q i x - q i y| - dist (p x) (p y) - 2 * ε i ≤ a (p x) + a (p y) := by
  constructor
  · rintro ⟨r,hr,hq⟩ i
    exact (chart_test p ha _ _).mp ((chart_best p ha r hr.1 (allowed_dist hr) _).trans (hq i))
  · intro h
    exact ⟨_,chart_allowed p ha,fun i => (chart_test p ha _ _).mpr (h i)⟩

/-- Task-independent, uniform expansion by budget b in the common chart. -/
def expand (p : X → A) (b : ℝ) := chart p (fun _ => b)

theorem uniform_frontier (p : X → A) {b : ℝ} (hb : 0 ≤ b) (q : X → ℝ) :
    error (expand p b) q 1 = max (radius p q) (error p q 1 - b) := by
  have hf (ε : ℝ) : error (expand p b) q 1 ≤ ε ↔
      max (radius p q) (error p q 1 - b) ≤ ε := by
    rw [expand,chart_test p (fun _ => hb),max_le_iff,sub_le_iff_le_add,
      error_le_iff p _ zero_le_one,fits_iff p _ zero_le_one]
    simp only [one_mul]
    constructor
    · rintro ⟨hs,hd⟩
      refine ⟨hs,fun x y => ?_⟩
      by_cases he : p x = p y
      · have h := (radius_le_iff p q).mp hs x y he
        rw [he,dist_self,sub_zero]
        linarith only [h,hb]
      · linarith only [hd x y he]
    · rintro ⟨hs,hd⟩
      refine ⟨hs,fun x y _ => ?_⟩
      linarith only [hd x y]
  exact le_antisymm ((hf _).mpr le_rfl) ((hf _).mp le_rfl)

theorem uniform_lower (p : X → A) {b : ℝ} (hb : 0 ≤ b)
    (r : X → B) (href : Shading.Refines p r)
    (hd : ∀ x y, dist (r x) (r y) ≤ dist (p x) (p y) + 2 * b)
    (q : X → ℝ) : max (radius p q) (error p q 1 - b) ≤ error r q 1 := by
  rw [← uniform_frontier p hb q]
  exact chart_best p (fun _ => hb) r href (fun x y => by linarith only [hd x y]) q

theorem uniform_feasible_iff {I : Type*} (p : X → A) {b : ℝ} (hb : 0 ≤ b)
    (q : I → X → ℝ) (ε : I → ℝ) :
    (∃ r, Allowed p (fun _ => b) r ∧ ∀ i, error r (q i) 1 ≤ ε i) ↔
      ∀ i, radius p (q i) ≤ ε i ∧ error p (q i) 1 - ε i ≤ b := by
  constructor
  · rintro ⟨r,hr,hq⟩ i
    have hi : error (expand p b) (q i) 1 ≤ ε i :=
      (chart_best p (fun _ => hb) r hr.1 (allowed_dist hr) _).trans (hq i)
    rw [uniform_frontier p hb, max_le_iff] at hi
    exact ⟨hi.1,by linarith only [hi.2]⟩
  · intro h
    refine ⟨expand p b,chart_allowed p (fun _ => hb),fun i => ?_⟩
    rw [uniform_frontier p hb,max_le_iff]
    exact ⟨(h i).1,by linarith only [(h i).2]⟩

theorem expand_semigroup (p : X → A) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (q : X → ℝ) :
    error (expand p t) q 1 = max (radius p q) (error (expand p s) q 1 - (t-s)) := by
  rw [uniform_frontier p (hs.trans hst),uniform_frontier p hs]
  by_cases h : radius p q ≤ error p q 1 - s
  · rw [max_eq_right h,show error p q 1 - s - (t-s) = error p q 1 - t by ring]
  · have h₁ : error p q 1 - t ≤ radius p q := by linarith
    have h₂ : radius p q - (t-s) ≤ radius p q := by linarith
    rw [max_eq_left (le_of_not_ge h), max_eq_left h₁, max_eq_left h₂]

/-- Exact metric requirement to attain or beat the uniform frontier on
every real-valued task. The competitor may even distinguish old ties. -/
theorem universal_iff (p : X → A) (r : X → B) {b : ℝ} (hb : 0 ≤ b) :
    (∀ q : X → ℝ, error r q 1 ≤ max (radius p q) (error p q 1 - b)) ↔
    ∀ x y, p x ≠ p y → dist (p x) (p y) + 2 * b ≤ dist (r x) (r y) := by
  have h := profile_le_iff (η := 0) r (expand p b) zero_le_one zero_le_one
  simp only [add_zero,one_mul,mul_zero,sub_nonpos,uniform_frontier p hb] at h
  rw [h]
  constructor
  · intro ht x y hn
    have hxy := ht x y
    rw [expand,chart_dist p (fun _ => hb) hn] at hxy
    linarith only [hxy]
  · intro ht x y
    by_cases he : p x = p y
    · rw [expand,chart_refines p _ x y he,dist_self]
      exact dist_nonneg
    · rw [expand,chart_dist p (fun _ => hb) he]
      linarith only [ht x y he]

/-- Every pair of distinct observed labels demands a combined motion
of at least twice the desired uniform gain. -/
theorem universal_movement (p : X → A) (r : X → X → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ q : X → ℝ, error r q 1 ≤ max (radius p q) (error p q 1 - b))
    (x y : X) (hne : p x ≠ p y) :
    2 * b ≤ dist (r x) (expand p 0 x) + dist (r y) (expand p 0 y) := by
  have h := dist_triangle4 (r x) (expand p 0 x) (expand p 0 y) (r y)
  rw [dist_comm (expand p 0 y) (r y),expand,chart_isometry] at h
  unfold expand
  linarith only [h,(universal_iff p r hb).mp ht x y hne]

/-- Thus the pairwise movement constraints are also sufficient for the
universal target, even though the set of tasks is infinite. -/
theorem universal_feasible_iff (p : X → A) {a : A → ℝ} (ha : ∀ u, 0 ≤ a u)
    {b : ℝ} (hb : 0 ≤ b) :
    (∃ r, Allowed p a r ∧ ∀ q : X → ℝ,
      error r q 1 ≤ max (radius p q) (error p q 1 - b)) ↔
    ∀ x y, p x ≠ p y → 2 * b ≤ a (p x) + a (p y) := by
  constructor
  · rintro ⟨r,hr,ht⟩ x y hn
    exact (universal_movement p r hb ht x y hn).trans (add_le_add (hr.2 x) (hr.2 y))
  · intro h
    refine ⟨chart p a, chart_allowed p ha,(universal_iff p _ hb).mpr ?_⟩
    intro x y hn
    rw [chart_dist p ha hn]
    linarith only [h x y hn]

end ShadeInfo.Frontier
