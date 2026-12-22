import DynFrontier

/-!
# Weighted movement under a common separation requirement

Each distinct pair of occupied labels must receive a total displacement at
least 2b. The optimum depends only on the largest probability. The two
witnesses either move all labels by b or leave a heaviest label fixed.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.MassCost

open Finset
open scoped Classical

variable {A : Type*} {b : ℝ}

/-- Nonnegative displacement allowances satisfying the pairwise requirement. -/
def Feasible (b : ℝ) (r : A → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∀ i j, i ≠ j → 2*b ≤ r i + r j

/-- Leave m at rest and move every other occupied label by 2b. -/
def anchored (b : ℝ) (m i : A) : ℝ := if i = m then 0 else 2*b

theorem uniform_feasible (hb : 0 ≤ b) : Feasible b (fun _ : A => b) :=
  ⟨fun _ => hb, fun _ _ _ => (two_mul b).le⟩

theorem anchored_feasible (hb : 0 ≤ b) (m : A) : Feasible b (anchored b m) := by
  constructor
  · intro i
    unfold anchored
    split <;> linarith
  · intro i j h
    by_cases hi : i = m
    · subst i
      simp [anchored, h.symm]
    · rw [anchored, if_neg hi]
      unfold anchored
      split <;> linarith

variable [Fintype A] {w r : A → ℝ} {m : A}

/-- Mean displacement, weighted by occupied-label probabilities. -/
def meanCost (w r : A → ℝ) : ℝ := ∑ i, w i * r i

theorem uniform_cost (hs : ∑ i, w i = 1) (b : ℝ) :
    meanCost w (fun _ => b) = b := by
  rw [meanCost, ← sum_mul, hs, one_mul]

theorem anchored_cost (hs : ∑ i, w i = 1) (b : ℝ) (m : A) :
    meanCost w (anchored b m) = 2*b*(1-w m) := by
  calc
    meanCost w (anchored b m) =
        ∑ i, (w i * (2*b) - if i = m then w m * (2*b) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = m <;> simp [anchored,hi]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, hs]
      simp
      ring

/-- At any candidate pivot, the other labels pay at least its shortfall. -/
theorem pivot_lower (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hr : Feasible b r) (i : A) :
    (2*b - r i) + w i * (2*r i - 2*b) ≤ meanCost w r := by
  calc
    _ = ∑ j, (w j * (2*b-r i) + if j = i then w i * (2*r i-2*b) else 0) := by
      rw [sum_add_distrib, ← sum_mul, hs]
      simp
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl]
        exact le_of_eq (by ring)
      · rw [if_neg hj, add_zero]
        exact mul_le_mul_of_nonneg_left (by linarith only [hr.2 j i hj]) (hw j)

theorem mean_lower (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, w i ≤ w m) (hb : 0 ≤ b) (hr : Feasible b r) :
    min b (2*b*(1-w m)) ≤ meanCost w r := by
  by_cases hall : ∀ i, b ≤ r i
  · refine (min_le_left _ _).trans ?_
    rw [← uniform_cost hs b]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall i) (hw i)
  push_neg at hall
  obtain ⟨i,hi⟩ := hall
  refine le_trans ?_ (pivot_lower hw hs hr i)
  rcases le_total (2*w i) 1 with hl|hl
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hi.le)]
  · refine (min_le_right _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (hr.1 i),
      mul_nonneg hb (sub_nonneg.mpr (hm i))]

/-- The exact optimum on the complete set of distinct label pairs. -/
theorem mean_minimum (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, w i ≤ w m) (hb : 0 ≤ b) :
    IsLeast (meanCost w '' {r | Feasible b r}) (min b (2*b*(1-w m))) := by
  constructor
  · rcases le_total b (2*b*(1-w m)) with h|h
    · exact ⟨_, uniform_feasible hb, (uniform_cost hs b).trans (min_eq_left h).symm⟩
    · exact ⟨_, anchored_feasible hb m, (anchored_cost hs b m).trans (min_eq_right h).symm⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact mean_lower hw hs hm hb hr

variable {M : Type*} [PseudoMetricSpace M]

omit [Fintype A] in
theorem expansion_feasible (p q : A → M)
    (h : ∀ i j, i ≠ j → dist (p i) (p j) + 2*b ≤ dist (q i) (q j)) :
    Feasible b (fun i => dist (p i) (q i)) := by
  refine ⟨fun _ => dist_nonneg, ?_⟩
  intro i j hij
  have h₁ := dist_triangle (q i) (p i) (q j)
  rw [dist_comm (q i) (p i)] at h₁
  linarith only [h i j hij, h₁, dist_triangle (p i) (p j) (q j)]

/-- In a fixed common ambient space the same optimum is a lower bound. -/
theorem movement_lower (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, w i ≤ w m) (hb : 0 ≤ b) (p q : A → M)
    (h : ∀ i j, i ≠ j → dist (p i) (p j) + 2*b ≤ dist (q i) (q j)) :
    min b (2*b*(1-w m)) ≤ meanCost w (fun i => dist (p i) (q i)) :=
  mean_lower hw hs hm hb (expansion_feasible p q h)


open Frontier Lip Synthesis

variable {X : Type*} [Fintype X] [Nonempty X] [MetricSpace A]

omit [Fintype A] in
/-- Universal task improvement as an exact constraint on label budgets.
Surjectivity means that A consists only of occupied labels. -/
theorem budget_iff (p : X → A) (hp : Function.Surjective p) (hb : 0 ≤ b)
    (hr : ∀ i, 0 ≤ r i) :
    (∃ q, Allowed p r q ∧ ∀ f : X → ℝ,
      error q f 1 ≤ max (radius p f) (error p f 1 - b)) ↔ Feasible b r := by
  rw [universal_feasible_iff p hr hb]
  constructor
  · intro h
    refine ⟨hr, ?_⟩
    intro i j hij
    obtain ⟨x,rfl⟩ := hp i
    obtain ⟨y,rfl⟩ := hp j
    exact h x y hij
  · intro h x y hxy
    exact h.2 _ _ hxy

/-- An exact displacement for every state in each occupied fiber.
The same updated representation must achieve the frontier for all tasks. -/
def Realized (p : X → A) (b : ℝ) (r : A → ℝ) : Prop :=
  ∃ q : X → X → ℝ, Shading.Refines p q ∧
    (∀ x, dist (q x) (expand p 0 x) = r (p x)) ∧
    ∀ f : X → ℝ, error q f 1 ≤ max (radius p f) (error p f 1 - b)

omit [Fintype A] in
theorem realized_iff (p : X → A) (hp : Function.Surjective p) (hb : 0 ≤ b) :
    Realized p b r ↔ Feasible b r := by
  constructor
  · rintro ⟨q,hq,he,ht⟩
    have hr : ∀ i, 0 ≤ r i := by
      intro i
      obtain ⟨x,rfl⟩ := hp i
      rw [← he]
      exact dist_nonneg
    exact (budget_iff p hp hb hr).mp ⟨q,⟨hq,fun x => (he x).le⟩,ht⟩
  · intro h
    refine ⟨chart p r,chart_refines _ _,?_,(universal_iff p _ hb).mpr ?_⟩
    · intro x
      rw [expand,chart_motion,sub_zero,abs_of_nonneg (h.1 _)]
    · intro x y hne
      rw [chart_dist p h.1 hne]
      linarith only [h.2 _ _ hne]

/-- Exact minimum of the actual weighted motion of a universal update.
The weights are probabilities on labels rather than on individual states. -/
theorem universal_minimum (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hm : ∀ i, w i ≤ w m) (hb : 0 ≤ b) (p : X → A) (hp : Function.Surjective p) :
    IsLeast (meanCost w '' {r | Realized p b r}) (min b (2*b*(1-w m))) := by
  simp only [realized_iff p hp hb]
  exact mean_minimum hw hs hm hb

end ShadeInfo.MassCost
