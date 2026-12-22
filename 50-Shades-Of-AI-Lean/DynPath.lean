import InfoLipschitz

/-!
# Geometric change along a path of representations

A directed step measures the largest drop in optimal error over all scalar
tasks. The symmetric step cost also counts losses. Both depend on the
distances induced on the labelled states, so a rigid motion is free.
The extrinsic displacement of the state vectors always bounds this cost.
The stepwise optimum uses a different task after each update. The endpoint
optimum uses one fixed task on the whole path.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Path
open Finset Lip

variable {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]

/-- Maximum gain over unit-Lipschitz scalar prediction tasks. -/
def expansion (p r : X → A) : ℝ := deficit p r 1 1 / 2

/-- The cost of changing the error profile in either direction. -/
def cost (p r : X → A) : ℝ := max (expansion p r) (expansion r p)

/-- Maximum displacement in the specified common coordinate space. -/
def movement (p r : X → A) : ℝ :=
  univ.sup' univ_nonempty (fun x => dist (p x) (r x))

/-- Sum of any step costs over the first n updates. -/
def total (c : (X → A) → (X → A) → ℝ) (p : ℕ → X → A) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, c (p t) (p (t+1))

/-- Change on a particular state pair, measured in error units. -/
def pairGain (p r : X → A) (x y : X) : ℝ :=
  (dist (r x) (r y) - dist (p x) (p y)) / 2

theorem expansion_le_iff (p r : X → A) (b : ℝ) :
    expansion p r ≤ b ↔ ∀ x y, pairGain p r x y ≤ b := by
  unfold expansion pairGain
  simp only [div_le_iff₀ (show (0:ℝ) < 2 by norm_num), deficit_le_iff, one_mul]

theorem pairGain_le (p r : X → A) (x y : X) :
    pairGain p r x y ≤ expansion p r :=
  (expansion_le_iff p r _).mp le_rfl x y

theorem expansion_nonneg (p r : X → A) : 0 ≤ expansion p r := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa only [pairGain, dist_self, sub_zero, zero_div] using pairGain_le p r x x

theorem pair_witness (p r : X → A) : ∃ x y, pairGain p r x y = expansion p r := by
  obtain ⟨⟨x,y⟩,_,he⟩ := exists_mem_eq_sup' (univ_nonempty (α := X × X))
    (fun xy => (1:ℝ) * dist (r xy.1) (r xy.2) - 1 * dist (p xy.1) (p xy.2))
  change deficit p r 1 1 = 1 * dist (r x) (r y) - 1 * dist (p x) (p y) at he
  exact ⟨x,y,by simp only [expansion,pairGain,he,one_mul]⟩

theorem fixed_task_bound (p r : X → A) (q : X → ℝ) :
    error p q 1 - error r q 1 ≤ expansion p r :=
  error_gap_le p r zero_le_one zero_le_one q

theorem fixed_task_max (p r : X → A) :
    IsGreatest (Set.range fun q => error p q 1 - error r q 1) (expansion p r) :=
  profile_gap_max p r zero_le_one zero_le_one

theorem cost_max (p r : X → A) :
    IsGreatest (Set.range fun q => |error p q 1 - error r q 1|) (cost p r) :=
  profile_abs_max p r zero_le_one zero_le_one

theorem cost_le_iff (p r : X → A) (b : ℝ) :
    cost p r ≤ b ↔ ∀ x y, |dist (r x) (r y) - dist (p x) (p y)| ≤ 2 * b := by
  rw [cost, max_le_iff, expansion_le_iff, expansion_le_iff]
  simp only [pairGain, div_le_iff₀ (show (0:ℝ) < 2 by norm_num), abs_sub_le_iff,
    mul_comm b (2:ℝ)]
  exact ⟨fun h x y => ⟨h.1 x y, h.2 x y⟩, fun h =>
    ⟨fun x y => (h x y).1, fun x y => (h x y).2⟩⟩

theorem cost_nonneg (p r : X → A) : 0 ≤ cost p r :=
  (expansion_nonneg p r).trans (le_max_left _ _)

theorem cost_zero_iff (p r : X → A) :
    cost p r = 0 ↔ ∀ x y, dist (p x) (p y) = dist (r x) (r y) := by
  rw [le_antisymm_iff, and_iff_left (cost_nonneg p r), cost_le_iff]
  simp only [mul_zero, abs_nonpos_iff, sub_eq_zero]
  exact ⟨fun h x y => (h x y).symm, fun h x y => (h x y).symm⟩

theorem cost_triangle (p r s : X → A) : cost p s ≤ cost p r + cost r s := by
  apply (cost_le_iff p s _).mpr
  intro x y
  have h := (cost_le_iff p r _).mp le_rfl x y
  have g := (cost_le_iff r s _).mp le_rfl x y
  exact (abs_sub_le (dist (s x) (s y)) (dist (r x) (r y)) (dist (p x) (p y))).trans
    (by linarith only [h,g])

theorem displacement_le (p r : X → A) (x : X) :
    dist (p x) (r x) ≤ movement p r :=
  le_sup' (fun i => dist (p i) (r i)) (mem_univ x)

theorem cost_le_movement (p r : X → A) : cost p r ≤ movement p r := by
  apply (cost_le_iff p r _).mpr
  intro x y
  have h₁ := displacement_le p r x
  have h₂ := displacement_le p r y
  apply abs_sub_le_iff.mpr
  constructor
  · have hx := dist_triangle (r x) (p x) (r y)
    rw [dist_comm (r x) (p x)] at hx
    linarith only [h₁,h₂,hx,dist_triangle (p x) (p y) (r y)]
  · have hy := dist_triangle (r x) (r y) (p y)
    rw [dist_comm (r y) (p y)] at hy
    linarith only [h₁,h₂,hy,dist_triangle (p x) (r x) (p y)]

omit [Fintype X] [Nonempty X] in
theorem sum_pairGain (p : ℕ → X → A) (n : ℕ) (x y : X) :
    (∑ t ∈ range n, pairGain (p t) (p (t+1)) x y) = pairGain (p 0) (p n) x y := by
  unfold pairGain
  rw [← sum_div, sum_range_sub (fun i => dist (p i x) (p i y))]

theorem endpoint_le_total (p : ℕ → X → A) (n : ℕ) :
    expansion (p 0) (p n) ≤ total expansion p n := by
  apply (expansion_le_iff _ _ _).mpr
  intro x y
  rw [← sum_pairGain]
  exact sum_le_sum (fun t _ => pairGain_le (p t) (p (t+1)) x y)

theorem expansion_le_cost (p : ℕ → X → A) (n : ℕ) :
    total expansion p n ≤ total cost p n :=
  sum_le_sum (fun _ _ => le_max_left _ _)

theorem total_cost_le_movement (p : ℕ → X → A) (n : ℕ) :
    total cost p n ≤ total movement p n :=
  sum_le_sum (fun _ _ => cost_le_movement _ _)

theorem endpoint_cost_le_total (p : ℕ → X → A) (n : ℕ) :
    cost (p 0) (p n) ≤ total cost p n := by
  induction n with
  | zero =>
    have h := (cost_zero_iff (p 0) (p 0)).mpr (fun _ _ => rfl)
    simp only [h,total,range_zero,sum_empty,le_refl]
  | succ n ih =>
    unfold total at ih ⊢
    rw [sum_range_succ]
    exact (cost_triangle (p 0) (p n) (p (n+1))).trans (add_le_add_right ih _)

theorem path_bound (p : ℕ → X → A) (n : ℕ) (q : X → ℝ) :
    |error (p 0) q 1 - error (p n) q 1| ≤ total cost p n :=
  ((cost_max _ _).2 (Set.mem_range_self q)).trans (endpoint_cost_le_total p n)

theorem movement_bound (p : ℕ → X → A) (n : ℕ) (q : X → ℝ) :
    |error (p 0) q 1 - error (p n) q 1| ≤ total movement p n :=
  (path_bound p n q).trans (total_cost_le_movement p n)

/-- A fixed pair witnesses the endpoint gain exactly when no local expansion
is lost through changes of the optimizing pair. -/
theorem common_pair_iff (p : ℕ → X → A) (n : ℕ) :
    expansion (p 0) (p n) = total expansion p n ↔
      ∃ x y, ∀ t < n, pairGain (p t) (p (t+1)) x y = expansion (p t) (p (t+1)) := by
  constructor
  · intro h
    obtain ⟨x,y,hxy⟩ := pair_witness (p 0) (p n)
    have he := (sum_pairGain p n x y).trans (hxy.trans h)
    refine ⟨x,y,?_⟩
    exact fun t ht => (sum_eq_sum_iff_of_le
      (s := range n) (fun i _ => pairGain_le (p i) (p (i+1)) x y)).mp he t (mem_range.mpr ht)
  · rintro ⟨x,y,h⟩
    apply le_antisymm (endpoint_le_total p n)
    have he : (∑ t ∈ range n, pairGain (p t) (p (t+1)) x y) = total expansion p n :=
      sum_congr rfl (fun t ht => h t (mem_range.mp ht))
    rw [← he, sum_pairGain]
    exact pairGain_le _ _ _ _

theorem common_task_iff (p : ℕ → X → A) (n : ℕ) :
    expansion (p 0) (p n) = total expansion p n ↔
      ∃ q, ∀ t < n, error (p t) q 1 - error (p (t+1)) q 1 =
        expansion (p t) (p (t+1)) := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := (fixed_task_max (p 0) (p n)).1
    have he := (sum_range_sub' (fun t => error (p t) q 1) n).trans (hq.trans h)
    refine ⟨q,fun t ht => ?_⟩
    exact (sum_eq_sum_iff_of_le (s := range n)
      (fun i _ => fixed_task_bound (p i) (p (i+1)) q)).mp he t (mem_range.mpr ht)
  · rintro ⟨q,h⟩
    apply le_antisymm (endpoint_le_total p n)
    have he : (∑ t ∈ range n, (error (p t) q 1 - error (p (t+1)) q 1)) =
        total expansion p n := sum_congr rfl (fun t ht => h t (mem_range.mp ht))
    rw [← he, sum_range_sub' (fun t => error (p t) q 1)]
    exact fixed_task_bound _ _ _

/-- A different task can be used to diagnose each local increase in access. -/
theorem varying_task_max (p : ℕ → X → A) (n : ℕ) :
    IsGreatest (Set.range fun q : ℕ → X → ℝ =>
      ∑ t ∈ range n, (error (p t) (q t) 1 - error (p (t+1)) (q t) 1))
      (total expansion p n) := by
  constructor
  · have h (t : ℕ) := (fixed_task_max (p t) (p (t+1))).1
    refine ⟨fun t => Classical.choose (h t), ?_⟩
    exact sum_congr rfl (fun t _ => Classical.choose_spec (h t))
  · rintro _ ⟨q,rfl⟩
    exact sum_le_sum (fun t _ => fixed_task_bound _ _ (q t))

theorem varying_task_abs_max (p : ℕ → X → A) (n : ℕ) :
    IsGreatest (Set.range fun q : ℕ → X → ℝ =>
      ∑ t ∈ range n, |error (p t) (q t) 1 - error (p (t+1)) (q t) 1|)
      (total cost p n) := by
  constructor
  · have h (t : ℕ) := (cost_max (p t) (p (t+1))).1
    refine ⟨fun t => Classical.choose (h t), ?_⟩
    exact sum_congr rfl (fun t _ => Classical.choose_spec (h t))
  · rintro _ ⟨q,rfl⟩
    exact sum_le_sum (fun t _ => (cost_max _ _).2 (Set.mem_range_self (q t)))

end ShadeInfo.Path
