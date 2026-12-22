import DynPath

/-!
# Exact cost for serial bounded writes

One operation addresses a single coordinate, at a cost of one, and can change
it by any amount of magnitude at most δ. Reading the target, choosing the
coordinate, and computing the new scalar all lie outside this cost model.
The state and the target are real vectors indexed by the same finite set.

For an explicitly stored table of feature vectors, a single write moves at
most one row. A bound on the change of every pairwise distance therefore
costs just δ per write. The half-distance formula in DynPath makes the
corresponding bound on uniform prediction error δ/2 per write.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Write
open Finset

variable {I : Type*} {δ : ℝ} {u v w : I → ℝ} {n : ℕ}

/-- One serial bounded write. A write may leave its addressed value unchanged. -/
def Step (δ : ℝ) (u v : I → ℝ) : Prop :=
  ∃ i, |u i - v i| ≤ δ ∧ ∀ j, j ≠ i → u j = v j

/-- A legal finite program with exactly the specified number of writes. -/
inductive Run (δ : ℝ) : (I → ℝ) → (I → ℝ) → ℕ → Prop
  | done (u) : Run δ u u 0
  | cons {u v w n} : Step δ u v → Run δ v w n → Run δ u w (n + 1)

def scalar (δ a b : ℝ) : ℕ := ⌈|a - b| / δ⌉₊

theorem scalar_le_iff (hδ : 0 < δ) (a b : ℝ) (k : ℕ) :
    scalar δ a b ≤ k ↔ |a-b| ≤ k * δ := by
  rw [scalar, Nat.ceil_le, div_le_iff₀ hδ]

theorem scalar_bound (hδ : 0 < δ) (a b : ℝ) :
    |a-b| ≤ scalar δ a b * δ :=
  (scalar_le_iff hδ a b _).mp le_rfl

theorem scalar_triangle (hδ : 0 < δ) (a b c : ℝ) :
    scalar δ a c ≤ scalar δ a b + scalar δ b c := by
  rw [scalar_le_iff hδ, Nat.cast_add, add_mul]
  exact (abs_sub_le a b c).trans (add_le_add (scalar_bound hδ a b) (scalar_bound hδ b c))

/-- A nearest admissible write toward a different target strictly decreases
the remaining scalar cost. -/
theorem scalar_progress (hδ : 0 < δ) {a b : ℝ} (hab : a ≠ b) :
    ∃ c : ℝ, |a-c| ≤ δ ∧ scalar δ c b < scalar δ a b := by
  have hp : 0 < scalar δ a b := Nat.ceil_pos.mpr
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hab)) hδ)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hb := scalar_bound hδ a b
  rw [hk, Nat.cast_succ, add_mul, one_mul, abs_sub_le_iff] at hb
  rw [hk]
  have hn : 0 ≤ (k : ℝ) * δ := by positivity
  by_cases h : a + δ < b
  · refine ⟨a+δ, ?_, Nat.lt_succ_of_le ((scalar_le_iff hδ _ _ _).mpr ?_)⟩
    · rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [abs_sub_le_iff]
      constructor <;> linarith [hb.2]
  by_cases h' : b < a - δ
  · refine ⟨a-δ, ?_, Nat.lt_succ_of_le ((scalar_le_iff hδ _ _ _).mpr ?_)⟩
    · rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [abs_sub_le_iff]
      constructor <;> linarith [hb.1]
  · refine ⟨b, ?_, Nat.lt_succ_of_le ((scalar_le_iff hδ _ _ _).mpr ?_)⟩
    · rw [abs_sub_le_iff]
      constructor <;> linarith
    · simpa using hn

variable [Fintype I]

/-- The exact serial write count for a precomputed target vector. -/
def count (δ : ℝ) (u v : I → ℝ) : ℕ := ∑ i, scalar δ (u i) (v i)

theorem count_self (δ : ℝ) (u : I → ℝ) : count δ u u = 0 := by
  simp [count, scalar]

theorem count_triangle (hδ : 0 < δ) (u v w : I → ℝ) :
    count δ u w ≤ count δ u v + count δ v w := by
  unfold count
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => scalar_triangle hδ (u i) (v i) (w i))

theorem step_bound (hδ : 0 < δ) (h : Step δ u v) : count δ u v ≤ 1 := by
  obtain ⟨i, hi, he⟩ := h
  unfold count
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · apply (scalar_le_iff hδ _ _ _).mpr
    simpa using hi
  · intro j _ hj
    simp [scalar, he j hj]

theorem run_lower (hδ : 0 < δ) (h : Run δ u v n) : count δ u v ≤ n := by
  induction h with
  | done u => rw [count_self]
  | @cons u v w k h _ ih =>
    exact (count_triangle hδ u v w).trans
      ((add_le_add (step_bound hδ h) ih).trans_eq (Nat.add_comm 1 k))

theorem progress (hδ : 0 < δ) (hne : u ≠ w) :
    ∃ v, Step δ u v ∧ count δ v w + 1 = count δ u w := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ w i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨c,hc,hl⟩ := scalar_progress hδ hi
  let v := Function.update u i c
  have hvi : v i = c := Function.update_self i c u
  have he : ∀ j, j ≠ i → u j = v j :=
    fun _ hj => (Function.update_of_ne hj c u).symm
  have hs : Step δ u v := ⟨i, by rwa [hvi], he⟩
  have hlt : count δ v w < count δ u w := by
    apply sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j
        simpa only [hvi] using hl.le
      · rw [he j hj]
    · exact ⟨i, mem_univ i, by simpa only [hvi] using hl⟩
  have hle := (count_triangle hδ u v w).trans (add_le_add_right (step_bound hδ hs) _)
  exact ⟨v,hs,by omega⟩

theorem attained (hδ : 0 < δ) (u w : I → ℝ) : Run δ u w (count δ u w) := by
  suffices ∀ k : ℕ, ∀ v, count δ v w = k → Run δ v w k from this _ u rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    by_cases he : v = w
    · subst v
      exact .done _
    obtain ⟨_,_,hf⟩ := progress hδ he
    omega
  | succ k ih =>
    intro v hv
    have he : v ≠ w := by
      intro e
      subst v
      rw [count_self] at hv
      omega
    obtain ⟨z,hs,hz⟩ := progress hδ he
    exact .cons hs (ih z (by omega))

/-- The minimum ranges over all legal programs, including programs that move
away from the target or touch an already correct entry. -/
theorem minimum (hδ : 0 < δ) (u w : I → ℝ) :
    IsLeast {n | Run δ u w n} (count δ u w) :=
  ⟨attained hδ u w, fun _ h => run_lower hδ h⟩

theorem distance_bound (hδ : 0 < δ) (u v : I → ℝ) :
    dist u v ≤ count δ u v * δ := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  exact (scalar_le_iff hδ _ _ _).mp
    (single_le_sum (f := fun j => scalar δ (u j) (v j)) (fun _ _ => Nat.zero_le _) (mem_univ i))

/-- Group the scalar slots of an explicitly materialized table into rows. -/
def rows {X : Type*} (p : X × I → ℝ) (x : X) (i : I) : ℝ := p (x,i)

variable {X : Type*} {p r : X × I → ℝ}

theorem step_pair (hδ : 0 < δ) (hs : Step δ p r) (x y : X) :
    |dist (rows r x) (rows r y) - dist (rows p x) (rows p y)| ≤ δ := by
  obtain ⟨⟨a,i⟩,hi,he⟩ := hs
  have hrow (z : X) (hz : z ≠ a) : rows p z = rows r z := by
    funext j
    exact he (z,j) (fun h => hz (congrArg Prod.fst h))
  have ha : dist (rows p a) (rows r a) ≤ δ := by
    apply (dist_pi_le_iff hδ.le).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Real.dist_eq]
      exact hi
    · change dist (p (a,j)) (r (a,j)) ≤ δ
      rw [he (a,j) (fun h => hj (congrArg Prod.snd h)), dist_self]
      exact hδ.le
  by_cases hx : x = a <;> by_cases hy : y = a
  · subst x
    subst y
    simpa using hδ.le
  · subst x
    rw [hrow y hy]
    rw [abs_sub_comm]
    exact (abs_dist_sub_le (rows p a) (rows r a) (rows r y)).trans ha
  · subst y
    rw [hrow x hx, dist_comm (rows r x), dist_comm (rows r x), abs_sub_comm]
    exact (abs_dist_sub_le (rows p a) (rows r a) (rows r x)).trans ha
  · rw [hrow x hx, hrow y hy, sub_self, abs_zero]
    exact hδ.le

variable [Fintype X] [Nonempty X]

theorem step_cost (hδ : 0 < δ) (hs : Step δ p r) :
    Path.cost (rows p) (rows r) ≤ δ / 2 := by
  apply (Path.cost_le_iff _ _ _).mpr
  intro x y
  rw [show 2 * (δ / 2) = δ by ring]
  exact step_pair hδ hs x y

theorem run_cost (hδ : 0 < δ) (h : Run δ p r n) :
    Path.cost (rows p) (rows r) ≤ n * δ / 2 := by
  induction h with
  | done p =>
    have hz := (Path.cost_zero_iff (rows p) (rows p)).mpr (fun _ _ => rfl)
    simp [hz]
  | @cons p r s k hs _ ih =>
    have hle := (Path.cost_triangle (rows p) (rows r) (rows s)).trans
      (add_le_add (step_cost hδ hs) ih)
    rw [Nat.cast_succ]
    linarith only [hle]

/-- A change in one optimal unit-Lipschitz uniform error already certifies
a lower bound on the number of writes to the entire table. -/
theorem task_lower (hδ : 0 < δ) (p r : X × I → ℝ) (q : X → ℝ) :
    ⌈2 * |Lip.error (rows p) q 1 - Lip.error (rows r) q 1| / δ⌉₊ ≤ count δ p r := by
  have ha := (Path.cost_max (rows p) (rows r)).2
    (Set.mem_range_self (f := fun q => |Lip.error (rows p) q 1 - Lip.error (rows r) q 1|) q)
  have h := ha.trans (run_cost hδ (attained hδ p r))
  rw [Nat.ceil_le, div_le_iff₀ hδ]
  linarith only [h]

/-! ### Same geometric change, different optimal write counts

The first row is all zero. The second receives the value δ on a nonempty
support s. Vary s in the very same storage space. Every resulting pair
of rows is δ apart in the supremum metric. The optimal write count is
the size of s. A singleton support attains the one-write bound exactly.
This is a stored target with access to row addresses. A decoder limited
to seeing the identical old vectors could not split those two rows.
-/

def bit (δ : ℝ) (x : Bool) : ℝ := if x then δ else 0

variable [DecidableEq I]

def copies (δ : ℝ) (s : Finset I) (z : Bool × I) : ℝ :=
  if z.2 ∈ s then bit δ z.1 else 0

theorem copies_count (hδ : 0 < δ) (s : Finset I) :
    count δ 0 (copies δ s) = s.card := by
  have hc : scalar δ 0 δ = 1 := by
    simp [scalar, abs_of_pos hδ, div_self hδ.ne']
  unfold count
  rw [Fintype.sum_prod_type]
  have hzero : scalar δ 0 0 = 0 := by simp [scalar]
  have he (i : I) : scalar δ 0 (copies δ s (true, i)) = if i ∈ s then 1 else 0 := by
    by_cases hi : i ∈ s <;> simp [copies, bit, hi, hzero, hc]
  have hf (i : I) : scalar δ 0 (copies δ s (false, i)) = 0 := by
    simp [copies, bit, hzero]
  simp [he, hf]

theorem copies_dist {s : Finset I} (hs : s.Nonempty) (δ : ℝ) (x y : Bool) :
    dist (rows (copies δ s) x) (rows (copies δ s) y) = |bit δ x - bit δ y| := by
  apply le_antisymm
  · apply (dist_pi_le_iff (abs_nonneg _)).mpr
    intro i
    by_cases hi : i ∈ s
    · simp [rows, copies, hi, Real.dist_eq]
    · simp [rows, copies, hi]
  · obtain ⟨i,hi⟩ := hs
    simpa [rows, copies, hi, Real.dist_eq] using
      dist_le_pi_dist (rows (copies δ s) x) (rows (copies δ s) y) i

theorem copies_gain (hδ : 0 < δ) {s : Finset I} (hs : s.Nonempty) :
    Lip.error (rows (0 : Bool × I → ℝ)) (bit δ) 1 -
      Lip.error (rows (copies δ s)) (bit δ) 1 = δ / 2 := by
  have hz : Lip.error (rows (copies δ s)) (bit δ) 1 = 0 := by
    apply (Lip.error_eq_zero_iff _ _ zero_le_one).mpr
    intro x y
    rw [copies_dist hs, one_mul]
  rw [hz, sub_zero]
  have he (x y : Bool) :
      dist (rows (0 : Bool × I → ℝ) x) (rows (0 : Bool × I → ℝ) y) = 0 :=
    dist_self _
  apply le_antisymm
  · rw [Lip.error_le_iff _ _ zero_le_one, Lip.fits_iff _ _ zero_le_one]
    intro x y
    rw [he, one_mul, sub_zero, show 2 * (δ / 2) = δ by ring]
    cases x <;> cases y <;> simp [bit, abs_of_pos hδ, hδ.le]
  · have hl := Lip.pair_le (rows (0 : Bool × I → ℝ)) (bit δ) zero_le_one true false
    rw [he, one_mul, sub_zero] at hl
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    simpa [bit, abs_of_pos hδ] using hl

theorem copies_movement (hδ : 0 < δ) {s : Finset I} (hs : s.Nonempty) :
    Path.movement (rows 0) (rows (copies δ s)) = δ := by
  have hz (x : Bool) : rows (0 : Bool × I → ℝ) x = rows (copies δ s) false := by
    funext i
    simp [rows, copies, bit]
  apply le_antisymm
  · apply Finset.sup'_le
    intro x _
    rw [hz, copies_dist hs]
    cases x <;> simp [bit, abs_of_pos hδ, hδ.le]
  · have h := Path.displacement_le (rows 0) (rows (copies δ s)) true
    rw [hz, copies_dist hs] at h
    simpa [bit, abs_of_pos hδ] using h

end ShadeInfo.Write
