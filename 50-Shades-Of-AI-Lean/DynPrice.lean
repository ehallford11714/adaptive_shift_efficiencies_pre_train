import DynLearning

/-!
# Charging for the number of learning steps

A per-update price is separate from the quadratic energy of the readout path.
The marginal reduction for one more step in a reoptimized plan is decreasing.
This yields a global stopping criterion for extension of the planned horizon.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Learning
open Risk

def priced (V J η c : ℝ) (n : ℕ) : ℝ :=
  V + η / (η + n) * J + n * c

def marginal (J η : ℝ) (n : ℕ) : ℝ :=
  η * J / ((η + n) * (η + n + 1))

variable {V J η c : ℝ}

theorem priced_step (V J c : ℝ) (hη : 0 < η) (n : ℕ) :
    priced V J η c (n+1) - priced V J η c n = c - marginal J η n := by
  unfold priced marginal
  rw [Nat.cast_succ, ← add_assoc η]
  have a : 0 < η + n := by positivity
  have b : 0 < η + n + 1 := by positivity
  field_simp
  ring

theorem marginal_antitone (hη : 0 < η) (hJ : 0 ≤ J) : Antitone (marginal J η) := by
  intro i j hij
  have hd : η + i ≤ η + j := by exact add_le_add_left (Nat.cast_le.mpr hij) η
  unfold marginal
  refine div_le_div_of_nonneg_left (mul_nonneg hη.le hJ) (by positivity) ?_
  exact mul_le_mul hd (by linarith) (by positivity) (by positivity)

/-- With a per-step charge, no longer plan improves the globally refitted
schedule exactly when the next marginal reduction is no larger than its price. -/
theorem horizon_stop (hη : 0 < η) (hJ : 0 ≤ J) (n : ℕ) :
    (∀ k, n ≤ k → priced V J η c n ≤ priced V J η c k) ↔ marginal J η n ≤ c := by
  constructor
  · intro h
    have ht := h (n+1) (Nat.le_succ _)
    linarith only [ht, priced_step V J c hη n]
  · intro h k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hsub := (marginal_antitone hη hJ hk).trans h
      linarith only [ih,hsub, priced_step V J c hη k]

theorem early_no_better (hη : 0 < η) (n : ℕ)
    (h : ∀ j, j < n → c ≤ marginal J η j) (k : ℕ) (hk : k ≤ n) :
    priced V J η c n ≤ priced V J η c k := by
  have step (u : ℕ) (hu : u < n) :
      priced V J η c (u+1) ≤ priced V J η c u := by
    linarith only [h u hu, priced_step V J c hη u]
  have aux (v : ℕ) (hv : k ≤ v) (hv' : v ≤ n) :
      priced V J η c v ≤ priced V J η c k := by
    induction v, hv using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (step j hv').trans (ih (Nat.le_of_succ_le hv'))
  exact aux n hk le_rfl

/-- Optimality of the first threshold crossing, including the option of zero updates. -/
theorem best_horizon (hη : 0 < η) (hJ : 0 ≤ J) (n : ℕ)
    (hc : marginal J η n ≤ c) (he : ∀ j, j < n → c ≤ marginal J η j) :
    IsLeast (Set.range (priced V J η c)) (priced V J η c n) := by
  refine ⟨Set.mem_range_self n,?_⟩
  rintro y ⟨k,rfl⟩
  rcases le_total n k with h|h
  · exact (horizon_stop hη hJ n).mpr hc k h
  · exact early_no_better hη n he k h

variable {X A : Type*} [Fintype X] {w : X → ℝ}

theorem global_fit (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (f : A → ℝ) (hη : 0 < η) (n : ℕ)
    (hc : marginal (loss w p (estimate w p q) f) η n ≤ c)
    (he : ∀ j, j < n → c ≤ marginal (loss w p (estimate w p q) f) η j) :
    IsLeast {z | ∃ (k : ℕ) (h : ℕ → A → ℝ), h 0 = f ∧ objective w p q η k h + k*c = z}
      (priced (irreducible w p q) (loss w p (estimate w p q) f) η c n) := by
  constructor
  · refine ⟨n,schedule w p q f η n,schedule_initial _ _ _ _ _ _,?_⟩
    rw [schedule_value hw p q f hη]
    rfl
  · rintro z ⟨k,h,h0,rfl⟩
    have hJ : 0 ≤ loss w p (estimate w p q) f := discrepancy_nonneg hw _ _
    have lower := schedule_bound hw p q hη k h
    rw [h0] at lower
    exact ((best_horizon (V := irreducible w p q) hη hJ n hc he).2
      (Set.mem_range_self k)).trans (add_le_add_right lower (k*c))

end ShadeInfo.Learning
