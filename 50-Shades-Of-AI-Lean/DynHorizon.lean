import DynFrontier
import DynPath

/-!
# Finite trajectories, simultaneous attainment and priced stopping

A legal trajectory starts at the canonical distance chart. Each transition
factors through its predecessor and displaces each state by at most b.
The task is evaluated after a globally chosen number of steps.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Horizon
open Finset Lip Path Frontier Synthesis

variable {X A : Type*} [Fintype X] [Nonempty X] [MetricSpace A]

def Legal (p : X → A) (b : ℝ) (n : ℕ) (P : ℕ → X → X → ℝ) : Prop :=
  P 0 = expand p 0 ∧ ∀ t < n, Shading.Refines (P t) (P (t+1)) ∧ movement (P t) (P (t+1)) ≤ b

def ray (p : X → A) (b : ℝ) (t : ℕ) : X → X → ℝ := expand p (t*b)

def floorAt (p : X → A) (q : X → ℝ) (b : ℝ) (t : ℕ) : ℝ :=
  max (radius p q) (error p q 1 - t*b)

variable {p : X → A} {b c : ℝ} {n k : ℕ} {P : ℕ → X → X → ℝ}

theorem legal_ray (p : X → A) (hb : 0 ≤ b) (n : ℕ) : Legal p b n (ray p b) := by
  refine ⟨by simp [ray], ?_⟩
  intro t _
  constructor
  · exact Shading.refines_trans
      (chart_preserves p (a := fun _ => (t:ℝ)*b) (fun _ => by positivity))
      (chart_refines p (fun _ => ((t+1:ℕ):ℝ) * b))
  · unfold movement
    refine sup'_le _ _ (fun x _ => ?_)
    rw [ray, ray, expand, expand, chart_motion, Nat.cast_add, Nat.cast_one]
    rw [show (t:ℝ)*b - (t+1)*b = -b by ring, abs_neg, abs_of_nonneg hb]

theorem ray_exact (p : X → A) (hb : 0 ≤ b) (q : X → ℝ) (t : ℕ) :
    error (ray p b t) q 1 = floorAt p q b t :=
  uniform_frontier p (by positivity) q

theorem legal_refines (h : Legal p b n P) (hk : k ≤ n) : Shading.Refines p (P k) := by
  induction k with
  | zero => rw [h.1]; exact chart_refines _ _
  | succ t ih =>
    exact Shading.refines_trans (ih (Nat.le_of_succ_le hk)) (h.2 t hk).1

theorem legal_bound (h : Legal p b n P) (hk : k ≤ n) (q : X → ℝ) :
    floorAt p q b k ≤ error (P k) q 1 := by
  apply max_le
  · apply (radius_le_iff p q).mpr
    intro x y hxy
    simpa only [legal_refines h hk x y hxy,dist_self,mul_zero,sub_zero] using
      pair_le (P k) q zero_le_one x y
  · have hsum : total movement P k ≤ k*b := by
      calc
        _ ≤ ∑ _t ∈ range k, b := sum_le_sum
          (fun i hi => (h.2 i ((mem_range.mp hi).trans_le hk)).2)
        _ = _ := by simp
    have hdist := (le_abs_self _).trans ((movement_bound P k q).trans hsum)
    rw [h.1,uniform_frontier p le_rfl,sub_zero,max_eq_right (radius_le_lip p q zero_le_one)]
      at hdist
    linarith only [hdist]

theorem exact_horizon (p : X → A) (hb : 0 ≤ b) (q : X → ℝ) (n : ℕ) :
    IsLeast ((fun P : ℕ → X → X → ℝ => error (P n) q 1) '' {P | Legal p b n P})
      (floorAt p q b n) := by
  constructor
  · exact ⟨_,legal_ray p hb n,ray_exact p hb q n⟩
  · rintro _ ⟨P,hP,rfl⟩
    exact legal_bound hP le_rfl q

/-- Price at a fixed time on a best trajectory. -/
def priced (p : X → A) (q : X → ℝ) (b c : ℝ) (t : ℕ) : ℝ :=
  floorAt p q b t + t*c

def value (p : X → A) (q : X → ℝ) (b c : ℝ) (n : ℕ) : ℝ :=
  (range (n+1)).inf' (by simp) (priced p q b c)

/-- Exactly optimize over both paths and stopping times up to n. -/
theorem charged_horizon (p : X → A) (hb : 0 ≤ b) (q : X → ℝ) (c : ℝ) (n : ℕ) :
    IsLeast {v : ℝ | ∃ (P : ℕ → X → X → ℝ) (t : ℕ), Legal p b n P ∧ t ≤ n ∧
      error (P t) q 1 + t*c = v} (value p q b c n) := by
  constructor
  · obtain ⟨t,ht,he⟩ := exists_mem_eq_inf' (s := range (n+1)) (by simp) (priced p q b c)
    refine ⟨ray p b,t,legal_ray p hb n,Nat.le_of_lt_succ (mem_range.mp ht),?_⟩
    rw [ray_exact p hb]
    exact he.symm
  · rintro _ ⟨P,t,hP,ht,rfl⟩
    refine (inf'_le (priced p q b c) (mem_range.mpr (Nat.lt_succ_of_le ht))).trans ?_
    exact add_le_add_right (legal_bound hP ht q) _

/-- After each optimal update the remaining one-step improvement
is the smaller of the displacement cap and the gap to the fiber floor. -/
theorem priced_step (p : X → A) (q : X → ℝ) (hb : 0 ≤ b) (c : ℝ) (n : ℕ) :
    priced p q b c (n+1) - priced p q b c n =
      c - min b (floorAt p q b n - radius p q) := by
  have h : floorAt p q b (n+1) = max (radius p q) (floorAt p q b n - b) := by
    rw [← ray_exact p hb,← ray_exact p hb,ray,ray,Nat.cast_succ,
      expand_semigroup p (s := (n:ℝ)*b) (by positivity)
        (show (n:ℝ)*b ≤ (n+1)*b by linarith)]
    rw [show ((n:ℝ)+1)*b - n*b = b by ring]
  rw [priced,priced,h,Nat.cast_succ]
  rcases le_total b (floorAt p q b n - radius p q) with h₁|h₁
  · rw [min_eq_left h₁,max_eq_right (by linarith only [h₁])]
    ring
  · rw [min_eq_right h₁,max_eq_left (by linarith only [h₁])]
    ring

/-- At an interior time, no later stopping time beats the present price
if and only if the next error reduction is no larger than the step price. -/
theorem stop_iff (p : X → A) (q : X → ℝ) (hb : 0 ≤ b) (c : ℝ) (hk : k < n) :
    (∀ j, k ≤ j → j ≤ n → priced p q b c k ≤ priced p q b c j) ↔
      min b (floorAt p q b k - radius p q) ≤ c := by
  constructor
  · intro h
    linarith only [h (k+1) (Nat.le_succ _) hk,priced_step p q hb c k]
  · intro h j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hjn
      apply (ih (Nat.le_of_succ_le hjn)).trans
      have hf : floorAt p q b j ≤ floorAt p q b k :=
        max_le_max le_rfl (sub_le_sub_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hb) _)
      have hm := (min_le_min (le_refl b) (sub_le_sub hf (le_refl (radius p q)))).trans h
      linarith only [hm,priced_step p q hb c j]

end ShadeInfo.Horizon
