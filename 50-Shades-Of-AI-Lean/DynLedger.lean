import InfoComparison

/-!
# Dynamic information and log loss

All readings are evaluated under a common finite source law. A step admits
an observation z, then computes a new state r using only (p,z) on positive
mass. Conditional entropies give a local gain and a discarded part. An
arbitrary transcript controlling the observations gives a second, global
bound that avoids charging repeatedly for reacquired evidence.

Weights need not be normalized except in the reset example. Use probability
weights to read the bounds in nats and express prices in the same units.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Ledger
open Finset LogLoss Entropy

variable {X A Z B Y : Type*} [Fintype X] {w : X → ℝ}
    {p : X → A} {z : X → Z} {r : X → B} {q : X → Y}

/-- Conditional target information revealed by z given p. -/
def acquired (w : X → ℝ) (q : X → Y) (p : X → A) (z : X → Z) : ℝ :=
  cond w q p - cond w q (fun x => (p x,z x))

/-- Information about the target lost when (p,z) is compressed to r. -/
def discarded (w : X → ℝ) (q : X → Y) (p : X → A) (z : X → Z) (r : X → B) : ℝ :=
  cond w q r - cond w q (fun x => (p x,z x))

/-- Exactly the support condition for deterministic state update. -/
def Update (w : X → ℝ) (p : X → A) (z : X → Z) (r : X → B) : Prop :=
  RefinesOnSupport w (fun x => (p x,z x)) r

omit [Fintype X] in
theorem update_of_map (w : X → ℝ) (p : X → A) (z : X → Z) (f : A × Z → B) :
    Update w p z (fun x => f (p x,z x)) :=
  fun _ _ _ _ h => congrArg f h

theorem information_step (w : X → ℝ) (p : X → A) (z : X → Z) (r : X → B) (q : X → Y) :
    Comparison.mutualInfo w r q - Comparison.mutualInfo w p q =
      acquired w q p z - discarded w q p z r := by
  unfold Comparison.mutualInfo acquired discarded
  ring

theorem content_step (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r) :
    H w r - H w p = cond w z p - cond w (fun x => (p x,z x)) r := by
  have h := refinement_chain hw hu
  rw [chain_rule hw] at h
  linarith

theorem acquired_le (hw : ∀ x, 0 ≤ w x) (p : X → A) (z : X → Z) (q : X → Y) :
    acquired w q p z ≤ cond w z p := by
  have h : RefinesOnSupport w (fun x => (p x,z x)) p :=
    fun _ _ _ _ he => congrArg Prod.fst he
  have hi := conditional_gap_le hw h q
  rw [chain_rule hw] at hi
  unfold acquired
  linarith

theorem discarded_le (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r) (q : X → Y) :
    discarded w q p z r ≤ cond w (fun x => (p x,z x)) r := by
  have hi := conditional_gap_le hw hu q
  rw [refinement_chain hw hu] at hi
  unfold discarded
  linarith

/-- If the observation is already determined by the current state, it gives
zero new information, even when the reading changes in the next step. -/
theorem internal_zero (hw : ∀ x, 0 ≤ w x) (hz : RefinesOnSupport w p z) (q : X → Y) :
    acquired w q p z = 0 := by
  have h₁ := acquired_le hw p z q
  rw [(cond_zero_iff hw).mpr hz] at h₁
  have h₂ : RefinesOnSupport w p (fun x => (p x,z x)) :=
    fun x y hx hy he => Prod.ext he (hz x y hx hy he)
  have h₃ := conditional_gap_le hw h₂ q
  rw [chain_rule hw, (cond_zero_iff hw).mpr hz] at h₃
  refine le_antisymm h₁ ?_
  unfold acquired
  linarith only [h₃]

section Finite
variable [Fintype A] [Fintype B] [Fintype Z] [Fintype Y]
    {F : Set (A → Y → ℝ)} {G : Set (B → Y → ℝ)}

theorem acquired_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (z : X → Z) (q : X → Y) :
    0 ≤ acquired w q p z := by
  have h : RefinesOnSupport w (fun x => (p x,z x)) p :=
    fun _ _ _ _ he => congrArg Prod.fst he
  exact sub_nonneg.mpr (cond_mono hw h q)

theorem discarded_nonneg (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r) (q : X → Y) :
    0 ≤ discarded w q p z r :=
  sub_nonneg.mpr (cond_mono hw hu q)

theorem no_discard_iff (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r) (q : X → Y) :
    discarded w q p z r = 0 ↔ ∀ x, 0 < w x →
      posterior (joint w (fun s => (p s,z s)) q) (p x,z x) = posterior (joint w r q) (r x) := by
  rw [discarded, sub_eq_zero, eq_comm]
  exact cond_eq_iff hw hu q

omit [Fintype Z] in
/-- Algebraic balance. Nonnegative discard requires the update condition. -/
theorem step_balance (hw : ∀ x, 0 ≤ w x)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) (z : X → Z) :
    risk (joint w p q) F - risk (joint w r q) G =
      acquired w q p z - discarded w q p z r +
      penalty (joint w p q) F - penalty (joint w r q) G := by
  rw [joint_decomposition hw hf, joint_decomposition hw hg]
  unfold acquired discarded
  ring

omit [Fintype Z] in
theorem deterministic_profitable_iff (hw : ∀ x, 0 ≤ w x)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G)
    (hr : RefinesOnSupport w p r) (price : ℝ) :
    0 ≤ cond w q r - cond w q p ∧
    (risk (joint w r q) G + price < risk (joint w p q) F ↔
      cond w q r - cond w q p + price <
        penalty (joint w p q) F - penalty (joint w r q) G) := by
  refine ⟨sub_nonneg.mpr (cond_mono hw hr q), ?_⟩
  rw [joint_decomposition hw hf, joint_decomposition hw hg]
  constructor <;> intro h <;> linarith

/-- An upper bound on the value of *any* allowed post-processing of (p,z),
including a change of decoder family. -/
theorem improvement_cap (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) :
    risk (joint w p q) F - risk (joint w r q) G ≤
      penalty (joint w p q) F + acquired w q p z := by
  rw [step_balance hw hf hg z]
  linarith only [discarded_nonneg hw hu q, penalty_nonneg (joint_nonneg hw r q) G]

/-- The bound is attained if one may retain the whole pair and predict
without restrictions at the terminal stage. -/
theorem improvement_cap_attained (hw : ∀ x, 0 ≤ w x)
    (hf : Feasible (joint w p q) F) (z : X → Z) :
    risk (joint w p q) F - risk (joint w (fun x => (p x,z x)) q) Set.univ =
      penalty (joint w p q) F + acquired w q p z := by
  rw [joint_decomposition hw hf, joint_unrestricted hw]
  unfold acquired
  ring

/-- Optimization or estimation excess, measured on the same population. -/
def excess (W : A → Y → ℝ) (F : Set (A → Y → ℝ)) (g : A → Y → ℝ) : ℝ :=
  loss W g - risk W F

theorem excess_nonneg {W : A → Y → ℝ} {g : A → Y → ℝ} (hw : ∀ a y, 0 ≤ W a y)
    (hv : Valid W g) (h : g ∈ F) : 0 ≤ excess W F g :=
  sub_nonneg.mpr (risk_le hw hv h)

omit [Fintype Z] in
theorem fitted_balance (hw : ∀ x, 0 ≤ w x) (z : X → Z)
    {g : A → Y → ℝ} {h : B → Y → ℝ}
    (hgf : g ∈ F) (hgv : Valid (joint w p q) g)
    (hhg : h ∈ G) (hhv : Valid (joint w r q) h) :
    loss (joint w p q) g - loss (joint w r q) h =
      acquired w q p z - discarded w q p z r +
      penalty (joint w p q) F - penalty (joint w r q) G +
      excess (joint w p q) F g - excess (joint w r q) G h := by
  have he := step_balance hw (p := p) (r := r) (q := q) (F := F) (G := G)
    ⟨g,hgf,hgv⟩ ⟨h,hhg,hhv⟩ z
  unfold excess
  linarith only [he]

end Finite

/-- A repeated exact observation, immediately forgotten, contributes the
same local gain and loss. The terminal target information stays unchanged. -/
theorem reset_example (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (q : X → Y) :
    acquired w q (fun _ => ()) q = H w q ∧
    discarded w q (fun _ => ()) q (fun _ => ()) = H w q := by
  have h : cond w q (fun x => ((), q x)) = 0 :=
    (cond_zero_iff hw).mpr (fun _ _ _ _ he => congrArg Prod.snd he)
  simp only [acquired, discarded, h, cond_blind h1, sub_zero, and_self]

section Paths

variable {U V : ℕ → Type*}
    (P : (t : ℕ) → X → U t) (O : (t : ℕ) → X → V t)

/-- New evidence and lost information telescope across a changing alphabet.
This equality alone needs neither support nor normalization. -/
theorem entropy_path (w : X → ℝ) (q : X → Y) (n : ℕ) :
    cond w q (P 0) - cond w q (P n) =
      ∑ t ∈ range n, (acquired w q (P t) (O t) -
        discarded w q (P t) (O t) (P (t+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    unfold acquired discarded
    ring

omit [Fintype X] in
/-- The only requirement on the transcript T is that the initial state and
T together determine each observation that was supplied to the updates. -/
theorem transcript_update {n : ℕ} (T : X → Z)
    (hu : ∀ t < n, Update w (P t) (O t) (P (t+1)))
    (ht : ∀ t < n, Update w (P 0) T (O t)) :
    Update w (P 0) T (P n) := by
  intro x y hx hy he
  suffices ∀ i ≤ n, P i x = P i y from this n le_rfl
  intro i hi
  induction i with
  | zero => exact congrArg Prod.fst he
  | succ i ih =>
    have hi' := Nat.lt_of_succ_le hi
    exact hu i hi' x y hx hy
      (Prod.ext (ih hi'.le) (ht i hi' x y hx hy he))

/-- Reacquired information can inflate the sum of local gains, and its
excess above the transcript gain cannot exceed the local discards. -/
theorem reacquisition_bound [∀ i, Fintype (U i)] [Fintype Z] [Fintype Y]
    (hw : ∀ x, 0 ≤ w x) (q : X → Y) {n : ℕ} (T : X → Z)
    (hu : ∀ t < n, Update w (P t) (O t) (P (t+1)))
    (ht : ∀ t < n, Update w (P 0) T (O t)) :
    (∑ t ∈ range n, acquired w q (P t) (O t)) ≤ acquired w q (P 0) T +
      ∑ t ∈ range n, discarded w q (P t) (O t) (P (t+1)) := by
  have he := entropy_path P O w q n
  rw [sum_sub_distrib] at he
  have hT := transcript_update P O T hu ht
  have hv := cond_mono hw hT q
  unfold acquired at *
  linarith only [he,hv]

variable [∀ i, Fintype (U i)] [Fintype Y]

/-- P and O may have different finite state and observation spaces at
different steps. Only the endpoint decoder classes must be specified. -/
theorem path_balance (hw : ∀ x, 0 ≤ w x) {n : ℕ}
    {F : Set (U 0 → Y → ℝ)} {G : Set (U n → Y → ℝ)}
    (hf : Feasible (joint w (P 0) q) F) (hg : Feasible (joint w (P n) q) G)
    (price : ℕ → ℝ) :
    risk (joint w (P 0) q) F - risk (joint w (P n) q) G - ∑ t ∈ range n, price t =
      (∑ t ∈ range n, (acquired w q (P t) (O t) -
        discarded w q (P t) (O t) (P (t+1)) - price t)) +
      penalty (joint w (P 0) q) F - penalty (joint w (P n) q) G := by
  rw [joint_decomposition hw hf, joint_decomposition hw hg,
    sum_sub_distrib (f := fun t => acquired w q (P t) (O t) -
      discarded w q (P t) (O t) (P (t+1))), ← entropy_path P O w q n]
  ring

/-- A continuation whose total price reaches this threshold cannot improve
the terminal cost-adjusted log score. Apply to every admissible continuation
to certify stopping. -/
theorem stop_certificate [Fintype Z] (hw : ∀ x, 0 ≤ w x) {n : ℕ}
    {F : Set (U 0 → Y → ℝ)} {G : Set (U n → Y → ℝ)}
    (hf : Feasible (joint w (P 0) q) F) (hg : Feasible (joint w (P n) q) G)
    (T : X → Z)
    (hu : ∀ t < n, Update w (P t) (O t) (P (t+1)))
    (ht : ∀ t < n, Update w (P 0) T (O t)) (price : ℕ → ℝ)
    (hc : penalty (joint w (P 0) q) F + acquired w q (P 0) T ≤
      ∑ t ∈ range n, price t) :
    risk (joint w (P 0) q) F ≤ risk (joint w (P n) q) G + ∑ t ∈ range n, price t := by
  have hcap := improvement_cap hw (transcript_update P O T hu ht) hf hg
  linarith only [hcap, hc]

end Paths
end ShadeInfo.Ledger
