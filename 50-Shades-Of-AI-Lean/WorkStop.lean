import DynLedger

/-!
# Information budget for adaptively stopped computation

A finite-valued transcript and initial reading together determine the stopping
time and observations only up until termination. The state transition need
only be reproducible for examples taking that step. We charge random costs
along each realized path, including supervision costs when applicable.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.WorkStop
open Finset LogLoss Entropy Ledger

variable {X A O Z Y : Type*} {w : X → ℝ} {P : ℕ → X → A}
  {obs : ℕ → X → O} {τ : X → ℕ} {T : X → Z} {q : X → Y}

/-- Assumptions for replay, requiring no observations beyond a realized stop. -/
structure Replay (w : X → ℝ) (P : ℕ → X → A) (obs : ℕ → X → O)
    (τ : X → ℕ) (T : X → Z) : Prop where
  clock : Update w (P 0) T τ
  read : ∀ x y, 0 < w x → 0 < w y → P 0 x = P 0 y → T x = T y →
    ∀ i < τ x, obs i x = obs i y
  transition : ∀ i x y, 0 < w x → 0 < w y → i < τ x → i < τ y →
    P i x = P i y → obs i x = obs i y → P (i+1) x = P (i+1) y

def terminal (P : ℕ → X → A) (τ : X → ℕ) (x : X) : A := P (τ x) x

theorem replay_prefix (h : Replay w P obs τ T) (x y : X)
    (hx : 0 < w x) (hy : 0 < w y) (hp : P 0 x = P 0 y) (ht : T x = T y) :
    ∀ j ≤ τ x, P j x = P j y := by
  have hc := h.clock x y hx hy (Prod.ext hp ht)
  intro j hj
  induction j with
  | zero => exact hp
  | succ j ih =>
    have ha := Nat.lt_of_succ_le hj
    exact h.transition j x y hx hy ha (hc ▸ ha) (ih ha.le) (h.read x y hx hy hp ht j ha)

/-- No common artificial step count or dummy tail is required. -/
theorem replay_terminal (h : Replay w P obs τ T) :
    Update w (P 0) T (terminal P τ) := by
  intro x y hx hy he
  have hl := replay_prefix h x y hx hy (congrArg Prod.fst he) (congrArg Prod.snd he) (τ x) le_rfl
  unfold terminal
  exact hl.trans (congrArg (fun n => P n y) (h.clock x y hx hy he))

variable [Fintype X]
def expectedPrice (w : X → ℝ) (τ : X → ℕ) (c : X → ℕ → ℝ) : ℝ :=
  ∑ x, w x * ∑ i ∈ range (τ x), c x i

theorem expected_flat_price (w : X → ℝ) (τ : X → ℕ) (c : ℝ) :
    expectedPrice w τ (fun _ _ => c) = (∑ x, w x * τ x) * c := by
  simp [expectedPrice, sum_mul, mul_assoc]

variable [Fintype A] [Fintype Y] [Fintype Z]
    {F G : Set (A → Y → ℝ)}

theorem adaptive_bound (hw : ∀ x, 0 ≤ w x) (h : Replay w P obs τ T)
    (hf : Feasible (joint w (P 0) q) F)
    (hg : Feasible (joint w (terminal P τ) q) G) :
    risk (joint w (P 0) q) F - risk (joint w (terminal P τ) q) G ≤
      penalty (joint w (P 0) q) F + acquired w q (P 0) T := by
  have he := improvement_cap hw (replay_terminal h) hf hg
  linarith only [he]

theorem adaptive_stop (hw : ∀ x, 0 ≤ w x) (h : Replay w P obs τ T)
    (hf : Feasible (joint w (P 0) q) F)
    (hg : Feasible (joint w (terminal P τ) q) G) (c : X → ℕ → ℝ)
    (hp : penalty (joint w (P 0) q) F + acquired w q (P 0) T ≤ expectedPrice w τ c) :
    risk (joint w (P 0) q) F ≤ risk (joint w (terminal P τ) q) G + expectedPrice w τ c := by
  exact sub_le_iff_le_add'.mp ((adaptive_bound hw h hf hg).trans hp)

theorem internal_stop (hw : ∀ x, 0 ≤ w x) (h : Replay w P obs τ T)
    (hf : Feasible (joint w (P 0) q) F)
    (hg : Feasible (joint w (terminal P τ) q) G) (c : X → ℕ → ℝ)
    (ht : RefinesOnSupport w (P 0) T)
    (hp : penalty (joint w (P 0) q) F ≤ expectedPrice w τ c) :
    risk (joint w (P 0) q) F ≤ risk (joint w (terminal P τ) q) G + expectedPrice w τ c := by
  apply adaptive_stop hw h hf hg c
  rwa [internal_zero hw ht q,add_zero]

/-- A secret-dependent stopping time can signal a bit even on a trajectory
whose states are independent of the source at every fixed time. -/
theorem timing_example :
    let p : ℕ → Bool → Bool := fun n _ => decide (0 < n)
    let time : Bool → ℕ := fun b => if b then 1 else 0
    (∀ n x y, p n x = p n y) ∧ (∀ x, terminal p time x = x) ∧
    ¬ Update (fun _ => 1) (p 0) (fun _ => ()) (terminal p time) := by
  refine ⟨fun _ _ _ => rfl, fun x => ?_, fun h => ?_⟩
  · cases x <;> rfl
  · have hh := h false true one_pos one_pos rfl
    exact Bool.false_ne_true hh

end ShadeInfo.WorkStop
