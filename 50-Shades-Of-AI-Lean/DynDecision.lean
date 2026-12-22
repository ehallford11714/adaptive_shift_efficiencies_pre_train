import SharpBasic

/-!
# Choosing whether to continue reasoning

The state can include a posterior, a history, a representation and time.
The controller sees the outcome after each action. The terminal loss may
already include the penalty for a restricted decoder. Action costs are in
the same units. Finite decisions and finite observations suffice for a
deterministic, attaining feedback rule even when the state space is infinite.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Decision
open Finset

structure Model (S A O : Type*) [Fintype O] where
  risk : S → ℝ
  cost : S → A → ℝ
  transition : S → A → O → S
  prob : S → A → O → ℝ
  nonneg : ∀ s a o, 0 ≤ prob s a o
  normalized : ∀ s a, ∑ o, prob s a o = 1

/-- The index is a maximum number of actions, with an option to stop earlier. -/
inductive Plan (A O : Type*) : ℕ → Type _
  | stop (n : ℕ) : Plan A O n
  | act {n : ℕ} (a : A) (k : O → Plan A O n) : Plan A O (n+1)

variable {S A O : Type*} [Fintype O] (M : Model S A O)

/-- Expected cumulative cost plus terminal risk of a contingent plan. -/
def eval : {n : ℕ} → Plan A O n → S → ℝ
  | _, .stop _, s => M.risk s
  | _, .act a k, s => M.cost s a + ∑ o, M.prob s a o * eval (k o) (M.transition s a o)

/-- Continue with action a and then incur a state-dependent value V. -/
def step (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.cost s a + ∑ o, M.prob s a o * V (M.transition s a o)

theorem step_mono {U V : S → ℝ} (h : ∀ s, U s ≤ V s) (s : S) (a : A) :
    step M U s a ≤ step M V s a := by
  exact add_le_add_left (sum_le_sum fun o _ =>
    mul_le_mul_of_nonneg_left (h (M.transition s a o)) (M.nonneg s a o)) _

theorem step_shift (V : S → ℝ) (b : ℝ) (s : S) (a : A) :
    step M (fun x => V x - b) s a = step M V s a - b := by
  simp only [step, mul_sub, sum_sub_distrib, ← sum_mul, M.normalized, one_mul]
  ring

/-- The accumulated expected net local gain, allowing any intermediate action
to have negative gain. -/
def net : {n : ℕ} → Plan A O n → S → ℝ
  | _, .stop _, _ => 0
  | _, .act a k, s =>
      (M.risk s - step M M.risk s a) +
        ∑ o, M.prob s a o * net (k o) (M.transition s a o)

theorem net_identity {n : ℕ} (π : Plan A O n) (s : S) :
    net M π s = M.risk s - eval M π s := by
  induction π generalizing s with
  | stop => simp [eval, net]
  | act a k ih =>
    simp only [eval, net, ih, step, mul_sub, sum_sub_distrib]
    ring

variable [Fintype A] [Nonempty A]

def update (V : S → ℝ) (s : S) : ℝ :=
  min (M.risk s) (univ.inf' univ_nonempty (step M V s))

def value : ℕ → S → ℝ
  | 0 => M.risk
  | n+1 => update M (value n)

theorem value_le_stop (n : ℕ) (s : S) : value M n s ≤ M.risk s := by
  cases n with
  | zero => exact le_rfl
  | succ => exact min_le_left _ _

theorem value_le_step (n : ℕ) (s : S) (a : A) :
    value M (n+1) s ≤ step M (value M n) s a :=
  (min_le_right _ _).trans (inf'_le (step M (value M n) s) (mem_univ a))

theorem value_le_eval {n : ℕ} (π : Plan A O n) (s : S) :
    value M n s ≤ eval M π s := by
  induction π generalizing s with
  | stop n => exact value_le_stop M n s
  | @act n a k ih =>
    rw [eval]
    refine (value_le_step M n s a).trans ?_
    exact add_le_add_left (sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (ih o (M.transition s a o)) (M.nonneg s a o)) _

theorem stop_iff (n : ℕ) (s : S) :
    value M (n+1) s = M.risk s ↔ ∀ a, M.risk s ≤ step M (value M n) s a := by
  rw [value, update, min_eq_left_iff, le_inf'_iff]
  simp

theorem exists_action (n : ℕ) (s : S) :
    ∃ a, univ.inf' univ_nonempty (step M (value M n) s) = step M (value M n) s a := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (step M (value M n) s)
  exact ⟨a, ha⟩

def action (n : ℕ) (s : S) : A := Classical.choose (exists_action M n s)

/-- A deterministic plan chosen from the state and remaining horizon. -/
def feedback : (n : ℕ) → S → Plan A O n
  | 0, _ => .stop 0
  | n+1, s =>
    if M.risk s ≤ step M (value M n) s (action M n s) then .stop (n+1)
    else .act (action M n s) (fun o => feedback n (M.transition s (action M n s) o))

theorem feedback_attains (n : ℕ) (s : S) :
    eval M (feedback M n s) s = value M n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [feedback, value, update, Classical.choose_spec (exists_action M n s)]
    unfold action
    split
    · next h => rw [min_eq_left h, eval]
    · next h =>
        rw [min_eq_right (le_of_not_ge h), eval]
        simp only [ih, step]

theorem bellman_optimal (n : ℕ) (s : S) :
    IsLeast (Set.range fun π : Plan A O n => eval M π s) (value M n s) := by
  refine ⟨⟨feedback M n s, feedback_attains M n s⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact value_le_eval M π s

theorem update_mono {U V : S → ℝ} (h : ∀ s, U s ≤ V s) (s : S) :
    update M U s ≤ update M V s := by
  refine min_le_min le_rfl (le_inf' _ _ fun a ha => ?_)
  exact (inf'_le (step M U s) ha).trans (step_mono M h s a)

theorem horizon_antitone (s : S) : Antitone fun n => value M n s := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero => exact value_le_stop M 1 s
  | succ n ih => exact update_mono M ih s

/-- An approximate lower certificate gives an explicit horizon-dependent gap. -/
theorem certificate {W : S → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : ∀ s, W s ≤ M.risk s) (hA : ∀ s a, W s ≤ step M W s a + δ)
    (n : ℕ) (s : S) : W s - n * δ ≤ value M n s := by
  induction n generalizing s with
  | zero => simpa [value] using hR s
  | succ n ih =>
    rw [value, update]
    apply le_min
    · exact (sub_le_self _ (by positivity)).trans (hR s)
    · refine le_inf' _ _ fun a _ => ?_
      have h := step_mono M ih s a
      rw [step_shift] at h
      rw [Nat.cast_succ]
      linarith only [h, hA s a]

theorem stop_certificate {W : S → ℝ}
    (hR : ∀ s, W s ≤ M.risk s) (hA : ∀ s a, W s ≤ step M W s a)
    (n : ℕ) (s : S) (hs : W s = M.risk s) :
    value M n s = M.risk s := by
  refine le_antisymm (value_le_stop M n s) ?_
  have h := certificate M (δ := 0) le_rfl hR (by simpa using hA) n s
  simpa [hs] using h


/-- A global one-step test is exact at all horizons. A test at just the
initial state can fail, as in the two-step example below. -/
theorem global_stop_iff :
    (∀ n s, value M n s = M.risk s) ↔ (∀ s a, M.risk s ≤ step M M.risk s a) := by
  constructor
  · intro h s
    exact (stop_iff M 0 s).mp (h 1 s)
  · intro h n s
    exact stop_certificate M (W := M.risk) (fun _ => le_rfl) h n s rfl

def delayed : Model ℕ Unit Unit where
  risk := fun i => if i < 2 then 1 else 0
  cost := fun _ _ => 1/4
  transition := fun i _ _ => i+1
  prob := fun _ _ _ => 1
  nonneg := fun _ _ _ => zero_le_one
  normalized := by intros; simp

theorem delayed_update (V : ℕ → ℝ) (s : ℕ) :
    update delayed V s = min (if s < 2 then 1 else 0) (1/4 + V (s+1)) := by
  have hu : (univ : Finset Unit) = {()} := by ext u; simp
  unfold update
  simp [hu, step, delayed]

theorem delayed_example :
    delayed.risk 0 < step delayed delayed.risk 0 () ∧
    value delayed 0 0 = 1 ∧ value delayed 1 0 = 1 ∧ value delayed 2 0 = 1/2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [step, delayed]
  · norm_num [value, delayed]
  · rw [value, delayed_update]
    norm_num [value, delayed]
  · rw [value, delayed_update, value, delayed_update]
    norm_num [value, delayed]

end ShadeInfo.Decision
