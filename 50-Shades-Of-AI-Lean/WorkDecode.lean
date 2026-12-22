import DynPath

/-!
# Arithmetic of one cached decoder trajectory

Count one multiply–accumulate per matrix entry times vector entry, with a
dense gated feed-forward block, full causal attention, and a full vocabulary
projection at each new position. The prefix is already cached. Each current
key and value enters the same attention step that created it. KV reads count
the distinct scalar entries used by a step, summed over steps. Logical reads
include newly formed entries even if they never leave registers.

These are algorithmic counts for the specified schedule. They exclude prefill,
sampling, nonlinear operations and other work. No hardware rate is inferred
from counts. The time theorem takes a certified rate bound as an assumption.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Decode
open Finset Path Lip

/-- Layers, query width, aggregate key (or value) width, intermediate width,
and vocabulary size. Query width is also the residual width. -/
structure Shape where
  L : ℕ
  d : ℕ
  v : ℕ
  m : ℕ
  V : ℕ

/-- Product terms in query, key and value maps, dot scores, value mixing,
the attention output map, the two gate/up maps and the down map. -/
def blockMACs (a : Shape) (n : ℕ) : ℕ :=
  a.d*a.d + a.d*a.v + a.d*a.v + a.d*n + n*a.d + a.d*a.d +
  a.d*a.m + a.d*a.m + a.m*a.d

/-- Dense projections per position, including one full output projection. -/
def base (a : Shape) : ℕ :=
  a.L * (2*a.d*a.d + 2*a.d*a.v + 3*a.d*a.m) + a.d*a.V

/-- The argument s counts already cached positions before this update. -/
def stepMACs (a : Shape) (s : ℕ) : ℕ :=
  a.L * blockMACs a (s+1) + a.d*a.V

def macs (a : Shape) (s k : ℕ) : ℕ :=
  ∑ t ∈ range k, stepMACs a (s+t)

def kvReads (a : Shape) (s k : ℕ) : ℕ :=
  ∑ t ∈ range k, 2*a.L*a.v*(s+t+1)

def kvWrites (a : Shape) (k : ℕ) : ℕ :=
  ∑ _t ∈ range k, 2*a.L*a.v

theorem step_macs (a : Shape) (s : ℕ) :
    stepMACs a s = base a + 2*a.L*a.d*(s+1) := by
  unfold stepMACs blockMACs base
  ring

theorem macs_closed (a : Shape) (s k : ℕ) :
    macs a s k = base a*k + a.L*a.d*k*(2*s+k+1) := by
  induction k with
  | zero => simp [macs]
  | succ k ih =>
    unfold macs at ih ⊢
    rw [sum_range_succ, ih, step_macs]
    ring

theorem kv_reads_closed (a : Shape) (s k : ℕ) :
    kvReads a s k = a.L*a.v*k*(2*s+k+1) := by
  induction k with
  | zero => simp [kvReads]
  | succ k ih =>
    unfold kvReads at ih ⊢
    rw [sum_range_succ, ih]
    ring

theorem kv_writes_closed (a : Shape) (k : ℕ) :
    kvWrites a k = 2*a.L*a.v*k := by
  simp [kvWrites, mul_comm]

/-- Polynomial interpolation used only on nonnegative arguments. -/
def polynomial (a : Shape) (s : ℕ) (x : ℝ) : ℝ :=
  (base a : ℝ)*x + (a.L:ℝ)*a.d*x*(2*s+x+1)

theorem polynomial_nat (a : Shape) (s k : ℕ) :
    polynomial a s k = (macs a s k : ℝ) := by
  rw [macs_closed, polynomial]
  push_cast
  rfl

theorem polynomial_mono (a : Shape) (s : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    polynomial a s x ≤ polynomial a s y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold polynomial
  gcongr

theorem macs_mono (a : Shape) (s : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    macs a s j ≤ macs a s k := by
  rw [macs_closed, macs_closed]
  gcongr

variable {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
  {p : ℕ → X → A} {k : ℕ} {b D : ℝ}

/-- A cap refers to a common metric on the same aligned population throughout. -/
def Capped (p : ℕ → X → A) (k : ℕ) (b : ℝ) : Prop :=
  ∀ t < k, movement (p t) (p (t+1)) ≤ b

theorem path_cap (h : Capped p k b) : total movement p k ≤ k*b := by
  calc
    _ ≤ ∑ _t ∈ range k, b := sum_le_sum (fun t ht => h t (mem_range.mp ht))
    _ = _ := by simp

/-- Any lower witness of total displacement yields an integer token floor. -/
theorem steps_required (h : Capped p k b) (hb : 0 < b)
    (hd : D ≤ total movement p k) : ⌈D / b⌉₊ ≤ k :=
  Nat.ceil_le.mpr ((div_le_iff₀ hb).mpr (hd.trans (path_cap h)))

/-- Per-sequence work required under the specified dense schedule. This
is a necessity only. Reaching the token floor need not suffice to attain D. -/
theorem required_work (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b)
    (hd : D ≤ total movement p k) : macs a s ⌈D / b⌉₊ ≤ macs a s k :=
  macs_mono a s (steps_required h hb hd)

theorem required_reads (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b)
    (hd : D ≤ total movement p k) : kvReads a s ⌈D / b⌉₊ ≤ kvReads a s k := by
  have hk := steps_required h hb hd
  rw [kv_reads_closed, kv_reads_closed]
  gcongr

theorem required_writes (a : Shape) (h : Capped p k b) (hb : 0 < b)
    (hd : D ≤ total movement p k) : kvWrites a ⌈D / b⌉₊ ≤ kvWrites a k := by
  rw [kv_writes_closed, kv_writes_closed]
  exact Nat.mul_le_mul_left _ (steps_required h hb hd)

theorem profile_work (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b) :
    macs a s ⌈cost (p 0) (p k) / b⌉₊ ≤ macs a s k :=
  required_work a s h hb ((endpoint_cost_le_total p k).trans (total_cost_le_movement p k))

theorem task_work (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b) (q : X → ℝ) :
    macs a s ⌈|error (p 0) q 1 - error (p k) q 1| / b⌉₊ ≤ macs a s k :=
  required_work a s h hb (movement_bound p k q)

/-- A smooth quadratic relaxation of the discrete count. -/
theorem quadratic_floor (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b)
    (hD : 0 ≤ D) (hd : D ≤ total movement p k) :
    polynomial a s (D / b) ≤ (macs a s k : ℝ) := by
  rw [← polynomial_nat]
  exact polynomial_mono a s (div_nonneg hD hb.le) ((div_le_iff₀ hb).mpr (hd.trans (path_cap h)))

/-- 'rate' must bound completed work in the same counting convention per
unit time. Neither a peak FLOP specification nor a sample average alone
proves this hypothesis. -/
theorem time_floor (a : Shape) (s : ℕ) (h : Capped p k b) (hb : 0 < b)
    (hd : D ≤ total movement p k) {rate elapsed : ℝ} (hr : 0 < rate)
    (hcap : (macs a s k : ℝ) ≤ elapsed * rate) :
    (macs a s ⌈D / b⌉₊ : ℝ) / rate ≤ elapsed :=
  (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr (required_work a s h hb hd)).trans hcap)

end ShadeInfo.Decode
