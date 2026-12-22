import DynPath

/-!
# Resource certificates for a path of representations

A trace exposes the primitive events between adjacent observations. Their
costs are counted in natural units. A certificate uses a displacement cap
per event class in a fixed metric. The hardware statements assume upper
bounds on throughput over the same execution interval as the counts.
No calibration or timing assumption is inferred from the observations.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.WorkCost
open Finset Path Lip

variable {X A I : Type*}

/-- Prefixes after the specified length do not enter the certificate or bill. -/
structure Trace (X A I : Type*) where
  len : ℕ → ℕ
  state : ℕ → ℕ → X → A
  kind : ℕ → ℕ → I

/-- Sum arbitrary real-valued charges over actual primitive occurrences. -/
def charge (u : Trace X A I) (n : ℕ) (v : I → ℝ) : ℝ :=
  ∑ t ∈ range n, ∑ j ∈ range (u.len t), v (u.kind t j)

/-- Natural counts, including zero-cost events for the resource in question. -/
def work (u : Trace X A I) (n : ℕ) (c : I → ℕ) : ℕ :=
  ∑ t ∈ range n, ∑ j ∈ range (u.len t), c (u.kind t j)

variable {u : Trace X A I} {n : ℕ} {δ : I → ℝ}

theorem charge_count (u : Trace X A I) (n : ℕ) (c : I → ℕ) :
    charge u n (fun i => (c i : ℝ)) = (work u n c : ℝ) := by
  simp only [charge, work, Nat.cast_sum]

theorem charge_mono {v w : I → ℝ} (h : ∀ i, v i ≤ w i) :
    charge u n v ≤ charge u n w :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

theorem charge_add (u : Trace X A I) (n : ℕ) (v w : I → ℝ) :
    charge u n (fun i => v i + w i) = charge u n v + charge u n w := by
  simp only [charge, sum_add_distrib]

theorem charge_mul (u : Trace X A I) (n : ℕ) (a : ℝ) (v : I → ℝ) :
    charge u n (fun i => a * v i) = a * charge u n v := by
  simp only [charge, mul_sum]

variable [PseudoMetricSpace A] {p : ℕ → X → A}

/-- The caps are required for each event and example, before taking maxima. -/
def Certified (u : Trace X A I) (p : ℕ → X → A) (n : ℕ) (δ : I → ℝ) : Prop :=
  ∀ t < n, u.state t 0 = p t ∧ u.state t (u.len t) = p (t+1) ∧
    ∀ j < u.len t, ∀ x, dist (u.state t j x) (u.state t (j+1) x) ≤ δ (u.kind t j)

theorem primitive_prefix (h : Certified u p n δ) {t : ℕ} (ht : t < n)
    (x : X) {k : ℕ} (hk : k ≤ u.len t) :
    dist (u.state t 0 x) (u.state t k x) ≤
      ∑ j ∈ range k, δ (u.kind t j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    exact (dist_triangle _ (u.state t k x) _).trans
      (add_le_add (ih (Nat.le_of_succ_le hk)) ((h t ht).2.2 k hk x))

variable [Fintype X] [Nonempty X]

theorem movement_charge (h : Certified u p n δ) :
    total movement p n ≤ charge u n δ := by
  refine sum_le_sum fun t ht => ?_
  refine sup'_le _ _ fun x _ => ?_
  have ha := mem_range.mp ht
  have hd := primitive_prefix h ha x (le_refl (u.len t))
  rw [(h t ha).1,(h t ha).2.1] at hd
  exact hd

/-- One-resource estimate, valid when every uncharged class has zero cap. -/
theorem movement_work (h : Certified u p n δ) (c : I → ℕ) (a : ℝ)
    (hc : ∀ i, δ i ≤ a * c i) :
    total movement p n ≤ a * work u n c := by
  have hb := (movement_charge h).trans (charge_mono hc)
  rw [charge_mul,charge_count] at hb
  exact hb

/-- Least admissible multiplier for a finite nonempty class list and positive prices. -/
def speed [Fintype I] [Nonempty I] (δ : I → ℝ) (c : I → ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun i => δ i / (c i : ℝ))

theorem speed_le_iff [Fintype I] [Nonempty I] {c : I → ℕ} (hc : ∀ i, 0 < c i)
    (δ : I → ℝ) (a : ℝ) : speed δ c ≤ a ↔ ∀ i, δ i ≤ a * c i := by
  constructor
  · intro ha i
    apply (div_le_iff₀ (show 0 < (c i : ℝ) by exact_mod_cast hc i)).mp
    exact (le_sup' (fun j => δ j / (c j : ℝ)) (mem_univ i)).trans ha
  · intro h
    exact sup'_le _ _ fun i _ =>
      (div_le_iff₀ (show 0 < (c i : ℝ) by exact_mod_cast hc i)).mpr (h i)

theorem work_chain [Fintype I] [Nonempty I] (h : Certified u p n δ)
    (c : I → ℕ) (hc : ∀ i, 0 < c i) (q : X → ℝ) :
    |error (p 0) q 1 - error (p n) q 1| ≤ total cost p n ∧
    total cost p n ≤ total movement p n ∧
    total movement p n ≤ speed δ c * work u n c :=
  ⟨path_bound p n q, total_cost_le_movement p n,
    movement_work h c _ ((speed_le_iff hc δ _).mp le_rfl)⟩

/-- Arithmetic-only and transfer-only events can coexist. -/
theorem two_resources (h : Certified u p n δ) (f b : I → ℕ) (α β : ℝ)
    (hc : ∀ i, δ i ≤ α * f i + β * b i) :
    total movement p n ≤ α * work u n f + β * work u n b := by
  have hb := (movement_charge h).trans (charge_mono hc)
  rw [charge_add,charge_mul,charge_mul,charge_count,charge_count] at hb
  exact hb

/-- Throughput assumptions apply to the entire trace; operations and transfers
can overlap. The third term can be used without knowing the two totals if
the event certificate and hardware limits have been established. -/
theorem hardware_time (h : Certified u p n δ) (f b : I → ℕ)
    {α β R S T : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hc : ∀ i, δ i ≤ α * f i + β * b i)
    (hr : 0 < R) (hs : 0 < S) (hd : 0 < α * R + β * S)
    (hf : (work u n f : ℝ) ≤ R * T) (hm : (work u n b : ℝ) ≤ S * T) :
    max (max ((work u n f : ℝ) / R) ((work u n b : ℝ) / S))
      (total movement p n / (α * R + β * S)) ≤ T := by
  refine max_le (max_le ((div_le_iff₀ hr).mpr (by rwa [mul_comm T]))
    ((div_le_iff₀ hs).mpr (by rwa [mul_comm T]))) ((div_le_iff₀ hd).mpr ?_)
  calc
    _ ≤ α * work u n f + β * work u n b := two_resources h f b α β hc
    _ ≤ α * (R * T) + β * (S * T) :=
      add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hm hb)
    _ = T * (α * R + β * S) := by ring


/-- With both counts known, the geometry-only time bound is already implied
by the ordinary two resource bounds. It is a substitute, never a surcharge. -/
theorem hardware_dominance (h : Certified u p n δ) (f b : I → ℕ)
    {α β R S : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hc : ∀ i, δ i ≤ α * f i + β * b i)
    (hr : 0 < R) (hs : 0 < S) (hd : 0 < α * R + β * S) :
    total movement p n / (α * R + β * S) ≤
      max ((work u n f : ℝ) / R) ((work u n b : ℝ) / S) := by
  let t := max ((work u n f : ℝ) / R) ((work u n b : ℝ) / S)
  have hf : (work u n f : ℝ) ≤ R * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp (le_max_left _ _)
  have hm : (work u n b : ℝ) ≤ S * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp (le_max_right _ _)
  exact (max_le_iff.mp (hardware_time h f b ha hb hc hr hs hd hf hm)).2

/-- Integer work bound with any positive certified multiplier. -/
theorem rounded_work (h : Certified u p n δ) (c : I → ℕ) {a : ℝ}
    (ha : 0 < a) (hc : ∀ i, δ i ≤ a * c i) :
    ⌈total movement p n / a⌉₊ ≤ work u n c := by
  rw [Nat.ceil_le, div_le_iff₀ ha, mul_comm]
  exact movement_work h c _ hc

/-- At the first step the two states at ±1 move to ±(1+r). -/
def twoPoints (r : ℝ) (t : ℕ) (x : Bool) : ℝ :=
  let a := if t = 0 then 1 else 1 + r
  if x then a else -a

/-- One jump followed by stationary events, all charged at unit price. -/
def padded (r : ℝ) (N : ℕ) : Trace Bool ℝ Unit :=
  ⟨fun _ => N, fun _ => twoPoints r, fun _ _ => ()⟩

theorem padded_certified (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (hn : 0 < N) :
    Certified (padded r N) (twoPoints r) 1 (fun _ => r) := by
  intro t ht
  have ht0 : t = 0 := by omega
  subst t
  refine ⟨rfl,?_,?_⟩
  · ext x
    simp [padded,twoPoints,hn.ne']
  · intro j _ x
    by_cases hj : j = 0
    · subst j
      cases x <;> simp [padded,twoPoints,Real.dist_eq,abs_le,hr]
    · simpa [padded,twoPoints,hj] using hr

theorem padded_work (r : ℝ) (N : ℕ) :
    work (padded r N) 1 (fun _ => 1) = N := by
  simp [work,padded]

theorem padded_geometry (r : ℝ) (hr : 0 ≤ r) :
    total cost (twoPoints r) 1 = r ∧ total movement (twoPoints r) 1 = r := by
  have h₁ : r ≤ total cost (twoPoints r) 1 := by
    have hx := pairGain_le (twoPoints r 0) (twoPoints r 1) false true
    have hg : pairGain (twoPoints r 0) (twoPoints r 1) false true = r := by
      simp only [pairGain, Real.dist_eq, twoPoints, one_ne_zero, if_false, if_true,
        Bool.false_eq_true]
      rw [abs_of_nonpos (by linarith : -(1 + r) - (1 + r) ≤ 0),
        abs_of_nonpos (by norm_num : (-1:ℝ) - 1 ≤ 0)]
      ring
    rw [hg] at hx
    simpa [total,cost] using hx.trans (le_max_left _ (expansion (twoPoints r 1) (twoPoints r 0)))
  have h₂ := total_cost_le_movement (twoPoints r) 1
  have h₃ : total movement (twoPoints r) 1 ≤ r := by
    have h := movement_work (padded_certified r hr 1 one_pos) (fun _ => 1) r
      (fun _ => by simp)
    simpa only [padded_work, Nat.cast_one,mul_one] using h
  exact ⟨le_antisymm (h₂.trans h₃) h₁,le_antisymm h₃ (h₁.trans h₂)⟩

/-- Every positive natural cost is possible for the very same coarse path.
Taking N=1 allows arbitrary movement if no uniform jump cap is prescribed.
Taking fixed r and arbitrary N rules out bounding actual work from above
from these observations, even at a common jump cap. -/
theorem arbitrary_cost (r : ℝ) (hr : 0 ≤ r) (N : ℕ) (hn : 0 < N) :
    ∃ v : Trace Bool ℝ Unit, Certified v (twoPoints r) 1 (fun _ => r) ∧
      work v 1 (fun _ => 1) = N ∧ total cost (twoPoints r) 1 = r ∧
      total movement (twoPoints r) 1 = r :=
  ⟨padded r N,padded_certified r hr N hn,padded_work r N,padded_geometry r hr⟩

end ShadeInfo.WorkCost
