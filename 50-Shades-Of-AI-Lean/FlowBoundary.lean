import InfoEntropy

/-!
# Boundary balances and transport prices in a finite volume model

One time interval is absorbed into the currents, sources and boundary
exchanges. A positive internal current f i j leaves cell i for j.
An antisymmetric current records net transfer, so summing absolute values
over both orientations of an edge requires a factor of one half. For a
cut we sum only the outward orientation. No nonnegativity of the inventory
is needed, so the balances also apply to signed tracer differences.

The work functional below prices transported inventory. Opposing physical
shipments that cancel in their net current may cost more. No conversion
from this price to hardware operations is presumed.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowBoundary
open Finset
open scoped Classical

variable {I : Type*}

/-- Positive net exchange adds to the inventory of the cell. -/
def exchange (source inflow outflow : I → ℝ) (i : I) : ℝ :=
  source i + inflow i - outflow i

def Skew (f : I → I → ℝ) : Prop := ∀ i j, f i j = - f j i

variable [Fintype I]

/-- A signed cell balance over a single interval. -/
def Balance (p r : I → ℝ) (f : I → I → ℝ) (g : I → ℝ) : Prop :=
  ∀ i, r i - p i = g i - ∑ j, f i j

/-- Net current across the internal boundary of R, outward positive. -/
def cut (R : Finset I) (f : I → I → ℝ) : ℝ :=
  ∑ i ∈ R, ∑ j ∈ Rᶜ, f i j

variable {p r g : I → ℝ} {f c : I → I → ℝ}

omit [Fintype I] in
theorem interior_cancel (R : Finset I) (hf : Skew f) :
    (∑ i ∈ R, ∑ j ∈ R, f i j) = 0 := by
  have h : (∑ i ∈ R, ∑ j ∈ R, f i j) = -(∑ i ∈ R, ∑ j ∈ R, f i j) := by
    calc
      _ = ∑ i ∈ R, ∑ j ∈ R, - f j i :=
        sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hf i j))
      _ = _ := by rw [sum_comm]; simp only [sum_neg_distrib]
  linarith only [h]

theorem divergence_cut (R : Finset I) (hf : Skew f) :
    (∑ i ∈ R, ∑ j, f i j) = cut R f := by
  calc
    _ = ∑ i ∈ R, ((∑ j ∈ R, f i j) + ∑ j ∈ Rᶜ, f i j) :=
      sum_congr rfl (fun i _ => (sum_add_sum_compl R (f i)).symm)
    _ = _ := by rw [sum_add_distrib, interior_cancel R hf, zero_add]; rfl

theorem region_balance (R : Finset I) (hf : Skew f) (h : Balance p r f g) :
    (∑ i ∈ R, r i) - ∑ i ∈ R, p i = (∑ i ∈ R, g i) - cut R f := by
  rw [← sum_sub_distrib, ← divergence_cut R hf, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => h i)

theorem whole_balance (hf : Skew f) (h : Balance p r f g) :
    (∑ i, r i) - ∑ i, p i = ∑ i, g i := by
  simpa [cut] using region_balance univ hf h

theorem open_balance (source inflow outflow : I → ℝ)
    (hf : Skew f) (h : Balance p r f (exchange source inflow outflow)) :
    (∑ i, r i) - ∑ i, p i =
    (∑ i, source i) + (∑ i, inflow i) - ∑ i, outflow i := by
  simpa only [exchange, sum_add_distrib, sum_sub_distrib] using whole_balance hf h

theorem closed_conservation (hf : Skew f) (h : Balance p r f (fun _ => 0)) :
    (∑ i, r i) = ∑ i, p i := by
  exact sub_eq_zero.mp (by simpa using whole_balance hf h)

theorem sealed_region (R : Finset I) (hf : Skew f) (h : Balance p r f g)
    (hs : ∀ i ∈ R, ∀ j ∉ R, f i j = 0) :
    (∑ i ∈ R, r i) - ∑ i ∈ R, p i = ∑ i ∈ R, g i := by
  have hc : cut R f = 0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => hs i hi j (mem_compl.mp hj)))
  rw [region_balance R hf h, hc, sub_zero]

theorem cut_cap (R : Finset I) (hc : ∀ i ∈ R, ∀ j ∉ R, |f i j| ≤ c i j) :
    |cut R f| ≤ cut R c := by
  unfold cut
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => hc i hi j (mem_compl.mp hj)))

/-- Weighted readout of the inventory, including signed test functions. -/
def moment (φ p : I → ℝ) : ℝ := ∑ i, φ i * p i

/-- Total cost of net flow at edge prices ℓ. -/
def work (ℓ f : I → I → ℝ) : ℝ := (∑ i, ∑ j, ℓ i j * |f i j|) / 2

theorem weak_balance (φ : I → ℝ) (hf : Skew f) (h : Balance p r f g) :
    moment φ r - moment φ p - moment φ g =
      (∑ i, ∑ j, (φ j - φ i) * f i j) / 2 := by
  have hs : (∑ i, ∑ j, φ j * f i j) = -(∑ i, ∑ j, φ i * f i j) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hf j i, mul_neg]
  have hl : moment φ r - moment φ p - moment φ g = -(∑ i, ∑ j, φ i * f i j) := by
    unfold moment
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_sub, h i, ← mul_sum]
    ring
  simp only [sub_mul, sum_sub_distrib]
  linarith only [hs,hl]

theorem potential_bound (φ : I → ℝ) (ℓ : I → I → ℝ) (hf : Skew f)
    (h : Balance p r f g) (hl : ∀ i j, f i j ≠ 0 → |φ j - φ i| ≤ ℓ i j) :
    |moment φ r - moment φ p - moment φ g| ≤ work ℓ f := by
  rw [weak_balance φ hf h, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num), work]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  by_cases h0 : f i j = 0
  · simp [h0]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hl i j h0) (abs_nonneg _)

variable {n : ℕ} {P G : ℕ → I → ℝ} {F : ℕ → I → I → ℝ}

/-- Only exchanges over the realized time intervals are subtracted. -/
theorem path_cut (R : Finset I)
    (hf : ∀ t < n, Skew (F t)) (h : ∀ t < n, Balance (P t) (P (t+1)) (F t) (G t)) :
    (∑ i ∈ R, P n i) - (∑ i ∈ R, P 0 i) - (∑ t ∈ range n, ∑ i ∈ R, G t i) =
      -(∑ t ∈ range n, cut R (F t)) := by
  have ha := sum_congr (s₁ := range n) rfl
    (fun t ht => region_balance R (hf t (mem_range.mp ht)) (h t (mem_range.mp ht)))
  rw [sum_range_sub (fun k => ∑ i ∈ R, P k i), sum_sub_distrib] at ha
  linarith only [ha]

theorem path_capacity (R : Finset I)
    (hf : ∀ t < n, Skew (F t)) (h : ∀ t < n, Balance (P t) (P (t+1)) (F t) (G t))
    (hc : ∀ t < n, ∀ i ∈ R, ∀ j ∉ R, |F t i j| ≤ c i j) :
    |(∑ i ∈ R, P n i) - (∑ i ∈ R, P 0 i) - (∑ t ∈ range n, ∑ i ∈ R, G t i)| ≤
      n * cut R c := by
  rw [path_cut R hf h,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ range n, cut R c :=
      sum_le_sum (fun t ht => cut_cap R (hc t (mem_range.mp ht)))
    _ = _ := by simp

theorem steps_required (R : Finset I)
    (hf : ∀ t < n, Skew (F t)) (h : ∀ t < n, Balance (P t) (P (t+1)) (F t) (G t))
    (hc : ∀ t < n, ∀ i ∈ R, ∀ j ∉ R, |F t i j| ≤ c i j) (hp : 0 < cut R c) :
    ⌈|(∑ i ∈ R, P n i) - (∑ i ∈ R, P 0 i) - (∑ t ∈ range n, ∑ i ∈ R, G t i)| /
      cut R c⌉₊ ≤ n :=
  Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr (path_capacity R hf h hc))

theorem path_potential (φ : I → ℝ) (ℓ : I → I → ℝ)
    (hf : ∀ t < n, Skew (F t)) (h : ∀ t < n, Balance (P t) (P (t+1)) (F t) (G t))
    (hl : ∀ t < n, ∀ i j, F t i j ≠ 0 → |φ j - φ i| ≤ ℓ i j) :
    |moment φ (P n) - moment φ (P 0) - ∑ t ∈ range n, moment φ (G t)| ≤
      ∑ t ∈ range n, work ℓ (F t) := by
  have ha : moment φ (P n) - moment φ (P 0) - ∑ t ∈ range n, moment φ (G t) =
      ∑ t ∈ range n, (moment φ (P (t+1)) - moment φ (P t) - moment φ (G t)) := by
    rw [sum_sub_distrib, sum_range_sub (fun k => moment φ (P k))]
  rw [ha]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun t ht =>
      potential_bound φ ℓ (hf t (mem_range.mp ht)) (h t (mem_range.mp ht))
        (hl t (mem_range.mp ht))))

end ShadeInfo.FlowBoundary
