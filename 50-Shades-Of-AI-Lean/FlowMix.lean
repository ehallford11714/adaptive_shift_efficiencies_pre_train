import InfoEntropy

/-!
# A finite transport identity for the accessibility of a signed signal

At each site z is a conditional mean. A common stochastic routing rule for
all labels transports carrier mass and signed tracer mass. Posteriors on
empty destination sites need not be specified uniquely. Energy is a
squared-score quantity, not Shannon entropy.

An aperture gives the probability of observing a site, with zero used
when the sensor is closed. Different source and destination types allow
a change in resolution, moving sensors and extra boundary states.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowMix
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- One conservative step, with source weights m, signed means z,
routing probabilities T and destination weights n, means u. -/
structure Step (m z : I → ℝ) (T : I → J → ℝ) (n u : J → ℝ) : Prop where
  source : ∀ i, 0 ≤ m i
  routing : ∀ i j, 0 ≤ T i j
  rows : ∀ i, ∑ j, T i j = 1
  carrier : ∀ j, ∑ i, m i * T i j = n j
  tracer : ∀ j, ∑ i, m i * T i j * z i = n j * u j

/-- Global quadratic score relative to the zero predictor. -/
def energy (m z : I → ℝ) : ℝ := ∑ i, m i * (z i)^2

/-- The part of this score available through an aperture. -/
def access (m z a : I → ℝ) : ℝ := ∑ i, m i * a i * (z i)^2

/-- Net arrival of previously readable squared signal before averaging. -/
def influx (m z : I → ℝ) (T : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * T i j * (b j - a i) * (z i)^2

/-- Loss of quadratic score when incoming contributions become indistinguishable. -/
def mixing (m z : I → ℝ) (T : I → J → ℝ) (u b : J → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * T i j * b j * (z i - u j)^2

/-- Resource units are chosen by assigning a cost to each transfer. -/
def work (m : I → ℝ) (T c : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, m i * T i j * c i j

variable {m z : I → ℝ} {T : I → J → ℝ} {n u : J → ℝ}

/-- The conditional mean is chosen as zero at empty destinations. -/
theorem canonical_step (hm : ∀ i, 0 ≤ m i) (ht : ∀ i j, 0 ≤ T i j)
    (hr : ∀ i, ∑ j, T i j = 1) (z : I → ℝ) :
    Step m z T (fun j => ∑ i, m i * T i j)
      (fun j => (∑ i, m i * T i j * z i) / ∑ i, m i * T i j) := by
  refine ⟨hm, ht, hr, fun _ => rfl, ?_⟩
  intro j
  by_cases he : ∑ i, m i * T i j = 0
  · have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hm i) (ht i j))).mp he
    rw [he, zero_mul]
    exact sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
  · exact (mul_div_cancel₀ _ he).symm

theorem edge_nonneg (h : Step m z T n u) (i : I) (j : J) :
    0 ≤ m i * T i j := mul_nonneg (h.source i) (h.routing i j)

theorem dest_nonneg (h : Step m z T n u) (j : J) : 0 ≤ n j := by
  rw [← h.carrier j]
  exact sum_nonneg fun i _ => edge_nonneg h i j

theorem weighted_rows (h : Step m z T n u) (f : I → ℝ) :
    (∑ i, ∑ j, m i * T i j * f i) = ∑ i, m i * f i := by
  apply sum_congr rfl
  intro i _
  rw [← sum_mul, ← mul_sum, h.rows, mul_one]

theorem mass_conserved (h : Step m z T n u) : ∑ j, n j = ∑ i, m i := by
  simp only [← h.carrier]
  rw [sum_comm]
  simpa only [mul_one] using weighted_rows h (fun _ => 1)

theorem signal_conserved (h : Step m z T n u) :
    (∑ j, n j * u j) = ∑ i, m i * z i := by
  simp only [← h.tracer]
  rw [sum_comm]
  exact weighted_rows h z

/-- Empty sites cannot support a meaningful pointwise claim about u. -/
theorem mean_bounded (h : Step m z T n u) (hz : ∀ i, |z i| ≤ 1)
    {j : J} (hj : 0 < n j) : |u j| ≤ 1 := by
  apply le_of_mul_le_mul_left _ hj
  rw [← abs_of_pos hj, ← abs_mul, abs_of_pos hj, ← h.tracer, mul_one, ← h.carrier]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (edge_nonneg h i j)]
  exact mul_le_of_le_one_right (edge_nonneg h i j) (hz i)

/-- Within a destination site, the drop equals the weighted squared
deviation of the inputs from their transported mean. -/
theorem cell_balance (h : Step m z T n u) (j : J) :
    (∑ i, m i * T i j * (z i - u j)^2) =
      (∑ i, m i * T i j * (z i)^2) - n j * (u j)^2 := by
  calc
    _ = ∑ i, (m i * T i j * (z i)^2 - m i * T i j * z i * (2*u j)
          + m i * T i j * (u j)^2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h.tracer, h.carrier]
      ring

/-- The incoming-pair expression uses only pre-mixing contrasts. The
non-divided form includes destinations of zero mass. -/
theorem pairwise_mixing (h : Step m z T n u) (j : J) :
    (∑ i, ∑ k, (m i * T i j) * (m k * T k j) * (z i - z k)^2) =
      2 * n j * (∑ i, m i * T i j * (z i - u j)^2) := by
  let V := ∑ i, m i * T i j * (z i - u j)^2
  have hc : (∑ k, m k * T k j * (z k - u j)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.tracer, h.carrier, sub_self]
  have hi (i : I) :
      (∑ k, (m i * T i j) * (m k * T k j) * (z i - z k)^2) =
        (m i * T i j * (z i - u j)^2) * n j + (m i * T i j) * V := by
    calc
      _ = ∑ k, ((m i * T i j * (z i - u j)^2) * (m k * T k j)
        + (m i * T i j) * (m k * T k j * (z k - u j)^2)
        - (2 * m i * T i j * (z i - u j)) * (m k * T k j * (z k - u j))) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
          h.carrier, hc, mul_zero, sub_zero]
  simp only [hi, sum_add_distrib, ← sum_mul, h.carrier]
  change V * n j + n j * V = 2 * n j * V
  ring

theorem energy_balance (h : Step m z T n u) :
    energy m z - energy n u = ∑ i, ∑ j, m i * T i j * (z i - u j)^2 := by
  rw [sum_comm, show (∑ j, ∑ i, m i * T i j * (z i - u j)^2) =
      ∑ j, ((∑ i, m i * T i j * (z i)^2) - n j * (u j)^2) from
      sum_congr rfl fun j _ => cell_balance h j, sum_sub_distrib, sum_comm]
  exact congrArg (fun s => s - energy n u) (weighted_rows h (fun i => (z i)^2)).symm

theorem energy_le (h : Step m z T n u) : energy n u ≤ energy m z := by
  rw [← sub_nonneg, energy_balance h]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (edge_nonneg h i j) (sq_nonneg _)

theorem energy_eq_iff (h : Step m z T n u) :
    energy m z = energy n u ↔ ∀ i j, 0 < m i * T i j → z i = u j := by
  have hpos (i : I) (j : J) : 0 ≤ m i * T i j * (z i - u j)^2 :=
    mul_nonneg (edge_nonneg h i j) (sq_nonneg _)
  rw [← sub_eq_zero, energy_balance h,
    sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hpos i j)]
  constructor
  · intro he i j hp
    have hzero := (sum_eq_zero_iff_of_nonneg (fun k _ => hpos i k)).mp
      (he i (mem_univ i)) j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hp.ne'))
  · intro hg i _
    apply sum_eq_zero
    intro j _
    rcases (edge_nonneg h i j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [hg i j hp, sub_self]; ring

theorem aperture_balance (h : Step m z T n u) (a : I → ℝ) (b : J → ℝ) :
    access n u b - access m z a = influx m z T a b - mixing m z T u b := by
  have ha : access m z a = ∑ i, ∑ j, m i * T i j * (a i * (z i)^2) := by
    simpa only [access, mul_assoc] using (weighted_rows h (fun i => a i * (z i)^2)).symm
  have hb : access n u b =
      ∑ j, ((∑ i, m i * T i j * (z i)^2) -
        ∑ i, m i * T i j * (z i - u j)^2) * b j := by
    apply sum_congr rfl
    intro j _
    rw [cell_balance h j]
    ring
  rw [ha, hb]
  simp only [← sum_sub_distrib, sum_mul, sum_sub_distrib, sub_mul]
  unfold influx mixing
  simp only [sum_comm (s := univ (α := J)) (t := univ (α := I))]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem mixing_nonneg (h : Step m z T n u) {b : J → ℝ} (hb : ∀ j, 0 ≤ b j) :
    0 ≤ mixing m z T u b :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (edge_nonneg h i j) (hb j)) (sq_nonneg _)

theorem profitable_iff (h : Step m z T n u) (a : I → ℝ) (b : J → ℝ) (price : ℝ) :
    price < access n u b - access m z a ↔
      mixing m z T u b + price < influx m z T a b := by
  rw [aperture_balance h]
  constructor <;> intro hh <;> linarith only [hh]

/-- Costs can represent distances when the aperture has a Lipschitz bound.
For a moving sensor the premise also has to pay for changing the aperture. -/
theorem gain_work (h : Step m z T n u) (a : I → ℝ) (b : J → ℝ)
    (hz : ∀ i, |z i| ≤ 1) (c : I → J → ℝ) {L : ℝ}
    (hc : ∀ i j, 0 ≤ L * c i j) (hl : ∀ i j, b j - a i ≤ L * c i j) :
    access n u b - access m z a + mixing m z T u b ≤ L * work m T c := by
  rw [aperture_balance h, sub_add_cancel, influx, work, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hs : (z i)^2 ≤ 1 := by
    have hh := abs_le.mp (hz i)
    nlinarith
  calc
    _ ≤ m i * T i j * (L * c i j) * (z i)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hl i j) (edge_nonneg h i j)) (sq_nonneg _)
    _ ≤ m i * T i j * (L * c i j) :=
      mul_le_of_le_one_right (mul_nonneg (edge_nonneg h i j) (hc i j)) hs
    _ = _ := by ring

/-- Expected squared loss for a sign-valued target with conditional mean z.
At i the sensor observes the site with probability a i and otherwise emits 0. -/
def sensorRisk (m z a g : I → ℝ) : ℝ :=
  ∑ i, m i * (a i * (1 - 2 * z i * g i + (g i)^2) + (1 - a i))

theorem risk_decomposition (m z a g : I → ℝ) :
    sensorRisk m z a g = (∑ i, m i) - access m z a +
        ∑ i, m i * a i * (g i - z i)^2 := by
  simp only [sensorRisk, access, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem best_sensor (m z a : I → ℝ) (hm : ∀ i, 0 ≤ m i) (ha : ∀ i, 0 ≤ a i) :
    IsLeast (Set.range fun g => sensorRisk m z a g) ((∑ i, m i) - access m z a) := by
  constructor
  · use z
    simp [risk_decomposition]
  · rintro _ ⟨g, rfl⟩
    dsimp only
    rw [risk_decomposition]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hm i) (ha i)) (sq_nonneg _))

end ShadeInfo.FlowMix
