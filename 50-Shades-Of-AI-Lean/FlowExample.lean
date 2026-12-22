import FlowMix

/-!
# Opposite changes in global and local predictive utility

The two equiprobable origins each identify a sign, but neither is visible.
The destination is a pair (visible, site index). With probability a a
packet enters the visible pair, with a symmetric crossover probability e.
Otherwise it remains in its original hidden site. Sign is conserved on the
packet, and the crossover changes its site only. An erasure of the hidden
pair is uninformative because visibility is independent of sign.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowExample
open FlowMix

abbrev Site := Bool × Bool
def mass (_ : Bool) : ℝ := 1/2
def sign (i : Bool) : ℝ := if i then 1 else -1
def closed (_ : Bool) : ℝ := 0
def sensor (j : Site) : ℝ := if j.1 then 1 else 0

/-- Probability of destination j conditional on source site i. -/
def kernel (a e : ℝ) (i : Bool) (j : Site) : ℝ :=
  if j.1 then a * (if j.2 = i then 1-e else e)
  else if j.2 = i then 1-a else 0

def dest (a : ℝ) (j : Site) : ℝ :=
  if j.1 then a/2 else (1-a)/2

/-- The conditional sign mean, arbitrary on sites of zero mass. -/
def mean (e : ℝ) (j : Site) : ℝ :=
  if j.1 then (1-2*e) * sign j.2 else sign j.2

theorem valid {a e : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1) :
    Step mass sign (kernel a e) (dest a) (mean e) := by
  constructor
  · intro i
    norm_num [mass]
  · intro i j
    unfold kernel
    split
    · apply mul_nonneg ha
      split
      · exact sub_nonneg.mpr he'
      · exact he
    · split
      · exact sub_nonneg.mpr ha'
      · exact le_rfl
  · intro i
    cases i <;> simp [kernel, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  · rintro ⟨b,i⟩
    cases b <;> cases i <;> simp [mass, kernel, dest, Fintype.sum_bool] <;> ring
  · rintro ⟨b,i⟩
    cases b <;> cases i <;> simp [mass, kernel, dest, sign, mean, Fintype.sum_bool] <;> ring

theorem mass_one : ∑ i, mass i = 1 := by norm_num [mass, Fintype.sum_bool]

theorem initial : energy mass sign = 1 ∧ access mass sign closed = 0 := by
  norm_num [energy, mass, sign, closed, access, Fintype.sum_bool]

theorem erasure_balance (a e : ℝ) :
    (∑ j, dest a j * (1-sensor j) * mean e j) = 0 := by
  simp [dest, sensor, mean, sign, Fintype.sum_prod_type, Fintype.sum_bool]

theorem global_score (a e : ℝ) :
    energy (dest a) (mean e) = 1 - 4*a*e*(1-e) := by
  simp [energy, dest, mean, sign, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem local_score (a e : ℝ) :
    access (dest a) (mean e) sensor = a*(1-2*e)^2 := by
  simp [access, dest, mean, sign, sensor, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem arrival (a e : ℝ) : influx mass sign (kernel a e) closed sensor = a := by
  simp [influx, closed, sensor, mass, sign, kernel, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem lost (a e : ℝ) : mixing mass sign (kernel a e) (mean e) sensor = 4*a*e*(1-e) := by
  simp [mixing, sensor, mass, sign, kernel, mean, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Unit charge for entry to the visible sites and zero for staying in place. -/
theorem transfer_work (a e : ℝ) : work mass (kernel a e) (fun _ j => sensor j) = a := by
  simp [work, mass, kernel, sensor, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem efficiency {a : ℝ} (ha : 0 < a) (e : ℝ) :
    (access (dest a) (mean e) sensor - access mass sign closed) /
      work mass (kernel a e) (fun _ j => sensor j) = (1-2*e)^2 := by
  rw [initial.2, sub_zero, local_score, transfer_work, mul_div_cancel_left₀ _ ha.ne']

theorem opposite {a e : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < e)
    (he' : e < 1) (hne : e ≠ 1/2) :
    Step mass sign (kernel a e) (dest a) (mean e) ∧
    energy (dest a) (mean e) < energy mass sign ∧
    access mass sign closed < access (dest a) (mean e) sensor := by
  refine ⟨valid ha.le ha' he.le he'.le, ?_, ?_⟩
  · rw [initial.1, global_score]
    exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (by norm_num) ha) he) (sub_pos.mpr he'))
  · rw [initial.2, local_score]
    exact mul_pos ha (sq_pos_of_ne_zero (by intro h; apply hne; linarith))

theorem half_quarter :
    Step mass sign (kernel (1/2) (1/4)) (dest (1/2)) (mean (1/4)) ∧
    energy (dest (1/2)) (mean (1/4)) = 5/8 ∧
    access (dest (1/2)) (mean (1/4)) sensor = 1/8 ∧
    energy (dest (1/2)) (mean (1/4)) < energy mass sign ∧
    access mass sign closed < access (dest (1/2)) (mean (1/4)) sensor := by
  have h := opposite (a := 1/2) (e := 1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, by norm_num [global_score], by norm_num [local_score], h.2⟩

end ShadeInfo.FlowExample
