import SharpBasic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite conditional log loss, with support conditions

All logs in this file are natural. Rows index observed readings, columns
index task outcomes. Nonnegative tables need not have strictly positive
cells or rows. The risk and excess infima exclude decoders giving zero
probability to an event of positive mass. This lets the proof stay in ℝ
without assigning any finite risk to an impossible prediction.
-/

set_option autoImplicit false
noncomputable section

namespace ShadeInfo.LogLoss
open Finset
variable {A Y : Type*} [Fintype A] [Fintype Y]

/-- Marginal weight of a reading. -/
def marginal (W : A → Y → ℝ) (a : A) : ℝ := ∑ y, W a y

/-- Posterior on occupied rows. Empty rows use the zero vector. -/
def posterior (W : A → Y → ℝ) (a : A) (y : Y) : ℝ := W a y / marginal W a

/-- Only occupied rows require a probability vector. -/
structure Valid (W R : A → Y → ℝ) : Prop where
  nonneg : ∀ a y, 0 ≤ R a y
  rows : ∀ a, 0 < marginal W a → ∑ y, R a y = 1
  support : ∀ a y, 0 < W a y → 0 < R a y

def loss (W R : A → Y → ℝ) : ℝ :=
  ∑ a, ∑ y, -(W a y) * Real.log (R a y)

def conditional (W : A → Y → ℝ) : ℝ := loss W (posterior W)

/-- The reading-mass-weighted sum of the row KL divergences. -/
def weightedKL (W R : A → Y → ℝ) : ℝ :=
  ∑ a, ∑ y, W a y * Real.log (posterior W a y / R a y)

variable {W R : A → Y → ℝ}

omit [Fintype A] in
theorem marginal_nonneg (hw : ∀ a y, 0 ≤ W a y) (a : A) : 0 ≤ marginal W a :=
  sum_nonneg fun y _ => hw a y

omit [Fintype A] in
theorem marginal_pos (hw : ∀ a y, 0 ≤ W a y) (a : A) (y : Y) (hy : 0 < W a y) :
    0 < marginal W a :=
  hy.trans_le (single_le_sum (s := univ) (f := W a) (fun k _ => hw a k) (mem_univ y))

omit [Fintype A] in
theorem valid_posterior (hw : ∀ a y, 0 ≤ W a y) : Valid W (posterior W) where
  nonneg a y := div_nonneg (hw a y) (marginal_nonneg hw a)
  rows a ha := by
    unfold posterior
    rw [← sum_div]
    exact div_self ha.ne'
  support a y hy := div_pos hy (marginal_pos hw a y hy)

/-- The pointwise logarithmic identity is invoked only at positive-mass cells. -/
theorem decomposition (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    loss W R = conditional W + weightedKL W R := by
  unfold conditional loss weightedKL
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (hw a y).eq_or_lt with h|h
  · simp [← h]
  · rw [Real.log_div ((valid_posterior hw).support a y h).ne' (hr.support a y h).ne']
    ring

/-- A scalar remainder with minimum zero at equality, including the boundary. -/
def remainder (x z : ℝ) := x * Real.log (x/z) - x + z

theorem remainder_strict {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hs : 0 < x → 0 < z) (hne : x ≠ z) : 0 < remainder x z := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa [remainder] using hz.lt_of_ne hne
  have hp := hs h
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hp h)
    (mt (div_eq_one_iff_eq h.ne').mp (Ne.symm hne))
  have hm := mul_lt_mul_of_pos_left hlt h
  rw [mul_sub, mul_div_cancel₀ z h.ne', mul_one, Real.log_div hp.ne' h.ne'] at hm
  rw [remainder, Real.log_div h.ne' hp.ne']
  linarith

theorem remainder_self (x : ℝ) : remainder x x = 0 := by
  by_cases h : x = 0
  · simp [h, remainder]
  · simp [remainder, div_self h]

theorem remainder_nonneg {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hs : 0 < x → 0 < z) : 0 ≤ remainder x z := by
  by_cases h : x = z
  · rw [h, remainder_self]
  · exact (remainder_strict hx hz hs h).le

theorem remainder_zero_iff {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hs : 0 < x → 0 < z) : remainder x z = 0 ↔ x = z :=
  ⟨fun he => by_contra fun hn => (remainder_strict hx hz hs hn).ne' he,
    fun he => he ▸ remainder_self _⟩

/-- Within each row the linear correction to the logarithm sums to zero. -/
theorem weightedKL_remainders (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    weightedKL W R = ∑ a, ∑ y, remainder (W a y) (marginal W a * R a y) := by
  refine sum_congr rfl fun a _ => ?_
  have hs : marginal W a * ∑ y, R a y = marginal W a := by
    rcases (marginal_nonneg hw a).eq_or_lt with h|h
    · simp [← h]
    · rw [hr.rows a h, mul_one]
  simp only [remainder, posterior]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs]
  change _ = _ - marginal W a + marginal W a
  rw [sub_add_cancel]
  exact sum_congr rfl fun y _ => by rw [div_div]

omit [Fintype A] in
theorem cell_nonneg (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) (a : A) (y : Y) :
    0 ≤ remainder (W a y) (marginal W a * R a y) :=
  remainder_nonneg (hw a y) (mul_nonneg (marginal_nonneg hw a) (hr.nonneg a y))
    (fun hy => mul_pos (marginal_pos hw a y hy) (hr.support a y hy))

theorem gibbs (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    0 ≤ weightedKL W R := by
  rw [weightedKL_remainders hw hr]
  exact sum_nonneg fun a _ => sum_nonneg fun y _ => cell_nonneg hw hr a y

theorem gibbs_eq_iff (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    weightedKL W R = 0 ↔ ∀ a, 0 < marginal W a → ∀ y, R a y = posterior W a y := by
  rw [weightedKL_remainders hw hr, sum_eq_zero_iff_of_nonneg
    (fun a _ => sum_nonneg fun y _ => cell_nonneg hw hr a y)]
  constructor
  · intro hall a ha y
    have hcell := (sum_eq_zero_iff_of_nonneg
      (fun y _ => cell_nonneg hw hr a y)).mp (hall a (mem_univ a)) y (mem_univ y)
    have hzero := (remainder_zero_iff (hw a y)
      (mul_nonneg (marginal_nonneg hw a) (hr.nonneg a y))
      (fun hy => mul_pos ha (hr.support a y hy))).mp hcell
    exact (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans hzero.symm)
  · intro heq a _
    refine sum_eq_zero fun y _ => ?_
    rcases (marginal_nonneg hw a).eq_or_lt with h|h
    · have hzero : W a y = 0 :=
        le_antisymm (le_of_not_gt fun hp => (marginal_pos hw a y hp).ne h) (hw a y)
      rw [hzero, ← h, zero_mul, remainder_self]
    · rw [heq a h y, posterior, mul_div_cancel₀ _ h.ne', remainder_self]

theorem bayes_bound (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    conditional W ≤ loss W R := by
  rw [decomposition hw hr]
  exact le_add_of_nonneg_right (gibbs hw hr)

theorem bayes_eq_iff (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) :
    loss W R = conditional W ↔ ∀ a, 0 < marginal W a → ∀ y, R a y = posterior W a y := by
  rw [decomposition hw hr, add_eq_left, gibbs_eq_iff hw hr]

/-- A class is feasible precisely when some allowed decoder has finite log loss. -/
def Feasible (W : A → Y → ℝ) (F : Set (A → Y → ℝ)) : Prop :=
  ∃ R ∈ F, Valid W R

/-- Intended on feasible classes, as the real infimum of the empty set is totalized. -/
def risk (W : A → Y → ℝ) (F : Set (A → Y → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ R ∈ F, Valid W R ∧ loss W R = r}

/-- Best excess under a decoder restriction. The infimum need not be attained. -/
def penalty (W : A → Y → ℝ) (F : Set (A → Y → ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ R ∈ F, Valid W R ∧ weightedKL W R = r}

variable {F G : Set (A → Y → ℝ)}

theorem penalty_nonneg (hw : ∀ a y, 0 ≤ W a y) (F : Set (A → Y → ℝ)) :
    0 ≤ penalty W F := by
  apply Real.sInf_nonneg
  rintro r ⟨R,_,hr,rfl⟩
  exact gibbs hw hr

theorem risk_le (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) (hR : R ∈ F) :
    risk W F ≤ loss W R := by
  refine csInf_le ⟨conditional W, ?_⟩ ⟨R,hR,hr,rfl⟩
  rintro r ⟨S,_,hs,rfl⟩
  exact bayes_bound hw hs

theorem le_risk {r : ℝ} (hf : Feasible W F)
    (h : ∀ R ∈ F, Valid W R → r ≤ loss W R) : r ≤ risk W F := by
  obtain ⟨R,hR,hr⟩ := hf
  refine le_csInf ⟨loss W R, R,hR,hr,rfl⟩ ?_
  rintro s ⟨S,hS,hs,rfl⟩
  exact h S hS hs

theorem penalty_le (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) (hR : R ∈ F) :
    penalty W F ≤ weightedKL W R := by
  refine csInf_le ⟨0, ?_⟩ ⟨R,hR,hr,rfl⟩
  rintro r ⟨S,_,hs,rfl⟩
  exact gibbs hw hs

theorem le_penalty {r : ℝ} (hf : Feasible W F)
    (h : ∀ R ∈ F, Valid W R → r ≤ weightedKL W R) : r ≤ penalty W F := by
  obtain ⟨R,hR,hr⟩ := hf
  refine le_csInf ⟨weightedKL W R, R,hR,hr,rfl⟩ ?_
  rintro s ⟨S,hS,hs,rfl⟩
  exact h S hS hs

/-- No compactness or attainment assumption on the restricted class. -/
theorem restricted_decomposition (hw : ∀ a y, 0 ≤ W a y) (hf : Feasible W F) :
    risk W F = conditional W + penalty W F := by
  apply le_antisymm
  · rw [add_comm, ← sub_le_iff_le_add]
    refine le_penalty hf (fun R hR hr => ?_)
    have h := risk_le hw hr hR
    rw [decomposition hw hr] at h
    linarith
  · refine le_risk hf (fun R hR hr => ?_)
    rw [decomposition hw hr]
    exact add_le_add_left (penalty_le hw hr hR) _

theorem posterior_optimal (hw : ∀ a y, 0 ≤ W a y) (h : posterior W ∈ F) :
    risk W F = conditional W := by
  refine le_antisymm (risk_le hw (valid_posterior hw) h) ?_
  exact le_risk ⟨posterior W, h, valid_posterior hw⟩ (fun _ _ hr => bayes_bound hw hr)

theorem unrestricted_risk (hw : ∀ a y, 0 ≤ W a y) :
    risk W Set.univ = conditional W :=
  posterior_optimal hw (Set.mem_univ _)

theorem risk_antitone (hw : ∀ a y, 0 ≤ W a y) (hf : Feasible W F) (hfg : F ⊆ G) :
    risk W G ≤ risk W F :=
  le_risk hf fun _ hR hr => risk_le hw hr (hfg hR)

theorem penalty_antitone (hw : ∀ a y, 0 ≤ W a y) (hf : Feasible W F) (hfg : F ⊆ G) :
    penalty W G ≤ penalty W F :=
  le_penalty hf fun _ hR hr => penalty_le hw hr (hfg hR)

/-- Only for classes with an attained optimum can the zero-penalty statement be
read directly as a statement about a particular optimal decoder. -/
theorem attained_zero_iff (hw : ∀ a y, 0 ≤ W a y) (hr : Valid W R) (hR : R ∈ F)
    (hopt : loss W R = risk W F) :
    penalty W F = 0 ↔ ∀ a, 0 < marginal W a → ∀ y, R a y = posterior W a y := by
  rw [← bayes_eq_iff hw hr, hopt, restricted_decomposition hw ⟨R,hR,hr⟩, add_eq_left]

end ShadeInfo.LogLoss
