import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact optimum of the separable power-law loss model

All variables are continuous and the fixed budget is C = N * D.
For a work convention W = 6 * N * D, substitute C = W/6.
The derivation is conditional on the loss model and supplies no score
calibration. Positivity is required of sizes, exponents and coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleOptimal
open Real

variable {E A B a b N D C N' D' : ℝ}

def loss (E A B a b N D : ℝ) : ℝ := E + A * N ^ (-a) + B * D ^ (-b)

def balanced (A B a b N D : ℝ) : Prop :=
  a * (A * N ^ (-a)) = b * (B * D ^ (-b))

def optimal (E A B a b N D : ℝ) : Prop :=
  ∀ n d : ℝ, 0 < n → 0 < d → n * d = N * D →
    loss E A B a b N D ≤ loss E A B a b n d

def logSize (A B a b C : ℝ) : ℝ :=
  (log (a*A) - log (b*B) + b * log C) / (a+b)

theorem balance_iff_log (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (hD : 0 < D) (hc : N * D = C) :
    balanced A B a b N D ↔ log N = logSize A B a b C := by
  unfold balanced logSize
  rw [← mul_assoc, ← mul_assoc b,
    ← log_injOn_pos.eq_iff (show 0 < a*A*N^(-a) by positivity)
      (show 0 < b*B*D^(-b) by positivity),
    log_mul (mul_pos ha hA).ne' (rpow_pos_of_pos hN _).ne',
    log_mul (mul_pos hb hB).ne' (rpow_pos_of_pos hD _).ne',
    log_rpow hN, log_rpow hD, ← hc, log_mul hN.ne' hD.ne',
    eq_div_iff (add_pos ha hb).ne']
  constructor <;> intro h <;> linarith only [h]

theorem explicit_balance (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) :
    balanced A B a b (exp (logSize A B a b C)) (C / exp (logSize A B a b C)) := by
  have hc : exp (logSize A B a b C) * (C / exp (logSize A B a b C)) = C :=
    mul_div_cancel₀ _ (exp_pos _).ne'
  exact (balance_iff_log hA hB ha hb (exp_pos _) (div_pos hC (exp_pos _)) hc).mpr
    (log_exp _)

theorem shift_power (hN : 0 < N) (hn : 0 < N') (u t : ℝ)
    (ht : log N' = log N + t) :
    N' ^ u = N ^ u * exp (u*t) := by
  rw [rpow_def_of_pos hN, rpow_def_of_pos hn, ht, ← exp_add]
  congr 1
  ring

theorem strict_gap {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (ht : t ≠ 0) (h : a*x = b*y) :
    x+y < x * exp (-a*t) + y * exp (b*t) := by
  have hu := mul_lt_mul_of_pos_left
    (add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr ha.ne') ht)) hx
  have hv := mul_le_mul_of_nonneg_left (add_one_le_exp (b*t)) hy.le
  linarith only [hu,hv,congrArg (fun z => z*t) h]

theorem strict_optimum (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hN : 0 < N) (hD : 0 < D) (h : balanced A B a b N D)
    (hn : 0 < N') (hd : 0 < D') (hc : N'*D' = N*D) (hne : N' ≠ N) :
    loss E A B a b N D < loss E A B a b N' D' := by
  let t := log N' - log N
  have ht : t ≠ 0 := sub_ne_zero.mpr
    (fun hlog => hne (log_injOn_pos hn hN hlog))
  have he := congrArg Real.log hc
  rw [log_mul hn.ne' hd.ne', log_mul hN.ne' hD.ne'] at he
  have h1 := shift_power hN hn (-a) t (by unfold t; ring)
  have h2 := shift_power hD hd (-b) (-t) (by unfold t; linarith only [he])
  rw [neg_mul_neg] at h2
  have hg := strict_gap (mul_pos hA (rpow_pos_of_pos hN (-a)))
    (mul_pos hB (rpow_pos_of_pos hD (-b))) ha ht h
  unfold loss
  rw [h1,h2]
  linarith only [hg]

theorem optimal_of_balance (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (hN : 0 < N) (hD : 0 < D) (h : balanced A B a b N D) :
    optimal E A B a b N D := by
  intro n d hn hd hc
  by_cases he : n = N
  · subst n
    have := mul_left_cancel₀ hN.ne' hc
    rw [this]
  · exact (strict_optimum hA hB ha hN hD h hn hd hc he).le

theorem optimal_iff (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (hD : 0 < D) :
    optimal E A B a b N D ↔ balanced A B a b N D := by
  refine ⟨?_,optimal_of_balance hA hB ha hN hD⟩
  intro ho
  let n := exp (logSize A B a b (N*D))
  have hn : 0 < n := exp_pos _
  have hd := div_pos (mul_pos hN hD) hn
  have hc : n * (N*D/n) = N*D := mul_div_cancel₀ _ hn.ne'
  have he : N = n := by
    by_contra hne
    have hs := strict_optimum (E := E) hA hB ha hn hd
      (explicit_balance hA hB ha hb (mul_pos hN hD)) hN hD hc.symm hne
    exact (not_lt_of_ge (ho _ _ hn hd hc)) hs
  exact (balance_iff_log hA hB ha hb hN hD rfl).mpr
    ((congrArg Real.log he).trans (log_exp _))

theorem unique (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (hD : 0 < D) (h : optimal E A B a b N D)
    (hn : 0 < N') (hd : 0 < D') (hc : N'*D' = N*D)
    (h' : optimal E A B a b N' D') : N' = N ∧ D' = D := by
  have he : N' = N := by
    by_contra hne
    have hs := strict_optimum (E := E) hA hB ha hN hD
      ((optimal_iff hA hB ha hb hN hD).mp h) hn hd hc hne
    exact (not_lt_of_ge (h' _ _ hN hD hc.symm)) hs
  subst N'
  exact ⟨rfl,mul_left_cancel₀ hN.ne' hc⟩

theorem explicit_optimum (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (hC : 0 < C) :
    optimal E A B a b (exp (logSize A B a b C)) (C / exp (logSize A B a b C)) :=
  optimal_of_balance hA hB ha (exp_pos _) (div_pos hC (exp_pos _))
    (explicit_balance hA hB ha hb hC)

theorem frontier_loss (hb : 0 < b) (h : balanced A B a b N D) (E : ℝ) :
    loss E A B a b N D = E + (1+a/b)*A*N^(-a) := by
  unfold loss
  unfold balanced at h
  field_simp
  linarith only [h]

end ShadeInfo.ScaleOptimal
