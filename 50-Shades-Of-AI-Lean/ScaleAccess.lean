import DynLedger
import ScaleBridge

/-!
# Conditional conversion of a downstream loss gain into score and size

The score law and transfer coefficient are external hypotheses.
The ledger, in contrast, follows from the joint source law. The equivalent
size is only the point with equal predicted score on the baseline curve.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleAccess
open Real ScaleBridge Finset Ledger Entropy LogLoss

section Calibration
variable {N₀ N S₀ κ β g S target : ℝ}

/-- β is assumed to convert a downstream gain (nats) to score points. -/
def scenario (N₀ S₀ κ N β g : ℝ) : ℝ := anchored N₀ S₀ κ N + β*g

def equivalent (N β g κ : ℝ) : ℝ := N * exp (β*g/κ)

theorem gain_iff (hb : 0 < β) (bridge : S = scenario N₀ S₀ κ N β g)
    (target : ℝ) :
    target < S ↔ (target - anchored N₀ S₀ κ N) / β < g := by
  rw [bridge,scenario,div_lt_iff₀ hb,mul_comm g β]
  constructor <;> intro h <;> linarith only [h]

theorem equivalent_score (hn : 0 < N) (h₀ : 0 < N₀) (hk : 0 < κ) (S₀ β g : ℝ) :
    anchored N₀ S₀ κ (equivalent N β g κ) = scenario N₀ S₀ κ N β g := by
  have hne := (mul_pos hn (exp_pos (β*g/κ))).ne'
  rw [scenario,anchored,equivalent,log_div hne h₀.ne',log_mul hn.ne' (exp_pos _).ne',
    log_exp,anchored,log_div hn.ne' h₀.ne']
  field_simp
  ring

theorem discount (N₀ S₀ κ target β g : ℝ) :
    crossing N₀ S₀ κ (target - β*g) =
      crossing N₀ S₀ κ target * exp (-(β*g/κ)) := by
  rw [crossing,crossing,mul_assoc,← exp_add]
  congr 2
  ring

theorem crossing_with_gain (hn : 0 < N) (h₀ : 0 < N₀) (hk : 0 < κ)
    (bridge : S = scenario N₀ S₀ κ N β g) (target : ℝ) :
    target < S ↔ crossing N₀ S₀ κ target * exp (-(β*g/κ)) < N := by
  rw [← discount,← crossing_gt_iff hn h₀ hk,bridge,scenario,sub_lt_iff_lt_add]

theorem lower_size_from_cap (hn : 0 < N) (h₀ : 0 < N₀) (hk : 0 < κ)
    (hb : 0 < β) (bridge : S = scenario N₀ S₀ κ N β g)
    {cap : ℝ} (hcap : g ≤ cap) (hs : target < S) :
    crossing N₀ S₀ κ target * exp (-(β*cap/κ)) < N := by
  apply (crossing_with_gain hn h₀ hk
    (rfl : scenario N₀ S₀ κ N β cap = scenario N₀ S₀ κ N β cap) target).mp
  rw [bridge, scenario] at hs
  exact hs.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hcap hb.le) _)
end Calibration

section Accounting
variable {X Y : Type*} [Fintype X] [Fintype Y] {w : X → ℝ} {q : X → Y}
    {U V : ℕ → Type*} [∀ i, Fintype (U i)]
    (P : (t : ℕ) → X → U t) (O : (t : ℕ) → X → V t)
    {n : ℕ}
    {F : Set (U 0 → Y → ℝ)} {G : Set (U n → Y → ℝ)}
    {a : U 0 → Y → ℝ} {b : U n → Y → ℝ}

/-- Endpoint approximation plus fitting gap. -/
def gap {A : Type*} [Fintype A] (W : A → Y → ℝ) (F : Set (A → Y → ℝ))
    (a : A → Y → ℝ) : ℝ :=
  penalty W F + excess W F a

theorem fitted_path_gain (hw : ∀ x, 0 ≤ w x)
    (ha : a ∈ F) (ha' : Valid (joint w (P 0) q) a)
    (hb : b ∈ G) (hb' : Valid (joint w (P n) q) b) :
    loss (joint w (P 0) q) a - loss (joint w (P n) q) b =
      (∑ t ∈ range n, acquired w q (P t) (O t)) -
      (∑ t ∈ range n, discarded w q (P t) (O t) (P (t+1))) +
      gap (joint w (P 0) q) F a - gap (joint w (P n) q) G b := by
  have he := path_balance P O hw (q := q) (n := n) (F := F) (G := G)
    ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ (fun _ => 0)
  simp only [sum_const_zero,sub_zero,sum_sub_distrib] at he
  unfold gap excess
  linarith only [he]

theorem internal_cap (hw : ∀ x, 0 ≤ w x)
    (ha : a ∈ F) (ha' : Valid (joint w (P 0) q) a)
    (hb : b ∈ G) (hb' : Valid (joint w (P n) q) b)
    (hz : ∀ t < n, acquired w q (P t) (O t) = 0) :
    loss (joint w (P 0) q) a - loss (joint w (P n) q) b ≤
      gap (joint w (P 0) q) F a -
      ∑ t ∈ range n, discarded w q (P t) (O t) (P (t+1)) := by
  have hend : 0 ≤ gap (joint w (P n) q) G b :=
    add_nonneg (penalty_nonneg (joint_nonneg hw _ _) _)
      (excess_nonneg (joint_nonneg hw _ _) hb' hb)
  rw [fitted_path_gain P O hw ha ha' hb hb',sum_eq_zero (fun t ht => hz t (mem_range.mp ht))]
  linarith only [hend]

/-- Strict discard budget under the hypothesized score bridge and zero new evidence.
Use valid support updates if interpreting the discard terms as nonnegative losses. -/
theorem discard_budget (hw : ∀ x, 0 ≤ w x)
    (ha : a ∈ F) (ha' : Valid (joint w (P 0) q) a)
    (hb : b ∈ G) (hb' : Valid (joint w (P n) q) b)
    (hz : ∀ t < n, acquired w q (P t) (O t) = 0)
    {N₀ S₀ κ N β S target : ℝ} (hβ : 0 < β)
    (bridge : S = scenario N₀ S₀ κ N β
      (loss (joint w (P 0) q) a - loss (joint w (P n) q) b))
    (hs : target < S) :
    (∑ t ∈ range n, discarded w q (P t) (O t) (P (t+1))) <
      gap (joint w (P 0) q) F a - (target - anchored N₀ S₀ κ N) / β := by
  linarith only [internal_cap P O hw ha ha' hb hb' hz,(gain_iff hβ bridge target).mp hs]

end Accounting
end ShadeInfo.ScaleAccess
