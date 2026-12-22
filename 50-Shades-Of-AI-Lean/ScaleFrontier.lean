import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Resource frontiers under an external strict score target

A candidate is a complete implementation at a specified operating point.
All candidates in one comparison must use the same resource conventions.
The integer budgets are training work, per-item inference work and optional
reasoning steps. Initial readout costs are included in inference work, even
at zero optional steps. Here 200 is an example threshold on a real score.

No relation between score, geometry and parameter count is assumed.
The realization theorem is a statement about logical identifiability in
this abstract model. It does not construct a neural system with any
specified performance or cost.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleFrontier

abbrev Budget := ℕ × ℕ × ℕ

structure Study (I G : Type*) where
  cost : I → Budget
  params : I → ℕ
  score : I → ℝ
  geometry : I → G

variable {I G : Type*} (s : Study I G) {θ θ' : ℝ} {b b' : Budget}

def qualifies (θ : ℝ) (b : Budget) (i : I) : Prop :=
  θ < s.score i ∧ s.cost i ≤ b

/-- An empty feasible set costs infinity, including the case of no candidates. -/
def frontier (θ : ℝ) (b : Budget) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ i, qualifies s θ b i ∧ (s.params i : ℕ∞) = z}

theorem candidate_bound {i : I} (h : qualifies s θ b i) :
    frontier s θ b ≤ (s.params i : ℕ∞) :=
  sInf_le ⟨i, h, rfl⟩

theorem lower_iff (z : ℕ∞) :
    z ≤ frontier s θ b ↔ ∀ i, qualifies s θ b i → z ≤ (s.params i : ℕ∞) := by
  constructor
  · intro h i hi
    exact h.trans (candidate_bound s hi)
  · intro h
    apply le_sInf
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

theorem strict_iff (z : ℕ∞) :
    frontier s θ b < z ↔ ∃ i, qualifies s θ b i ∧ (s.params i : ℕ∞) < z := by
  rw [← not_le, lower_iff]
  simp only [not_forall, Classical.not_imp, not_le, exists_prop]

theorem finite_iff :
    frontier s θ b < ⊤ ↔ ∃ i, qualifies s θ b i := by
  rw [strict_iff]
  simp only [ENat.coe_lt_top, and_true]

theorem infeasible_iff :
    frontier s θ b = ⊤ ↔ ∀ i, ¬ qualifies s θ b i := by
  rw [← not_lt_top_iff, finite_iff]
  simp only [not_exists]

theorem affordable_iff (n : ℕ) :
    frontier s θ b ≤ (n : ℕ∞) ↔ ∃ i, qualifies s θ b i ∧ s.params i ≤ n := by
  constructor
  · intro h
    have hu := h.trans_lt (show (n : ℕ∞) < ((n+1 : ℕ) : ℕ∞) by
      exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨i, hi, hn⟩ := (strict_iff s _).mp hu
    exact ⟨i, hi, Nat.le_of_lt_succ (by exact_mod_cast hn)⟩
  · rintro ⟨i, hi, hn⟩
    exact (candidate_bound s hi).trans (ENat.coe_le_coe.mpr hn)

theorem attained {n : ℕ} (h : frontier s θ b = (n : ℕ∞)) :
    ∃ i, qualifies s θ b i ∧ s.params i = n := by
  obtain ⟨i, hi, hn⟩ := (affordable_iff s n).mp h.le
  exact ⟨i, hi, le_antisymm hn (ENat.coe_le_coe.mp (h.ge.trans (candidate_bound s hi)))⟩

theorem resource_antitone (θ : ℝ) : Antitone (frontier s θ) := by
  intro b b' hb
  apply (lower_iff s _).mpr
  intro i hi
  exact candidate_bound s ⟨hi.1,hi.2.trans hb⟩

theorem threshold_mono (h : θ ≤ θ') (b : Budget) :
    frontier s θ b ≤ frontier s θ' b := by
  apply (lower_iff s _).mpr
  intro i hi
  exact candidate_bound s ⟨h.trans_lt hi.1,hi.2⟩

theorem static_iff (C W : ℕ) (i : I) :
    qualifies s θ (C,W,0) i ↔ θ < s.score i ∧
    (s.cost i).1 ≤ C ∧ (s.cost i).2.1 ≤ W ∧ (s.cost i).2.2 = 0 := by
  change (_ ∧ _ ∧ _ ∧ (s.cost i).2.2 ≤ 0) ↔ _
  simp only [Nat.le_zero]

theorem static_inclusion (θ : ℝ) (C W k : ℕ) :
    frontier s θ (C,W,k) ≤ frontier s θ (C,W,0) :=
  resource_antitone s θ (show (C,W,0) ≤ (C,W,k) from ⟨le_rfl,le_rfl,Nat.zero_le k⟩)

/-- A strict step-budget saving requires a cheaper qualifying candidate
that actually uses one of the newly permitted steps. -/
theorem steps_save_iff (θ : ℝ) (C W k k' : ℕ) :
    frontier s θ (C,W,k') < frontier s θ (C,W,k) ↔
    ∃ i, qualifies s θ (C,W,k') i ∧ k < (s.cost i).2.2 ∧
      (s.params i : ℕ∞) < frontier s θ (C,W,k) := by
  rw [strict_iff]
  constructor
  · rintro ⟨i,hi,hp⟩
    refine ⟨i,hi,?_,hp⟩
    by_contra! hk
    exact not_lt_of_ge (candidate_bound (b := (C,W,k)) s ⟨hi.1,hi.2.1,hi.2.2.1,hk⟩) hp
  · rintro ⟨i,hi,_,hp⟩
    exact ⟨i,hi,hp⟩

/-- A family over just the finite points of the proposed frontier. -/
def graphStudy (f : Budget → ℕ∞) (g : G) (θ : ℝ) :
    Study {v : Budget × ℕ // f v.1 = (v.2 : ℕ∞)} G where
  cost i := i.val.1
  params i := i.val.2
  score _ := θ+1
  geometry _ := g

/-- An arbitrary antitone frontier is consistent with the bookkeeping
assumptions, even when the score and recorded geometry are constant. -/
theorem realize (f : Budget → ℕ∞) (hf : Antitone f) (g : G) (θ : ℝ) :
    frontier (graphStudy f g θ) θ = f := by
  funext b
  apply le_antisymm
  · by_cases h : f b = ⊤
    · rw [h]
      exact le_top
    let i : {v : Budget × ℕ // f v.1 = (v.2 : ℕ∞)} :=
      ⟨(b,(f b).toNat), (ENat.coe_toNat h).symm⟩
    have hi : qualifies (graphStudy f g θ) θ b i :=
      ⟨show θ < θ + 1 from lt_add_of_pos_right _ zero_lt_one, le_rfl⟩
    exact (candidate_bound _ hi).trans (ENat.coe_toNat h).le
  · apply (lower_iff _ _).mpr
    intro i hi
    exact (hf hi.2).trans i.property.le

theorem arbitrary_constant (n : ℕ) (g : G) (b : Budget) :
    frontier (graphStudy (fun _ => (n : ℕ∞)) g 200) 200 b = (n : ℕ∞) := by
  rw [realize _ (fun _ _ _ => le_rfl)]

end ShadeInfo.ScaleFrontier
