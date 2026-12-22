import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Readability, intervention and observational identification

The observation table is known pointwise. There is no sampling or model
assumption on the deterministic Boolean readout beyond agreement on that
table. Intervening on the hidden input changes the evaluation points of
the readout. The exact worst-case ambiguity of the resulting binary risk,
over tasks and compatible readout pairs, is the mass moved off the table.

The concrete example uses two copies of one encoded bit. The first
coordinate is a perfect linear probe in both systems. Replacing that
coordinate by the opposite bit changes only the first system's decision.
This is a statement about a specified intervention, not a claim about the
presence or absence of a human reasoning process.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Probe

open Finset
open scoped Classical

variable {X H : Type*}

/-- All observed outputs agree pointwise. -/
def Agree (h : X → H) (f g : H → Bool) : Prop :=
  ∀ x, f (h x) = g (h x)

/-- No two compatible readouts disagree at the intervened inputs. -/
def Identified (h k : X → H) : Prop :=
  ∀ f g : H → Bool, Agree h f g → Agree k f g

/-- A witness readout which is true exactly outside the observed table. -/
def outside (h : X → H) (z : H) : Bool :=
  if z ∈ Set.range h then false else true

theorem agree_outside (h : X → H) : Agree h (outside h) (fun _ => false) := by
  intro x
  simp [outside, Set.mem_range_self]

/-- Coverage is both sufficient and necessary for unrestricted readouts. -/
theorem identified_iff (h k : X → H) :
    Identified h k ↔ Set.range k ⊆ Set.range h := by
  constructor
  · intro hi z hz
    obtain ⟨x,rfl⟩ := hz
    by_contra hx
    have he := hi _ _ (agree_outside h) x
    simp [outside,hx] at he
  · intro hc f g he x
    obtain ⟨y,hy⟩ := hc (Set.mem_range_self x)
    rw [← hy]
    exact he y

section Risk
variable [Fintype X]

/-- Weighted error on the same tasks after substituting the hidden input k. -/
def risk (w : X → ℝ) (q : X → Bool) (k : X → H) (f : H → Bool) : ℝ :=
  ∑ x, if f (k x) = q x then 0 else w x

/-- Weight of cases whose intervened value occurs nowhere on the observed table. -/
def uncovered (w : X → ℝ) (h k : X → H) : ℝ :=
  ∑ x, if k x ∈ Set.range h then 0 else w x

theorem risk_gap_le {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (q : X → Bool) {h : X → H} (k : X → H) {f g : H → Bool} (he : Agree h f g) :
    |risk w q k f - risk w q k g| ≤ uncovered w h k := by
  unfold risk uncovered
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  by_cases hx : k x ∈ Set.range h
  · rw [if_pos hx]
    obtain ⟨y,hy⟩ := hx
    rw [← hy, he y, sub_self, abs_zero]
  · rw [if_neg hx]
    split <;> split <;> simp [abs_of_nonneg (hw x),hw x]

/-- The upper bound is attained. The maximum varies the task as well as
the pair of compatible readouts. It need not be attained for each task. -/
theorem worst_risk_gap {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h k : X → H) :
    IsGreatest {d : ℝ | ∃ (q : X → Bool) (f g : H → Bool),
      Agree h f g ∧ d = |risk w q k f - risk w q k g|} (uncovered w h k) := by
  constructor
  · refine ⟨fun _ => false, outside h, fun _ => false, agree_outside h, ?_⟩
    have hf : risk w (fun _ => false) k (outside h) = uncovered w h k := by
      apply sum_congr rfl
      intro x _
      by_cases hx : k x ∈ Set.range h <;> simp [outside,hx]
    have hg : risk w (fun _ => false) k (fun _ => false) = 0 := by simp [risk]
    have hu : 0 ≤ uncovered w h k := by
      apply sum_nonneg
      intro x _
      split <;> first | exact hw x | exact le_rfl
    rw [hf,hg,sub_zero,abs_of_nonneg hu]
  · rintro _ ⟨q,f,g,he,rfl⟩
    exact risk_gap_le hw q k he

end Risk

abbrev Hidden := ℝ × ℝ

def encode (b : Bool) : ℝ := if b then 1 else 0

def decode (v : ℝ) : Bool := if 1/2 ≤ v then true else false

theorem decode_encode (b : Bool) : decode (encode b) = b := by
  cases b <;> norm_num [decode,encode]

def hidden (q : X → Bool) (x : X) : Hidden := (encode (q x), encode (q x))

def probe (z : Hidden) : ℝ := z.1

def first (z : Hidden) : Bool := decode z.1

def second (z : Hidden) : Bool := decode z.2

def observations (q : X → Bool) (f : Hidden → Bool) (x : X) :
    Bool × Hidden × Bool := (q x, hidden q x, f (hidden q x))

/-- Replace the probed coordinate by the bit from a donor. -/
def patch (q donor : X → Bool) (x : X) : Hidden := (encode (donor x), encode (q x))

def opposite (q : X → Bool) (x : X) : Bool := !(q x)

theorem perfect_probe (q : X → Bool) : probe ∘ hidden q = encode ∘ q := rfl

theorem identical_observations (q : X → Bool) :
    observations q first = observations q second := rfl

theorem identical_statistics {A : Type*} (q : X → Bool)
    (score : (X → Bool × Hidden × Bool) → A) :
    score (observations q first) = score (observations q second) := rfl

theorem perfect_outputs (q : X → Bool) :
    first ∘ hidden q = q ∧ second ∘ hidden q = q := by
  constructor <;> funext x <;> exact decode_encode _

/-- Self-patching and all label-matched donors preserve even the hidden input. -/
theorem matched_patch {q donor : X → Bool} (h : ∀ x, donor x = q x) :
    patch q donor = hidden q := by
  rw [funext h]
  rfl

theorem patched_outputs (q donor : X → Bool) :
    first ∘ patch q donor = donor ∧ second ∘ patch q donor = q := by
  constructor <;> funext x <;> exact decode_encode _

theorem opposite_outside (q : X → Bool) (x : X) :
    patch q (opposite q) x ∉ Set.range (hidden q) := by
  rintro ⟨y,hy⟩
  have h₁ := congrArg first hy
  have h₂ := congrArg second hy
  simp only [first,second,hidden,patch,decode_encode] at h₁ h₂
  rw [h₂] at h₁
  cases h : q x <;> simp [opposite,h] at h₁

/-- An operational causal contrast. Change the first coordinate only,
and ask if the deployed decision changes on at least one example. -/
def Responds (q : X → Bool) (f : Hidden → Bool) : Prop :=
  ∃ x, f (patch q (opposite q) x) ≠ f (hidden q x)

theorem opposite_responses [Nonempty X] (q : X → Bool) :
    Responds q first ∧ ¬ Responds q second := by
  obtain ⟨x⟩ := ‹Nonempty X›
  constructor
  · refine ⟨x,?_⟩
    simp only [first,patch,hidden,decode_encode]
    cases h : q x <;> simp [opposite,h]
  · rintro ⟨_,hx⟩
    exact hx rfl

/-- Even after restricting the candidate systems to perfect observed decisions,
no rule on the full passive table identifies this intervention response. -/
theorem no_observational_rule [Nonempty X] (q : X → Bool) :
    ¬ ∃ test : (X → Bool × Hidden × Bool) → Prop,
      ∀ f : Hidden → Bool, f ∘ hidden q = q →
        (test (observations q f) ↔ Responds q f) := by
  rintro ⟨test,ht⟩
  obtain ⟨hu,hv⟩ := opposite_responses q
  have h := (ht first (perfect_outputs q).1).mpr hu
  rw [identical_observations] at h
  exact hv ((ht second (perfect_outputs q).2).mp h)

section BinaryRisk
variable [Fintype X]

theorem control_risks (w : X → ℝ) (q donor : X → Bool) :
    risk w q (patch q donor) first = (∑ x, if donor x = q x then 0 else w x) ∧
    risk w q (patch q donor) second = 0 := by
  simp [risk,first,second,patch,decode_encode]

theorem observed_risks (w : X → ℝ) (q : X → Bool) :
    risk w q (hidden q) first = 0 ∧ risk w q (hidden q) second = 0 := by
  simp [risk,first,second,hidden,decode_encode]

theorem opposite_risks {w : X → ℝ} (hs : ∑ x, w x = 1) (q : X → Bool) :
    risk w q (patch q (opposite q)) first = 1 ∧
    risk w q (patch q (opposite q)) second = 0 ∧
    uncovered w (hidden q) (patch q (opposite q)) = 1 := by
  obtain ⟨ha,hb⟩ := control_risks w q (opposite q)
  have hn (x : X) : opposite q x ≠ q x := by
    cases h : q x <;> simp [opposite,h]
  refine ⟨?_,hb,?_⟩
  · rw [ha, ← hs]
    exact sum_congr rfl (fun x _ => if_neg (hn x))
  · rw [uncovered, ← hs]
    exact sum_congr rfl (fun x _ => if_neg (opposite_outside q x))

end BinaryRisk
end ShadeInfo.Probe
