import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Sharp

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Defect (s : Set ℝ) (f : ℝ → V) (δ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → y < z →
    ‖f y - ((1 - (y-x)/(z-x)) • f x + ((y-x)/(z-x)) • f z)‖ ≤ δ

def Fit (s : Set ℝ) (f : ℝ → V) (r : ℝ) : Prop :=
  ∃ a b : V, ∀ t ∈ s, ‖f t - (a + t • b)‖ ≤ r

def Good (d : ℕ) (C : ℝ) : Prop :=
  ∀ (f : ℝ → Space d) (δ : ℝ), 0 ≤ δ →
    ContinuousOn f (Set.Icc (0 : ℝ) 1) →
    Defect (Set.Icc (0 : ℝ) 1) f δ → Fit (Set.Icc (0 : ℝ) 1) f (C*δ)

def FiniteGood (d : ℕ) (C : ℝ) : Prop :=
  ∀ (s : Finset ℝ) (f : ℝ → Space d) (δ : ℝ), 0 ≤ δ →
    s.card ≤ 2*d+1 → Defect (s : Set ℝ) f δ → Fit (s : Set ℝ) f (C*δ)

noncomputable def const (d : ℕ) : ℝ := sInf {C : ℝ | 0 ≤ C ∧ Good d C}

end Sharp
