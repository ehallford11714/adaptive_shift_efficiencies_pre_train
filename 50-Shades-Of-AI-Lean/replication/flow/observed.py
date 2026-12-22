"""Produce Lean inputs from the empirical contingency tables. Never evaluates model code."""
from pathlib import Path
import csv,sys
from fractions import Fraction
root=Path(__file__).resolve().parent
rows=list(csv.DictReader((root/'closure.csv').open()))
assert len(rows)==16
out=Path(sys.argv[1]) if len(sys.argv)>1 else root.parents[1]/'FlowObserved.lean'
s="""import FlowTest

/-!
# Finite transport check for recorded answer tables
Conditional on the supplied integer counts. No external data are used by Lean.
For each old answer there are two truth groups. Each cell stores (size, next yes).
Rows 0 to 7 are Qwen and 8 to 15 SmolLM2, in increasing step order.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace ShadeInfo.FlowObserved
open FlowTest Finset

structure Cell where
  n : ℕ
  k : ℕ

structure Table where
  nn : Cell
  ny : Cell
  yn : Cell
  yy : Cell
  num : ℕ
  den : ℕ

def counts : Fin 16 → Table
"""
for i,r in enumerate(rows):
    g=Fraction(r['fraction'])
    cl=', '.join('⟨'+r['n'+c]+', '+r['yes'+c]+'⟩' for c in ('00','01','10','11'))
    s+='  | '+(str(i) if i<15 else '_')+' => ⟨'+cl+', '+str(g.numerator)+', '+str(g.denominator)+'⟩\n'
s+="""
def Good (c : Cell) : Prop := 0 < c.n ∧ c.k ≤ c.n
instance (c : Cell) : Decidable (Good c) := by unfold Good; infer_instance

def Valid (r : Table) : Prop :=
  Good r.nn ∧ Good r.ny ∧ Good r.yn ∧ Good r.yy ∧
  r.nn.n+r.yn.n = 80 ∧ r.ny.n+r.yy.n = 80 ∧ 0 < r.num ∧ 0 < r.den
instance (r : Table) : Decidable (Valid r) := by unfold Valid; infer_instance

theorem valid (i : Fin 16) : Valid (counts i) := by
  fin_cases i <;> decide

def left (r : Table) (i : Bool) := if i then r.yn else r.nn
def right (r : Table) (i : Bool) := if i then r.yy else r.ny
def mass (g : Bool → Cell) (i : Bool) : ℝ := (g i).n / (160:ℝ)
def rate (c : Cell) : ℝ := (c.k:ℝ) / c.n
def kernel (g : Bool → Cell) (i j : Bool) : ℝ :=
  if j then rate (g i) else 1-rate (g i)

theorem stochastic {g : Bool → Cell} (h : ∀ i, Good (g i)) : Stochastic (kernel g) := by
  constructor
  · intro i j
    have hp : (0:ℝ) < (g i).n := by exact_mod_cast (h i).1
    have hle : ((g i).k:ℝ) ≤ (g i).n := by exact_mod_cast (h i).2
    have hu := (div_le_iff₀ hp).mpr (show ((g i).k:ℝ) ≤ 1*(g i).n by simpa using hle)
    cases j
    · exact sub_nonneg.mpr hu
    · exact div_nonneg (Nat.cast_nonneg _) hp.le
  · intro i
    simp [Fintype.sum_bool,kernel]

def bill (r : Table) (K : Bool → Bool → ℝ) :=
  distance (mass (left r)) (mass (right r)) (kernel (left r)) (kernel (right r)) K

def value (r : Table) : ℝ := (r.num:ℝ)/r.den
def expression (r : Table) : ℝ :=
  ∑ i, min (mass (left r) i) (mass (right r) i) *
    |kernel (left r) i true - kernel (right r) i true|

theorem exact_values (i : Fin 16) : expression (counts i) = value (counts i) := by
  fin_cases i <;> norm_num [expression, Fintype.sum_bool, kernel, rate, mass, left, right,
    value, counts, min_def, abs_of_neg, abs_of_pos]

theorem observed_minimum (i : Fin 16) :
    IsLeast {d | ∃ K, Stochastic K ∧ bill (counts i) K = d} (value (counts i)) := by
  obtain ⟨h1,h2,h3,h4,_⟩ := valid i
  rw [← exact_values]
  apply binary_minimum
  · intro b; unfold mass; positivity
  · intro b; unfold mass; positivity
  · apply stochastic; intro b; cases b
    · exact h1
    · exact h3
  · apply stochastic; intro b; cases b
    · exact h2
    · exact h4

theorem no_exact_fit (i : Fin 16) (K : Bool → Bool → ℝ) (hk : Stochastic K) :
    0 < bill (counts i) K := by
  obtain ⟨_,_,_,_,_,_,hn,hd⟩ := valid i
  have hv : 0 < value (counts i) := by unfold value; positivity
  exact hv.trans_le ((observed_minimum i).2 ⟨K,hk,rfl⟩)

end ShadeInfo.FlowObserved
"""
out.write_text(s)
