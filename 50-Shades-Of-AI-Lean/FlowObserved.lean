import FlowTest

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
  | 0 => ⟨⟨65, 44⟩, ⟨54, 43⟩, ⟨15, 15⟩, ⟨26, 26⟩, 419, 10400⟩
  | 1 => ⟨⟨21, 0⟩, ⟨11, 0⟩, ⟨59, 20⟩, ⟨69, 31⟩, 449, 11040⟩
  | 2 => ⟨⟨60, 6⟩, ⟨49, 9⟩, ⟨20, 19⟩, ⟨31, 30⟩, 1381, 49600⟩
  | 3 => ⟨⟨55, 13⟩, ⟨41, 13⟩, ⟨25, 17⟩, ⟨39, 35⟩, 9379, 171600⟩
  | 4 => ⟨⟨50, 0⟩, ⟨32, 0⟩, ⟨30, 10⟩, ⟨48, 23⟩, 7, 256⟩
  | 5 => ⟨⟨70, 19⟩, ⟨57, 17⟩, ⟨10, 6⟩, ⟨23, 17⟩, 4701, 257600⟩
  | 6 => ⟨⟨55, 3⟩, ⟨46, 10⟩, ⟨25, 20⟩, ⟨34, 22⟩, 10579, 149600⟩
  | 7 => ⟨⟨57, 3⟩, ⟨48, 3⟩, ⟨23, 21⟩, ⟨32, 25⟩, 2131, 97280⟩
  | 8 => ⟨⟨54, 30⟩, ⟨56, 40⟩, ⟨26, 26⟩, ⟨24, 24⟩, 3, 56⟩
  | 9 => ⟨⟨24, 0⟩, ⟨16, 0⟩, ⟨56, 55⟩, ⟨64, 60⟩, 1, 64⟩
  | 10 => ⟨⟨25, 18⟩, ⟨20, 12⟩, ⟨55, 55⟩, ⟨60, 60⟩, 3, 200⟩
  | 11 => ⟨⟨7, 0⟩, ⟨8, 0⟩, ⟨73, 55⟩, ⟨72, 65⟩, 157, 2336⟩
  | 12 => ⟨⟨25, 8⟩, ⟨15, 5⟩, ⟨55, 55⟩, ⟨65, 64⟩, 17, 2600⟩
  | 13 => ⟨⟨17, 6⟩, ⟨11, 1⟩, ⟨63, 55⟩, ⟨69, 61⟩, 1399, 62560⟩
  | 14 => ⟨⟨19, 0⟩, ⟨18, 0⟩, ⟨61, 60⟩, ⟨62, 60⟩, 3, 496⟩
  | _ => ⟨⟨20, 0⟩, ⟨20, 5⟩, ⟨60, 60⟩, ⟨60, 60⟩, 1, 32⟩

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
