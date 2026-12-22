import SharpDimension

/-!
# An integer tight frame for the plane

Sixteen edges of an inscribed quarter polygon, each together with its
quarter turn. All certificate data are integers. The geometric argument
uses only telescoping sums and Cauchy–Schwarz in two dimensions.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp.Frame

def nodes : ℕ → ℤ
  | 0 => 0
  | 1 => 98017
  | 2 => 195090
  | 3 => 290284
  | 4 => 382683
  | 5 => 471396
  | 6 => 555570
  | 7 => 634393
  | 8 => 707106
  | 9 => 773010
  | 10 => 831469
  | 11 => 881921
  | 12 => 923879
  | 13 => 956940
  | 14 => 980785
  | 15 => 995184
  | _ => 1000000

def X (i : ℕ) : ℝ := nodes i
def Y (i : ℕ) : ℝ := nodes (16-i)
def a (i : ℕ) := X (i+1) - X i
def b (i : ℕ) := Y i - Y (i+1)
def W : ℝ := ∑ i ∈ Finset.range 16, (a i^2 + b i^2)

private def A (i : ℕ) := nodes (i+1) - nodes i
private def B (i : ℕ) := nodes (16-i) - nodes (16-(i+1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem cert :
    (∀ i : Fin 17, (nodes i)^2 + (nodes (16-i.val))^2 ≤ 1000000^2) ∧
    (∀ i : Fin 16, 0 ≤ A i ∧ 0 ≤ B i ∧
      98134^2 ≤ (A i)^2 + (B i)^2 ∧ (A i)^2 + (B i)^2 ≤ 98136^2) ∧
    (∀ i : Fin 15, A (i.val+1) ≤ A i ∧ B i ≤ B (i.val+1)) := by
  decide +kernel

theorem bounds {i : ℕ} (hi : i < 16) :
    0 ≤ a i ∧ 0 ≤ b i ∧ 98134^2 ≤ a i^2+b i^2 ∧ a i^2+b i^2 ≤ 98136^2 := by
  have hy : 0 ≤ A i ∧ 0 ≤ B i ∧ 98134^2 ≤ (A i)^2 + (B i)^2 ∧
      (A i)^2 + (B i)^2 ≤ 98136^2 := cert.2.1 ⟨i,hi⟩
  unfold a b X Y
  unfold A B at hy
  exact_mod_cast hy

theorem weight : 16 * 98134^2 ≤ W := by
  calc
    _ = ∑ _i ∈ Finset.range 16, (98134 : ℝ)^2 := by norm_num
    _ ≤ _ := Finset.sum_le_sum fun i hi => (bounds (Finset.mem_range.mp hi)).2.2.1

theorem inside (i : ℕ) (hi : i ≤ 16) : X i ^ 2 + Y i ^ 2 ≤ 1000000 ^ 2 := by
  have hy : (nodes i)^2 + (nodes (16-i))^2 ≤ 1000000^2 := cert.1 ⟨i,by omega⟩
  unfold X Y
  exact_mod_cast hy

theorem step (i : ℕ) (hi : i < 15) : a (i+1) ≤ a i ∧ b i ≤ b (i+1) := by
  have hy : A (i+1) ≤ A i ∧ B i ≤ B (i+1) := cert.2.2 ⟨i,hi⟩
  unfold a b X Y
  unfold A B at hy
  exact_mod_cast hy

end Sharp.Frame
