import SharpBasic
import SharpMesh
import SharpNet

/-!
# A finite test at prescribed resolution

All inputs of the test are finite. Scalars are kept in ℝ to facilitate the
error analysis. With rational h and R, all norm comparisons in the test
are decidable by comparing sums of rational squares.
-/
noncomputable section
namespace Sharp
open Set
def nodes (L m : ℕ) : Finset ℝ :=
  (Finset.range (L+m+1)).image fun i : ℕ => (i : ℝ) / (L+m : ℕ)

def admissible {d : ℕ} (s : Finset ℝ) (f : ℝ → Space d) (h : ℝ) : Prop :=
  (∃ x ∈ s, x ≤ 1/4) ∧ (∃ x ∈ s, 3/4 ≤ x) ∧
  (∀ x ∈ s, ‖f x‖ ≤ 2) ∧ Defect (s : Set ℝ) f (1 + 10*h)

def GridFit {d : ℕ} (s : Finset ℝ) (f : ℝ → Space d) (L : ℕ) (R : ℝ) : Prop :=
  ∃ a ∈ net d L 20, ∃ b ∈ net d L 20, ‖b‖ ≤ 17 ∧
    ∀ t ∈ s, ‖f t - (a + t • b)‖ ≤ R

def readTable {d L : ℕ} {s : Finset ℝ} (v : ↥s → ↥(net d L 2)) (x : ℝ) : Space d :=
  if hx : x ∈ s then (v ⟨x,hx⟩).val else 0

/-- One finite decision, with at most 2d+3 rows per table. -/
def Grid (d L : ℕ) (h R : ℝ) : Prop :=
  ∀ m ∈ Finset.range (2*d+4), ∀ s ∈ (nodes L m).powerset,
    s.card ≤ m → ∀ v : ↥s → ↥(net d L 2),
      admissible s (readTable v) h → GridFit s (readTable v) L R

theorem nodes_sub {L m : ℕ} (hL : 0 < L) {s : Finset ℝ}
    (hs : s ∈ (nodes L m).powerset) : (s : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  intro t ht
  have h := Finset.mem_powerset.mp hs ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact mesh_mem hL (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem Grid.use {d L m : ℕ} {h R : ℝ} (HG : Grid d L h R)
    {s : Finset ℝ} (hm : m ≤ 2*d+3) (hs : s ⊆ nodes L m) (hc : s.card ≤ m)
    (f : ℝ → Space d) (hn : ∀ x ∈ s, f x ∈ net d L 2)
    (ha : admissible s f h) : GridFit s f L R := by
  let v : ↥s → ↥(net d L 2) := fun x => ⟨f x,hn _ x.property⟩
  have hv (x : ℝ) (hx : x ∈ s) : readTable v x = f x := by simp [readTable,hx,v]
  obtain ⟨hl,hu,hb,hD⟩ := ha
  have ha' : admissible s (readTable v) h := by
    refine ⟨hl,hu,fun x hx => ?_,?_⟩
    · rw [hv x hx]
      exact hb x hx
    · intro x hx y hy z hz hxy hyz
      rw [hv x hx, hv y hy, hv z hz]
      exact hD x hx y hy z hz hxy hyz
  obtain ⟨a,ha,b,hb,hb',hfit⟩ :=
    HG m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) s (Finset.mem_powerset.mpr hs) hc v ha'
  refine ⟨a,ha,b,hb,hb',fun t ht => ?_⟩
  rw [← hv t ht]
  exact hfit t ht

theorem Grid.mono {d L : ℕ} {h R T : ℝ} (HG : Grid d L h R) (hrt : R ≤ T) :
    Grid d L h T := by
  intro m hm s hs hc v ha
  obtain ⟨a,ha,b,hb,hb',hfit⟩ := HG m hm s hs hc v ha
  exact ⟨a,ha,b,hb,hb',fun t ht => (hfit t ht).trans hrt⟩

end Sharp
