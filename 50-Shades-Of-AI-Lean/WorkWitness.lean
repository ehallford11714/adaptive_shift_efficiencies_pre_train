import WorkPolicy

/-!
# Integer evidence for a geometric work floor

Each witness comes from two nonzero finite floating point vectors viewed
as exact dyadic numbers. Clear positive denominators separately for the
two rows. Store the two integer squared norms, integer inner product,
a lower bound on the product of the norms, and a proposed lower distance
in thousandths. Integer checks do not trust a floating point square root.
The premise linking these integers to a measured path remains explicit.
-/
set_option autoImplicit false
namespace ShadeInfo.Witness
open Finset Path Decode DecodeBall

structure Row where
  a : ℕ
  b : ℕ
  dot : ℤ
  root : ℕ
  t : ℕ
  deriving Repr

def Valid (u : Row) : Prop :=
  0 < u.root ∧ u.root^2 ≤ u.a*u.b ∧ u.t^2 ≤ 2000000 ∧
    2000000 * u.dot ≤ ((2000000 - (u.t:ℤ)^2) * u.root)

instance (u : Row) : Decidable (Valid u) := by unfold Valid; infer_instance

/-- The two reals are the norm product and the normalized chord distance. -/
def Represents (u : Row) (s d : ℝ) : Prop :=
  0 < s ∧ s^2 = (u.a:ℝ)*u.b ∧ 0 ≤ d ∧ d^2 = 2 - 2*(u.dot:ℝ)/s

theorem chord {u : Row} (hv : Valid u) {s d : ℝ} (hr : Represents u s d) :
    (u.t:ℝ)/1000 ≤ d := by
  rcases hv with ⟨_,hb,ht,hc⟩
  rcases hr with ⟨hs,hsq,hd,hdsq⟩
  have hb' : (u.root:ℝ)^2 ≤ (u.a:ℝ)*u.b := by exact_mod_cast hb
  have hroot : (u.root:ℝ) ≤ s := by nlinarith
  have ht' : (u.t:ℝ)^2 ≤ 2000000 := by exact_mod_cast ht
  have hc' : 2000000 * (u.dot:ℝ) ≤ ((2000000 - (u.t:ℝ)^2) * u.root) := by exact_mod_cast hc
  have hbound := hc'.trans (mul_le_mul_of_nonneg_left hroot (sub_nonneg.mpr ht'))
  have hdiv : 2 * (u.dot:ℝ) / s ≤ 2 - (u.t:ℝ)^2/1000000 := by
    apply (div_le_iff₀ hs).mpr
    linarith only [hbound]
  have hd2 : ((u.t:ℝ)/1000)^2 ≤ d^2 := by linarith only [hdiv,hdsq]
  nlinarith

/-- Sum of independently witnessed bounds. -/
theorem length_lower {n : ℕ} (rows : Fin n → Row) (m : Fin n → ℝ)
    (hv : ∀ i, Valid (rows i))
    (h : ∀ i, ∃ s d, Represents (rows i) s d ∧ d ≤ m i) :
    ((∑ i, (rows i).t : ℕ) : ℝ)/1000 ≤ ∑ i, m i := by
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨s,d,hi,hd⟩ := h i
  exact (chord (hv i) hi).trans hd

variable {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]

theorem path_lower {n : ℕ} (rows : Fin n → Row) (p : ℕ → X → A)
    (hv : ∀ i, Valid (rows i))
    (h : ∀ i, ∃ s x, Represents (rows i) s (dist (p i x) (p (i.val+1) x))) :
    ((∑ i, (rows i).t : ℕ) : ℝ)/1000 ≤ total movement p n := by
  rw [total, ← Fin.sum_univ_eq_sum_range]
  apply length_lower rows _ hv
  intro i
  obtain ⟨s,x,hx⟩ := h i
  exact ⟨s,_,hx,displacement_le _ _ x⟩

/-- This also applies to a different unit-ball path whose length is
required to reach the certified amount. No endpoint-only implication. -/
theorem five_steps {p : ℕ → X → A} {k : ℕ} {c : A}
    (h : InBall p k c 1) (hm : 8 < total movement p k) :
    5 ≤ k := by
  have hb : Capped p k (2*1) :=
    fun _ ht => movement_cap h ht.le (Nat.succ_le_of_lt ht)
  have hb' := path_cap hb
  have hc : (4:ℝ) < k := by linarith
  have : 4 < k := by exact_mod_cast hc
  exact this

theorem mac_floor {p : ℕ → X → A} {k : ℕ} {c : A}
    (a : Shape) (s : ℕ) (h : InBall p k c 1) (hm : 8 < total movement p k) :
    macs a s 5 ≤ macs a s k :=
  macs_mono a s (five_steps h hm)
end ShadeInfo.Witness
