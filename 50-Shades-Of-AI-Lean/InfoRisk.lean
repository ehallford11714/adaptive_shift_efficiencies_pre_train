import SharpBasic
import Shading

/-!
# Squared loss, information and the decoder class

All sums are taken over a finite population X. Probability normalization
is optional. The reading alphabet can be arbitrary and its unused labels
have no effect on these identities. The weighted mean is zero on null
fibers by the convention for division by zero in Lean.

A scalar binary task gives the one-coordinate convention for Brier loss.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Risk

open Finset
open scoped Classical

variable {X A B : Type*} [Fintype X]

def fiber (p : X → A) (a : A) : Finset X := univ.filter fun x => p x = a

def mass (w : X → ℝ) (p : X → A) (a : A) : ℝ := ∑ x ∈ fiber p a, w x

def mean (w : X → ℝ) (p : X → A) (q : X → ℝ) (a : A) : ℝ :=
  (∑ x ∈ fiber p a, w x * q x) / mass w p a

def estimate (w : X → ℝ) (p : X → A) (q : X → ℝ) : X → ℝ :=
  fun x => mean w p q (p x)

def discrepancy (w q g : X → ℝ) : ℝ := ∑ x, w x * (q x - g x)^2

def loss (w : X → ℝ) (p : X → A) (q : X → ℝ) (f : A → ℝ) : ℝ :=
  discrepancy w q (f ∘ p)

def irreducible (w : X → ℝ) (p : X → A) (q : X → ℝ) : ℝ :=
  discrepancy w q (estimate w p q)

/-- The value is used with a nonempty class of decoders. -/
def optimal (w : X → ℝ) (p : X → A) (q : X → ℝ) (F : Set (A → ℝ)) : ℝ :=
  sInf (loss w p q '' F)

/-- The cost of the decoder restriction is the optimal risk on the conditional mean. -/
def penalty (w : X → ℝ) (p : X → A) (q : X → ℝ) (F : Set (A → ℝ)) : ℝ :=
  optimal w p (estimate w p q) F

def gain (w : X → ℝ) (p : X → A) (r : X → B) (q : X → ℝ) : ℝ :=
  discrepancy w (estimate w p q) (estimate w r q)

variable {w : X → ℝ} {p : X → A} {r : X → B} {q g : X → ℝ}

theorem discrepancy_nonneg (hw : ∀ x, 0 ≤ w x) (q g : X → ℝ) :
    0 ≤ discrepancy w q g :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

theorem discrepancy_zero_iff (hw : ∀ x, 0 ≤ w x) :
    discrepancy w q g = 0 ↔ ∀ x, 0 < w x → q x = g x := by
  unfold discrepancy
  rw [sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))]
  constructor
  · intro h x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (h x (mem_univ x))).resolve_left hx.ne'))
  · intro h x _
    rcases (hw x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    · rw [h x hx, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero]

/-- The residual integrates to zero on each fiber, including null ones. -/
theorem mean_residual (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (a : A) :
    ∑ x ∈ fiber p a, w x * (q x - mean w p q a) = 0 := by
  by_cases hz : mass w p a = 0
  · have hn := (sum_eq_zero_iff_of_nonneg (s := fiber p a) (f := w)
      (fun x _ => hw x)).mp hz
    exact sum_eq_zero fun x hx => by rw [hn x hx, zero_mul]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  change (∑ x ∈ fiber p a, w x * q x) - mass w p a * mean w p q a = 0
  rw [mean, mul_div_cancel₀ _ hz, sub_self]

theorem orthogonal (hw : ∀ x, 0 ≤ w x) (q : X → ℝ) (hg : Shading.Refines p g) :
    ∑ x, w x * (q x - estimate w p q x) * g x = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image p)
      (g := p) (fun x hx => mem_image_of_mem p hx)]
  apply sum_eq_zero
  intro a ha
  obtain ⟨y, _, rfl⟩ := mem_image.mp ha
  calc
    _ = ∑ x ∈ fiber p (p y), w x * (q x - mean w p q (p y)) * g y := by
      apply sum_congr rfl
      intro x hx
      have hxy : p x = p y := (mem_filter.mp hx).2
      rw [estimate, hxy, hg x y hxy]
    _ = 0 := by rw [← sum_mul, mean_residual hw, zero_mul]

theorem pythagoras (hw : ∀ x, 0 ≤ w x) (q : X → ℝ) (hg : Shading.Refines p g) :
    discrepancy w q g = irreducible w p q + discrepancy w (estimate w p q) g := by
  have ho := orthogonal hw q (p := p) (g := fun x => estimate w p q x - g x)
    (fun x y hxy => by dsimp [estimate]; rw [hxy, hg x y hxy])
  unfold irreducible discrepancy
  calc
    _ = (∑ x, w x * (q x - estimate w p q x)^2) +
          (∑ x, w x * (estimate w p q x - g x)^2) +
          2 * ∑ x, w x * (q x - estimate w p q x) * (estimate w p q x - g x) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [ho, mul_zero, add_zero]

theorem decomposition (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (f : A → ℝ) :
    loss w p q f = irreducible w p q + loss w p (estimate w p q) f :=
  pythagoras hw q (g := f ∘ p) (p := p) fun _ _ h => congrArg f h

theorem refinement_identity (hw : ∀ x, 0 ≤ w x) (h : Shading.Refines p r) (q : X → ℝ) :
    irreducible w r q = irreducible w p q + gain w p r q :=
  pythagoras hw q (p := p) (g := estimate w r q)
    (fun x y hxy => congrArg (mean w r q) (h x y hxy))

theorem refinement_eq_iff (hw : ∀ x, 0 ≤ w x) (h : Shading.Refines p r) (q : X → ℝ) :
    irreducible w r q = irreducible w p q ↔
      ∀ x, 0 < w x → estimate w p q x = estimate w r q x := by
  rw [refinement_identity hw h, add_eq_left, gain, discrepancy_zero_iff hw]

theorem irreducible_zero_iff (hw : ∀ x, 0 < w x) :
    irreducible w p q = 0 ↔ Shading.Refines p q := by
  have hw' : ∀ x, 0 ≤ w x := fun x => (hw x).le
  constructor
  · intro h x y hxy
    have ht := (discrepancy_zero_iff hw').mp (show discrepancy w q (estimate w p q) = 0 from h)
    rw [ht x (hw x), ht y (hw y), estimate, estimate, hxy]
  · intro h
    have hp := pythagoras hw' q h
    have hh : discrepancy w q q = 0 := (discrepancy_zero_iff hw').mpr (fun _ _ => rfl)
    have hnn : 0 ≤ irreducible w p q := discrepancy_nonneg hw' _ _
    linarith [discrepancy_nonneg hw' (estimate w p q) q]

theorem loss_bddBelow (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (F : Set (A → ℝ)) :
    BddBelow (loss w p q '' F) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact discrepancy_nonneg hw q (f ∘ p)

theorem optimal_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) {F : Set (A → ℝ)}
    (hF : F.Nonempty) : 0 ≤ optimal w p q F :=
  by
    apply le_csInf (hF.image _)
    rintro _ ⟨f, _, rfl⟩
    exact discrepancy_nonneg hw q (f ∘ p)

variable {F : Set (A → ℝ)} {G : Set (B → ℝ)}

theorem optimal_le (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    {f : A → ℝ} (hf : f ∈ F) : optimal w p q F ≤ loss w p q f :=
  csInf_le (loss_bddBelow hw p q F) (Set.mem_image_of_mem _ hf)

/-- This identity does not assume that the restricted optimum is attained. -/
theorem optimal_decomposition (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ)
    (hF : F.Nonempty) :
    optimal w p q F = irreducible w p q + penalty w p q F := by
  apply le_antisymm
  · rw [add_comm, ← sub_le_iff_le_add]
    apply le_csInf (hF.image (loss w p (estimate w p q)))
    rintro _ ⟨f, hf, rfl⟩
    linarith only [decomposition hw p q f, optimal_le hw p q hf]
  · apply le_csInf (hF.image (loss w p q))
    rintro _ ⟨f, hf, rfl⟩
    rw [decomposition hw p q f]
    exact add_le_add_left (optimal_le hw p (estimate w p q) hf) _

theorem penalty_zero_of_mean_mem (hw : ∀ x, 0 ≤ w x) (h : mean w p q ∈ F) :
    penalty w p q F = 0 := by
  have hzero : loss w p (estimate w p q) (mean w p q) = 0 :=
    (discrepancy_zero_iff hw).mpr fun _ _ => rfl
  exact le_antisymm ((optimal_le hw p _ h).trans hzero.le)
    (optimal_nonneg hw p _ (show F.Nonempty from ⟨_,h⟩))

theorem unrestricted (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) :
    optimal w p q Set.univ = irreducible w p q := by
  rw [optimal_decomposition hw p q Set.univ_nonempty,
    penalty_zero_of_mean_mem hw (Set.mem_univ _), add_zero]

/-- Compare a fine reading p against a coarser reading r, with unrelated decoder classes. -/
theorem comparison_identity (hw : ∀ x, 0 ≤ w x) (h : Shading.Refines p r)
    (q : X → ℝ) (hF : F.Nonempty) (hG : G.Nonempty) :
    optimal w p q F - optimal w r q G =
      penalty w p q F - penalty w r q G - gain w p r q := by
  rw [optimal_decomposition hw p q hF, optimal_decomposition hw r q hG,
    refinement_identity hw h]
  ring

theorem comparison_iff (hw : ∀ x, 0 ≤ w x) (h : Shading.Refines p r)
    (q : X → ℝ) (hF : F.Nonempty) (hG : G.Nonempty) :
    optimal w p q F ≤ optimal w r q G ↔
      penalty w p q F - penalty w r q G ≤ gain w p r q := by
  rw [← sub_nonpos, comparison_identity hw h q hF hG, sub_nonpos]

/-- A sufficient simulation condition for a refinement to preserve restricted performance. -/
theorem optimal_le_of_simulation (hw : ∀ x, 0 ≤ w x) (q : X → ℝ) (hG : G.Nonempty)
    (hsim : ∀ g ∈ G, ∃ f ∈ F, ∀ x, 0 < w x → f (p x) = g (r x)) :
    optimal w p q F ≤ optimal w r q G := by
  apply le_csInf (hG.image (loss w r q))
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨f, hf, hfg⟩ := hsim g hg
  apply (optimal_le hw p q hf).trans
  apply le_of_eq
  unfold loss discrepancy
  apply sum_congr rfl
  intro x _
  rcases (hw x).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · simp only [Function.comp_apply, hfg x h]

end ShadeInfo.Risk
