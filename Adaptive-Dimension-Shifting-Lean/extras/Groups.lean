import Std

/-!
# Exact group width in rational logit coordinates

kineteq.ai research · Adaptive dimension shifting in language model training, §4.1

One representative per group suffices for the width obstruction. A shift shared by
all columns within a row is permitted. The lower bound uses elimination on explicit
finite dot products. The upper bound uses the tied simplex padded to any larger width.

The scalars here are rationals. In particular the score gap is a parameter. Actual
logs, exponentiation, square roots and limits of real matrices are outside this file.
-/

namespace Kineteq.Groups

abbrev Row := Nat → Rat

/-- The first n coordinates, numbered from zero. -/
def total : Nat → Row → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

def dot (n : Nat) (u v : Row) : Rat := total n (fun a => u a * v a)

def δ (i j : Nat) : Rat := if i = j then 1 else 0

private theorem cast_ne {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 :=
  Rat.ne_of_gt (Rat.natCast_pos.mpr h)

theorem total_congr {n : Nat} {f g : Row}
    (h : ∀ a, a < n → f a = g a) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (by intros; apply h; omega), h n (by omega)]

theorem total_const (n : Nat) (c : Rat) :
    total n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => change 0 = (0:Rat) * c; grind
  | succ n ih =>
    rw [total, ih, Rat.natCast_add]
    change _ = ((n:Rat) + 1) * c
    grind

theorem total_add (n : Nat) (u v : Row) :
    total n (fun a => u a + v a) = total n u + total n v := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

theorem total_sub (n : Nat) (u v : Row) :
    total n (fun a => u a - v a) = total n u - total n v := by
  induction n with
  | zero => simp only [total]; grind
  | succ n ih => simp only [total, ih]; grind

theorem total_mul (n : Nat) (c : Rat) (u : Row) :
    total n (fun a => c * u a) = c * total n u := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih]; grind

private theorem total_pick_if (n i : Nat) (u : Row) :
    total n (fun a => δ i a * u a) = if i < n then u i else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; unfold δ; split <;> split <;> split <;> grind

theorem total_pick {n i : Nat} (hi : i < n) (u : Row) :
    total n (fun a => δ i a * u a) = u i := by
  rw [total_pick_if, if_pos hi]

theorem total_delta {n i : Nat} (hi : i < n) : total n (δ i) = 1 := by
  simpa using total_pick hi (fun _ => 1)

theorem dot_sub_scaled (n : Nat) (u v w : Row) (c : Rat) :
    dot n (fun a => u a - c * v a) w = dot n u w - c * dot n v w := by
  unfold dot
  rw [← total_mul, ← total_sub]
  apply total_congr
  intros
  grind

/-- Embed group i in the first m coordinates. All remaining coordinates are zero. -/
def simplex (m i a : Nat) : Rat := if a < m then δ i a - 1 / (m : Rat) else 0

theorem padding {m x : Nat} (h : m ≤ x) (f : Row)
    (hz : ∀ a, m ≤ a → f a = 0) : total x f = total m f := by
  induction x with
  | zero => have : m = 0 := by omega
            subst m; rfl
  | succ x ih =>
    by_cases heq : m = x+1
    · rw [heq]
    rw [total, hz x (by omega), ih (by omega)]
    grind

theorem simplex_centered {m x i : Nat} (hi : i < m) (hx : m ≤ x) :
    total x (simplex m i) = 0 := by
  have hm : (m:Rat) ≠ 0 := cast_ne (by omega)
  rw [padding hx _ (by intro a ha; simp [simplex, Nat.not_lt.mpr ha])]
  have e : total m (simplex m i) = total m (fun a => δ i a - 1 / (m:Rat)) :=
    total_congr (by intro a ha; simp [simplex, ha])
  rw [e, total_sub, total_delta hi, total_const]
  grind

theorem simplex_gram {m x i j : Nat} (hi : i < m) (hj : j < m) (hx : m ≤ x) :
    dot x (simplex m i) (simplex m j) = δ i j - 1 / (m : Rat) := by
  unfold dot
  rw [padding hx _ (by intro a ha; simp [simplex, Nat.not_lt.mpr ha])]
  calc
    _ = total m (fun a => δ i a * simplex m j a - (1 / (m:Rat)) * simplex m j a) := by
      apply total_congr
      intro a ha
      simp only [simplex, if_pos ha]
      grind
    _ = _ := by
      rw [total_sub, total_pick hi, total_mul, simplex_centered hj (Nat.le_refl m)]
      simp [simplex, hi, δ, eq_comm]; grind

theorem simplex_variance {m x i : Nat} (hi : i < m) (hx : m ≤ x) :
    dot x (simplex m i) (simplex m i) / x = (1 - 1 / (m:Rat)) / x := by
  rw [simplex_gram hi hi hx]
  simp [δ]

/-- The gain is the desired separation multiplied by the normalization denominator.
Only nonvanishing of that denominator is used. -/
theorem tied_logits {m x i j : Nat} (hi : i < m) (hj : j < m) (hx : m ≤ x)
    (gap d : Rat) (hd : d ≠ 0) :
    dot x (fun a => (gap*d) * (simplex m i a / d)) (simplex m j) =
      gap * (δ i j - 1 / (m:Rat)) := by
  rw [← simplex_gram hi hj hx]
  unfold dot
  rw [← total_mul]
  apply total_congr
  intros
  grind

theorem logit_gap {m x i j : Nat} (hi : i < m) (hj : j < m) (hne : i ≠ j)
    (hx : m ≤ x) (gap d : Rat) (hd : d ≠ 0) :
    let h := fun a => (gap*d) * (simplex m i a / d)
    dot x h (simplex m i) - dot x h (simplex m j) = gap := by
  dsimp only
  rw [tied_logits hi hi hx gap d hd, tied_logits hi hj hx gap d hd]
  simp only [δ, if_neg hne]
  grind

/-- For two probability levels the cross-multiplied ratio and normalization
determine both entries, even if a normalizing constant was left unspecified. -/
theorem probabilities_unique (g other : Nat) (p q p' q' : Rat)
    (target : (g:Rat)*p + (other:Rat)*q = 1)
    (prediction : (g:Rat)*p' + (other:Rat)*q' = 1)
    (ratio : p'*q = q'*p) : p' = p ∧ q' = q := by
  grind

/-! ## Width obstruction by column elimination -/

/-- Skip a pivot index in the active rows and columns. -/
private def skip (p i : Nat) := if i < p then i else i+1

private theorem skip_lt {m i : Nat} (p : Nat) (hi : i < m) : skip p i < m+1 := by
  unfold skip; split <;> omega

private theorem skip_ne (p i : Nat) : p ≠ skip p i := by
  unfold skip; split <;> omega

private theorem skip_delta (p i j : Nat) : δ (skip p i) (skip p j) = δ i j := by
  unfold δ skip; grind

private theorem dot_succ (x : Nat) (u v : Row) :
    dot (x+1) u v = dot x u v + u x * v x := rfl

/-- A nonzero multiple of the m by m identity cannot factor through fewer than m
coordinates. Eliminate the last coordinate using a pivot row, if one exists. -/
theorem diagonal_width (m x : Nat) (u v : Nat → Row) (t : Rat) (ht : t ≠ 0)
    (h : ∀ i j, i < m → j < m → dot x (u i) (v j) = t * δ i j) : m ≤ x := by
  induction x generalizing m u v with
  | zero =>
    by_cases hm : 0 < m
    · have he := h 0 0 hm hm
      change (0:Rat) = t * 1 at he
      grind
    omega
  | succ x ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hp : ∃ p, p < m+1 ∧ u p x ≠ 0
      · obtain ⟨p, hp, hn⟩ := hp
        let c := fun i => u (skip p i) x / u p x
        let u' := fun i a => u (skip p i) a - c i * u p a
        let v' := fun j => v (skip p j)
        apply Nat.succ_le_succ
        apply ih m u' v'
        intro i j hi hj
        have hlast : u' i x = 0 := by
          dsimp [u', c]
          rw [Rat.div_mul_cancel hn]
          grind
        have h0 : δ p (skip p j) = 0 := if_neg (skip_ne p j)
        have hs : dot (x+1) (u' i) (v' j) = t * δ i j := by
          dsimp only [u', v']
          rw [dot_sub_scaled, h _ _ (skip_lt p hi) (skip_lt p hj),
            h _ _ hp (skip_lt p hj), h0, skip_delta]
          grind
        rw [dot_succ, hlast] at hs
        grind
      · have hzero (i) (hi : i < m+1) : u i x = 0 := by
          apply Classical.byContradiction
          intro hn
          exact hp ⟨i, hi, hn⟩
        have hsmall : m+1 ≤ x := by
          apply ih (m+1) u v
          intro i j hi hj
          have hs := h i j hi hj
          rw [dot_succ, hzero i hi] at hs
          grind
        omega

private theorem dot_shift (x : Nat) (y w : Row) (c : Rat) :
    dot x y (fun a => w a + c) = dot x y w + c * total x y := by
  unfold dot
  rw [← total_mul, ← total_add]
  apply total_congr
  intros
  grind

private theorem dot_sub (x : Nat) (y w v : Row) :
    dot x y (fun a => w a - v a) = dot x y w - dot x y v := by
  unfold dot
  rw [← total_sub]
  apply total_congr
  intros
  grind

private theorem dot_total (x m : Nat) (y : Row) (w : Nat → Row) :
    dot x y (fun a => total m (fun j => w j a)) =
      total m (fun j => dot x y (w j)) := by
  induction m with
  | zero =>
    simp only [total, dot]
    simp only [Rat.mul_zero, total_const]
  | succ m ih =>
    simp only [total, ← ih]
    unfold dot
    rw [← total_add]
    apply total_congr
    intros
    grind

/-- The representative rows have zero coordinate sum just before the learned
affine map. The map combines LayerNorm scale and shift with the output head.
The arbitrary row offset allows softmax normalization. -/
def Represents (m x : Nat) (gap : Rat) : Prop :=
  ∃ (y w : Nat → Row) (bias offset : Row),
    (∀ i, i < m → total x (y i) = 0) ∧
    ∀ i j, i < m → j < m → dot x (y i) (w j) + bias j = gap * δ i j + offset i

/-- Affine offsets can be absorbed without spending an extra coordinate. Shift
each zero-sum row by the first unit vector and include the bias in the weights. -/
theorem affine_width {m x : Nat} {gap : Rat} (hx : 0 < x) (hg : gap ≠ 0)
    (h : Represents m x gap) : m ≤ x := by
  by_cases hm : m = 0
  · omega
  have hm' : (m:Rat) ≠ 0 := cast_ne (by omega)
  obtain ⟨y,w,bias,offset,hy,hlog⟩ := h
  let u := fun i a => y i a + δ 0 a
  let v := fun j a => w j a + (bias j - w j 0)
  have hu (i) (hi : i < m) : total x (u i) = 1 := by
    dsimp only [u]
    rw [total_add, hy i hi, total_delta hx]
    grind
  have score (i j) (hi : i < m) (hj : j < m) :
      dot x (u i) (v j) = gap * δ i j + offset i := by
    dsimp only [v]
    rw [dot_shift, hu i hi]
    have hu' : dot x (u i) (w j) = dot x (y i) (w j) + w j 0 := by
      unfold dot
      rw [← total_pick hx (w j), ← total_add]
      apply total_congr
      intro a _
      dsimp only [u]
      grind
    rw [hu']
    have := hlog i j hi hj
    grind
  -- Subtract the row sum from m times each logit, then put back the gap.
  let s := fun a => total m (fun j => v j a)
  let z := fun j a => ((m:Rat) * v j a - s a) + gap
  have hsum (i) (hi : i < m) :
      dot x (u i) s = gap + (m:Rat) * offset i := by
    dsimp only [s]
    rw [dot_total]
    calc
      _ = total m (fun j => gap * δ i j + offset i) :=
        total_congr (fun j hj => score i j hi hj)
      _ = _ := by rw [total_add, total_mul, total_delta hi, total_const]; grind
  apply diagonal_width m x u z ((m:Rat)*gap) (by grind)
  intro i j hi hj
  dsimp only [z]
  rw [dot_shift, hu i hi, dot_sub, hsum i hi]
  have hmulg : dot x (u i) (fun a => (m:Rat) * v j a) = (m:Rat) * dot x (u i) (v j) := by
    unfold dot
    rw [← total_mul]
    apply total_congr
    intros
    grind
  rw [hmulg, score i j hi hj]
  grind

theorem tied_representation {m x : Nat} (hx : m ≤ x) (gap : Rat) :
    Represents m x gap := by
  refine ⟨simplex m, fun j a => gap * simplex m j a, fun _ => 0,
    fun _ => -(gap / (m:Rat)), fun _ hi => simplex_centered hi hx, ?_⟩
  intro i j hi hj
  have hd : dot x (simplex m i) (fun a => gap * simplex m j a) =
      gap * dot x (simplex m i) (simplex m j) := by
    unfold dot
    rw [← total_mul]
    apply total_congr
    intros
    grind
  rw [hd, simplex_gram hi hj hx]
  grind

/-- Rational representative-logit version of the exact width equivalence. -/
theorem exact_width {m x : Nat} {gap : Rat} (hx : 0 < x) (hg : gap ≠ 0) :
    Represents m x gap ↔ m ≤ x :=
  ⟨affine_width hx hg, fun h => tied_representation h gap⟩

end Kineteq.Groups
