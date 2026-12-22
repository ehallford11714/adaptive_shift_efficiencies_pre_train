import SharpBasic

/-!
# Strictly ordered discretization of finite sets of real time knots

Ordinary rounding can merge two nearby times. Adding a one-based rank to
the rounded-down numerator makes each time distinct. Using one-based ranks
also controls the lower error when all knots lie near the right endpoint.
-/

set_option autoImplicit false
namespace Sharp

theorem mesh_mem {L m i : ℕ} (hL : 0 < L) (hi : i ≤ L+m) :
    (i : ℝ) / (L+m : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < ((L+m : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast hi

theorem mesh {s : Finset ℝ} (hs : (s : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1)
    {L : ℕ} (hL : 0 < L) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (s : Set ℝ) ∧
      (∀ t ∈ s, |φ t - t| ≤ (s.card : ℝ) / L) ∧
      (∀ t ∈ s, ∃ i : ℕ, i ≤ L + s.card ∧ φ t = (i : ℝ) / (L + s.card : ℕ)) := by
  let lower (t : ℝ) := s.filter (· < t)
  let rank (t : ℝ) := (lower t).card + 1
  let idx (t : ℝ) := ⌊t * (L : ℝ)⌋₊ + rank t
  have hp : 0 < (L : ℝ) := by positivity
  have hd : 0 < ((L+s.card : ℕ) : ℝ) := by positivity
  have hr (t : ℝ) (ht : t ∈ s) : rank t ≤ s.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, ht, lt_irrefl t⟩)
  refine ⟨fun t => (idx t : ℝ) / (L+s.card : ℕ), ?_, ?_, ?_⟩
  · intro x hx y _hy hxy
    have sub : lower x ⊆ lower y := by
      intro t ht
      obtain ⟨hts, htx⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hts, htx.trans hxy⟩
    have low : lower x ⊂ lower y :=
      (Finset.ssubset_iff_of_subset sub).mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx,hxy⟩, fun h => (lt_irrefl x) (Finset.mem_filter.mp h).2⟩
    have hidx : idx x < idx y := Nat.add_lt_add_of_le_of_lt
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy.le hp.le))
      (Nat.add_lt_add_right (Finset.card_lt_card low) 1)
    exact div_lt_div_of_pos_right (by exact_mod_cast hidx) hd
  · intro t ht
    obtain ⟨h0,h1⟩ := hs ht
    have hfl := Nat.floor_le (mul_nonneg h0 hp.le)
    have hfr := Nat.lt_floor_add_one (t * (L : ℝ))
    have hrl : (1 : ℝ) ≤ rank t := by exact_mod_cast (Nat.le_add_left 1 (lower t).card)
    have hrr : (rank t : ℝ) ≤ s.card := by exact_mod_cast hr t ht
    have hnt : 0 ≤ t * (s.card : ℝ) := mul_nonneg h0 (by positivity)
    have hmt : t * (s.card : ℝ) ≤ s.card := mul_le_of_le_one_left (by positivity) h1
    have he : |(idx t : ℝ) - t * (L + s.card : ℕ)| ≤ (s.card : ℝ) := by
      unfold idx
      rw [Nat.cast_add _ (rank t), Nat.cast_add L s.card, mul_add]
      exact abs_le.mpr ⟨by linarith only [hfr, hrl, hmt], by linarith only [hfl,hrr,hnt]⟩
    have hc : (L : ℝ) ≤ (L+s.card : ℕ) := by exact_mod_cast Nat.le_add_right L s.card
    rw [div_sub' hd.ne', mul_comm _ t, abs_div, abs_of_pos hd]
    exact (div_le_div_of_nonneg_right he hd.le).trans
      (div_le_div_of_nonneg_left (by positivity) hp hc)
  · intro t ht
    have hfloor : ⌊t * (L : ℝ)⌋₊ ≤ L :=
      Nat.floor_le_of_le (mul_le_of_le_one_left hp.le (hs ht).2)
    exact ⟨idx t, Nat.add_le_add hfloor (hr t ht), rfl⟩

end Sharp
