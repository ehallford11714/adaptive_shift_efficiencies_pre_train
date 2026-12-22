import PartBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-!
# Address width and program capacity are different counting questions

In the first part, one symbol is selected per input. The decoder and
the partition itself are free. In the second, the interpreter is fixed
across an entire family of required behaviors. Every varied bit must
be accounted for as a parameter bit or as side data.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.ScaleStorage
open PartBounds

section Address
variable {X A : Type*} [Fintype X] [PseudoMetricSpace A]
    {K Δ η : ℝ} {m k l : ℕ} {p : X → A}

omit [Fintype X] in
theorem admit_larger (h : Admits p K Δ m η k) (hkl : k ≤ l) :
    Admits p K Δ m η l := by
  obtain ⟨Y, i, r, L, c, hL, he, hc⟩ := h
  exact ⟨Y, i, r, L, (Fin.castLEEmb hkl) ∘ c, hL, he,
    fun x y hxy => hc x y ((Fin.castLEEmb hkl).injective hxy)⟩

/-- The decoder may assign arbitrary geometries to the address values. -/
theorem address_capacity_iff (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ)
    (hη : 0 ≤ η) (a : ℕ) :
    Admits p K Δ m η (2 ^ a) ↔ alphabet p K Δ m η ≤ 2 ^ a := by
  constructor
  · exact fun h => Nat.sInf_le (s := {j | Admits p K Δ m η j}) h
  · exact admit_larger (alphabet_attained p hK Δ m hη)

theorem address_bits_iff (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ)
    (hη : 0 ≤ η) (a : ℕ) :
    Admits p K Δ m η (2 ^ a) ↔ Nat.clog 2 (alphabet p K Δ m η) ≤ a :=
  (address_capacity_iff p hK Δ m hη a).trans (Nat.le_pow_iff_clog_le (by decide))

theorem minimum_address (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (hη : 0 ≤ η) :
    IsLeast {a : ℕ | Admits p K Δ m η (2 ^ a)} (Nat.clog 2 (alphabet p K Δ m η)) :=
  ⟨(address_bits_iff p hK Δ m hη _).mpr le_rfl,
    fun a ha => (address_bits_iff p hK Δ m hη a).mp ha⟩
end Address

/-- N slots, each b bits wide, and a side channel of s bits. -/
abbrev Payload (b N s : ℕ) := (Fin N → Fin (2 ^ b)) × Fin (2 ^ s)

theorem payload_card (b N s : ℕ) :
    Fintype.card (Payload b N s) = 2 ^ (b*N+s) := by
  simp only [Payload, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_add, pow_mul]

variable {I Y : Type*} [Fintype I] {b N s : ℕ}

/-- The same interpreter must realize each target for some payload.
Targets may allow multiple acceptable behaviors if their acceptance sets
are disjoint. -/
theorem family_count (run : Payload b N s → Y) (accept : I → Y → Prop)
    (sep : ∀ i j y, accept i y → accept j y → i = j)
    (cover : ∀ i, ∃ z, accept i (run z)) :
    Fintype.card I ≤ 2 ^ (b*N+s) := by
  choose code hc using cover
  have hi : Function.Injective code := by
    intro i j e
    exact sep i j (run (code j)) (e ▸ hc i) (hc j)
  rw [← payload_card]
  exact Fintype.card_le_of_injective code hi

theorem family_bits (run : Payload b N s → Y) (accept : I → Y → Prop)
    (sep : ∀ i j y, accept i y → accept j y → i = j)
    (cover : ∀ i, ∃ z, accept i (run z)) :
    Nat.clog 2 (Fintype.card I) ≤ b*N+s :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (family_count run accept sep cover)

/-- Natural subtraction clips the bit deficit below at zero. -/
theorem parameter_floor (run : Payload b N s → Y) (accept : I → Y → Prop)
    (sep : ∀ i j y, accept i y → accept j y → i = j)
    (cover : ∀ i, ∃ z, accept i (run z)) (hb : 0 < b) :
    (Nat.clog 2 (Fintype.card I) - s + (b - 1)) / b ≤ N := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, Nat.mul_comm N b]
  have h := family_bits run accept sep cover
  omega

/-- Tight for an unrestricted lookup table when its description is free. -/
theorem unrestricted_iff [Nonempty I] (b N s : ℕ) :
    (∃ run : Payload b N s → I, Function.Surjective run) ↔
      Fintype.card I ≤ 2 ^ (b*N+s) := by
  rw [← payload_card]
  constructor
  · rintro ⟨run,hr⟩
    exact Fintype.card_le_of_surjective run hr
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨Function.invFun f, (Function.leftInverse_invFun f.injective).surjective⟩

/-- The family of *all* Boolean tables on n sites requires at least n bits. -/
theorem all_binary_tables (n : ℕ) (run : Payload b N s → Fin n → Fin 2)
    (h : Function.Surjective run) : n ≤ b*N+s := by
  have hn := Fintype.card_le_of_surjective run h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, payload_card] at hn
  simpa only [Nat.clog_pow 2 n (by decide)] using
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp hn

/-- If the interpreter is free to hard-code a single fixed behavior,
that behavior alone places no positive lower bound on variable bits. -/
theorem singleton (target : Y) :
    ∃ run : Payload 0 0 0 → Y, ∀ z, run z = target :=
  ⟨fun _ => target, fun _ => rfl⟩

end ShadeInfo.ScaleStorage
