import Std

/-!
# Shading theory — coordinate descriptions of color

A swatch is an element of X. A reading p : X → A may merge swatches.
A reversible chart additionally has a specified two-sided inverse.

The first section uses only observed labels. This makes the uniqueness claim
valid even when some labels in A never occur, or when X is empty.
The explicit chart operations and blue ramp below are computable.
-/

set_option autoImplicit false

namespace Shading
universe u v w z
variable {X : Type u} {A : Type v} {B : Type w} {D : Type z}

/-! ## 1. Arbitrary readings, including color families -/

/-- The labels that actually occur under p. -/
def Seen (p : X → A) := {a : A // ∃ x, p x = a}

def record (p : X → A) (x : X) : Seen p := ⟨p x, x, rfl⟩

/-- A p-label always determines a q-label. -/
def Refines (p : X → A) (q : X → B) : Prop :=
  ∀ x y, p x = p y → q x = q y

/-- T translates the observed labels of every swatch correctly. -/
def Matches (p : X → A) (q : X → B) (T : Seen p → Seen q) : Prop :=
  ∀ x, T (record p x) = record q x

theorem record_eq_iff (p : X → A) (x y : X) :
    record p x = record p y ↔ p x = p y :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem seen_has_source (p : X → A) (a : Seen p) : ∃ x, record p x = a := by
  obtain ⟨x, hx⟩ := a.property
  exact ⟨x, Subtype.ext hx⟩

theorem matches_unique {p : X → A} {q : X → B} {T U : Seen p → Seen q}
    (hT : Matches p q T) (hU : Matches p q U) : T = U := by
  funext a
  obtain ⟨x, rfl⟩ := seen_has_source p a
  exact (hT x).trans (hU x).symm

theorem matches_refines {p : X → A} {q : X → B} {T : Seen p → Seen q}
    (h : Matches p q T) : Refines p q := by
  intro x y he
  apply (record_eq_iff q x y).mp
  rw [← h x, ← h y, (record_eq_iff p x y).mpr he]

/-- Pick any representative. The next theorem proves that its choice is immaterial. -/
noncomputable def translate (p : X → A) (q : X → B) (_ : Refines p q)
    (a : Seen p) : Seen q :=
  record q (Classical.choose a.property)

theorem translate_matches (p : X → A) (q : X → B) (h : Refines p q) :
    Matches p q (translate p q h) := by
  intro x
  apply (record_eq_iff q _ _).mpr
  exact h _ x (Classical.choose_spec (record p x).property)

/-- Exact criterion for existence and uniqueness on observed labels. -/
theorem unique_translation_iff (p : X → A) (q : X → B) :
    (∃ T : Seen p → Seen q, Matches p q T ∧
      ∀ U : Seen p → Seen q, Matches p q U → U = T) ↔ Refines p q := by
  constructor
  · rintro ⟨_, hT, _⟩
    exact matches_refines hT
  · intro h
    exact ⟨translate p q h, translate_matches p q h,
      fun _ hU => matches_unique hU (translate_matches p q h)⟩

/-- A change of labels is reversible exactly when both readings
    identify the very same pairs of swatches. -/
theorem reversible_iff (p : X → A) (q : X → B) :
    (∃ T : Seen p → Seen q, ∃ U : Seen q → Seen p,
      Matches p q T ∧ Matches q p U ∧
      (∀ a, U (T a) = a) ∧ (∀ b, T (U b) = b)) ↔
    (∀ x y, p x = p y ↔ q x = q y) := by
  constructor
  · rintro ⟨_, _, ht, hu, _, _⟩ x y
    exact ⟨matches_refines ht x y, matches_refines hu x y⟩
  · intro h
    have hpq : Refines p q := fun x y => (h x y).mp
    have hqp : Refines q p := fun x y => (h x y).mpr
    have ht := translate_matches p q hpq
    have hu := translate_matches q p hqp
    refine ⟨_, _, ht, hu, ?_, ?_⟩
    · intro a
      obtain ⟨x, rfl⟩ := seen_has_source p a
      rw [ht x, hu x]
    · intro b
      obtain ⟨x, rfl⟩ := seen_has_source q b
      rw [hu x, ht x]

/-- A property can be read off p alone precisely when it is constant
    on every group of swatches merged by p. No choice is needed here. -/
theorem property_iff (p : X → A) (P : X → Prop) :
    (∃ R : A → Prop, ∀ x, R (p x) ↔ P x) ↔
    (∀ x y, p x = p y → (P x ↔ P y)) := by
  constructor
  · rintro ⟨R, hR⟩ x y hxy
    rw [← hR x, ← hR y, hxy]
  · intro h
    refine ⟨fun a => ∃ x, p x = a ∧ P x, ?_⟩
    intro x
    constructor
    · rintro ⟨y, hy, hP⟩
      exact (h y x hy).mp hP
    · exact fun hx => ⟨x, rfl, hx⟩

theorem refines_trans {p : X → A} {q : X → B} {r : X → D}
    (hpq : Refines p q) (hqr : Refines q r) : Refines p r :=
  fun x y h => hqr x y (hpq x y h)

theorem translate_self (p : X → A) :
    translate p p (fun _ _ h => h) = id :=
  matches_unique (translate_matches p p _) (fun _ => rfl)

/-- Intermediate palettes can be omitted whenever both translations exist. -/
theorem translate_comp {p : X → A} {q : X → B} {r : X → D}
    (hpq : Refines p q) (hqr : Refines q r) :
    translate q r hqr ∘ translate p q hpq = translate p r (refines_trans hpq hqr) := by
  apply matches_unique _ (translate_matches p r _)
  intro x
  rw [Function.comp_apply, translate_matches p q hpq x, translate_matches q r hqr x]

/-- Mixing descends to a palette exactly when replacing either input by
    a swatch of the same label cannot change the output label. -/
theorem palette_mix_iff (p : X → A) (m : X → X → X) :
    (∃ M : Seen p → Seen p → Seen p,
      ∀ x y, M (record p x) (record p y) = record p (m x y)) ↔
    (∀ x x' y y', p x = p x' → p y = p y' → p (m x y) = p (m x' y')) := by
  constructor
  · rintro ⟨M, hM⟩ x x' y y' hx hy
    apply (record_eq_iff p _ _).mp
    rw [← hM, ← hM, (record_eq_iff p x x').mpr hx, (record_eq_iff p y y').mpr hy]
  · intro h
    refine ⟨fun a b => record p (m (Classical.choose a.property)
      (Classical.choose b.property)), ?_⟩
    intro x y
    apply (record_eq_iff p _ _).mpr
    exact h _ x _ y (Classical.choose_spec (record p x).property)
      (Classical.choose_spec (record p y).property)

/-! ## 2. Reversible charts -/

structure Chart (X : Type u) (A : Type v) where
  encode : X → A
  decode : A → X
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ a, encode (decode a) = a

namespace Chart
variable (s : Chart X A) (t : Chart X B) (r : Chart X D)

/-- Decode with the old chart and encode with the new one. -/
def change (a : A) : B := t.encode (s.decode a)

@[simp] theorem change_encode (x : X) :
    change s t (s.encode x) = t.encode x := by
  unfold change
  rw [s.decode_encode]

@[simp] theorem decode_change (a : A) :
    t.decode (change s t a) = s.decode a :=
  t.decode_encode _

/-- Derivation by uniqueness from the agreement equation. -/
theorem change_iff (F : A → B) :
    (∀ x, F (s.encode x) = t.encode x) ↔ F = change s t := by
  constructor
  · intro h
    funext a
    have e := h (s.decode a)
    rw [s.encode_decode] at e
    exact e
  · rintro rfl
    exact change_encode s t

@[simp] theorem change_self (a : A) : change s s a = a :=
  s.encode_decode a

theorem change_comp (a : A) : change t r (change s t a) = change s r a := by
  unfold change
  rw [t.decode_encode]

@[simp] theorem round_trip (a : A) : change t s (change s t a) = a := by
  rw [change_comp, change_self]

theorem change_eq_iff (a b : A) : change s t a = change s t b ↔ a = b := by
  constructor
  · intro h
    have hr := congrArg (change t s) h
    simpa only [round_trip] using hr
  · exact congrArg _

/-- Read an observable on the underlying swatch. The codomain can also be Prop. -/
def observe (f : X → D) (a : A) : D := f (s.decode a)

theorem observe_change (f : X → D) (a : A) :
    observe t f (change s t a) = observe s f a := by
  unfold observe
  rw [decode_change]

/-- Transport a two-swatch comparison, such as a physical distance. -/
def compareBy (k : X → X → D) (a b : A) : D := k (s.decode a) (s.decode b)

theorem compare_change (k : X → X → D) (a b : A) :
    compareBy t k (change s t a) (change s t b) = compareBy s k a b := by
  unfold compareBy
  rw [decode_change, decode_change]

/-- The same mixing operation written in this chart's coordinates. -/
def mix (m : X → X → X) (a b : A) : A := s.encode (m (s.decode a) (s.decode b))

theorem mix_change (m : X → X → X) (a b : A) :
    change s t (mix s m a b) = mix t m (change s t a) (change s t b) := by
  unfold mix
  rw [change_encode, decode_change, decode_change]

/-- Exact test for keeping two preassigned formulas, without redefining either. -/
theorem fixed_comparison_iff (f : A → A → D) (g : B → B → D) :
    (∀ a b, g (change s t a) (change s t b) = f a b) ↔
    (∀ x y, g (t.encode x) (t.encode y) = f (s.encode x) (s.encode y)) := by
  constructor
  · intro h x y
    simpa only [change_encode] using h (s.encode x) (s.encode y)
  · intro h a b
    simpa only [change, s.encode_decode] using h (s.decode a) (s.decode b)

end Chart

/-! ## 3. A finite blue ramp

The numbers below describe an idealized studio scale. The cutoff is a
modeling convention and carries no claim about human color perception.
-/

namespace BlueRamp

abbrev Level := Fin 101

def flip (b : Level) : Level := ⟨100 - b.val, by omega⟩

theorem flip_twice (b : Level) : flip (flip b) = b := by
  apply Fin.ext
  simp only [flip]
  omega

def brightness : Chart Level Level := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
def darkness : Chart Level Level := ⟨flip, flip, flip_twice, flip_twice⟩

theorem ramp_change (b : Level) : Chart.change brightness darkness b = flip b := rfl

def navy (b : Level) : Prop := b.val ≤ 25

theorem navy_in_darkness (b : Level) :
    navy b ↔ 75 ≤ (Chart.change brightness darkness b).val := by
  rw [ramp_change]
  unfold navy flip
  simp only
  omega

theorem same_cutoff_fails : navy 20 ∧ ¬ navy (Chart.change brightness darkness 20) := by
  unfold navy
  decide

theorem order_reversed (x y : Level) : flip x ≤ flip y ↔ y ≤ x := by
  simp only [Fin.le_def, flip]
  omega

def gap (x y : Level) : Nat := (x.val - y.val) + (y.val - x.val)

theorem gap_preserved (x y : Level) : gap (flip x) (flip y) = gap x y := by
  simp only [gap, flip]
  omega

/-- The two-band palette records only the answer to the navy question. -/
def band (x : Level) : Bool := decide (x.val ≤ 25)

def halfway (x y : Level) : Level := ⟨(x.val + y.val) / 2, by omega⟩

/-- 20 and 22 agree on the band. Mixed with 30, their exact midpoints
    25 and 26 fall in opposite bands. -/
theorem no_label_mix :
    ¬ ∃ M : Seen band → Seen band → Seen band,
      ∀ x y, M (record band x) (record band y) = record band (halfway x y) := by
  intro h
  have he := (palette_mix_iff band halfway).mp h 20 22 30 30 (by decide) rfl
  exact (by decide : band (halfway 20 30) ≠ band (halfway 22 30)) he

/-- Two blue swatches and an amber swatch. -/
inductive Swatch where
  | navyBlue | skyBlue | amber
  deriving DecidableEq

inductive Family where
  | blue | orange
  deriving DecidableEq

def hue : Swatch → Family
  | .navyBlue | .skyBlue => .blue
  | .amber => .orange

theorem blue_survives :
    ∃ R : Family → Prop, ∀ x, R (hue x) ↔ (x = .navyBlue ∨ x = .skyBlue) := by
  refine ⟨fun f => f = .blue, ?_⟩
  intro x
  cases x <;> simp [hue]

theorem navy_lost :
    ¬ ∃ R : Family → Prop, ∀ x, R (hue x) ↔ x = .navyBlue := by
  intro h
  have e := (property_iff hue (fun x => x = .navyBlue)).mp h .navyBlue .skyBlue rfl
  exact Swatch.noConfusion (e.mp rfl)

theorem no_exact_reverse :
    ¬ ∃ T : Seen hue → Seen (id : Swatch → Swatch), Matches hue id T := by
  rintro ⟨T, h⟩
  exact Swatch.noConfusion (matches_refines h .navyBlue .skyBlue rfl)

end BlueRamp
end Shading
