namespace MetaphysicalCollider

-- @snippet:plato_world
/-- Ambient ontology for Plato's *Parmenides* (130e–132a):
    at least two distinct concrete particulars that are `Large`,
    plus Platonic Eponymy/Transmission (`part_encodes_large`: *Phaedo* 100c / *Parmenides* 130e5–131a2). -/
structure PlatoWorld (U : Type) where
  Form               : U → Prop       -- Concrete x := ¬ Form x
  Large              : U → Prop       -- Exemplary sensible property
  EncodesLarge       : U → Prop       -- "f is a Form of Largeness" (pros heauto / Zalta encoding)
  Part               : U → U → Prop   -- Part x f = "x participates in f"
  encodes_form       : ∀ f, EncodesLarge f → Form f
  part_to_form       : ∀ x f, Part x f → Form f
  part_encodes_large : ∀ x f, EncodesLarge f → Part x f → Large x
  two_large_particulars :
    ∃ x y : U, x ≠ y ∧ ¬ Form x ∧ ¬ Form y ∧ Large x ∧ Large y
-- @end:plato_world

-- @snippet:six_axioms
/-- Bit 0: Plato's One-over-Many over finite lists (*Parmenides* 132a1–b2).
    Note: quantifier strength matters—see `Benchmarks.lean` for `PairOOM` (`Fin 5`),
    `ListOOM` (`Nat`-only), and `SetOOM` (`∅` without `Unique`). -/
def OOM {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ (xs : List U), xs.Nodup → xs.length ≥ 2 → (∀ x ∈ xs, W.Large x) →
    ∃ f, W.EncodesLarge f ∧ ∀ x ∈ xs, W.Part x f

/-- Bit 1: Plato's Exemplifying Self-Predication (*Parmenides* 132a6–b2).
    Turning this OFF preserves *pros heauto* / encoding (`EncodesLarge f`) while dropping
    *pros ta alla* / exemplifying (`Large f`), per Meinwald (1991/1992) and Pelletier & Zalta (2000). -/
def SP {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f, W.EncodesLarge f → W.Large f

/-- Bit 2: Non-Identity / Non-Self-Explanation (*Parmenides* 132a6–b2; cf. Vlastos 1954/1969, Cohen 1971). -/
def NI {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x, ¬ W.Part x x

/-- Bit 3: Plato's Unique Form of Largeness (*Parmenides* 132a / *Republic* X 597c). -/
def Unique {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f g, W.EncodesLarge f → W.EncodesLarge g → f = g

/-- Bit 4: Two-Level Type Flatness (inspired by Aristotle's refusal to treat universals
    as *tode ti* substances participating in higher Forms: *Metaphysics* Z.13 1038b34–1039a3;
    cf. *Sophistical Refutations* 22, 178b36–179a10). -/
def AristotleFlat {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x f, W.Part x f → ¬ W.Form x

/-- Bit 5: Platonic PII / Leibniz over Form-Grounded Properties (*Monadology* §9 / Clarke IV §4,
    assuming all qualitative differences among concrete `Large` particulars are grounded in
    Form participation—no un-Form-backed nominalist properties). -/
def Leibniz {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y, ¬ W.Form x → ¬ W.Form y →
    (W.Large x ↔ W.Large y) →
    (∀ f, W.Part x f ↔ W.Part y f) →
    x = y

/-- Explicit alias emphasizing that Bit 5 bundles Leibniz's PII with Form-grounded property realism. -/
abbrev PlatonicPII := @Leibniz
-- @end:six_axioms

/-- Helper lemma discharging `OOM` on finite models without deciding over `List (Fin n)`. -/
theorem oom_of_universal_form {U : Type} (W : PlatoWorld U) (f : U)
    (hf : W.EncodesLarge f) (hcover : ∀ x, W.Large x → W.Part x f) : OOM W :=
  fun _ _ _ hLarge => ⟨f, hf, fun x hx => hcover x (hLarge x hx)⟩

/-- Six-bit switchboard configuration (left-to-right bitstring order). -/
structure Mask where
  oom     : Bool
  sp      : Bool
  ni      : Bool
  unique  : Bool
  flat    : Bool
  leibniz : Bool
  deriving DecidableEq, Repr

def Mask.toBitString (m : Mask) : String :=
  let b (x : Bool) : String := if x then "1" else "0"
  b m.oom ++ b m.sp ++ b m.ni ++ b m.unique ++ b m.flat ++ b m.leibniz

def Mask.ofFin64 (k : Fin 64) : Mask :=
  let n := k.val
  { oom     := (n / 32) % 2 == 1
    sp      := (n / 16) % 2 == 1
    ni      := (n / 8) % 2 == 1
    unique  := (n / 4) % 2 == 1
    flat    := (n / 2) % 2 == 1
    leibniz := n % 2 == 1 }

def Mask.toFin64 (m : Mask) : Fin 64 :=
  let b (x : Bool) : Nat := if x then 1 else 0
  let v := b m.oom * 32 + b m.sp * 16 + b m.ni * 8 + b m.unique * 4 + b m.flat * 2 + b m.leibniz
  ⟨v, by
    cases m with
    | mk oom sp ni unique flat leibniz =>
      cases oom <;> cases sp <;> cases ni <;> cases unique <;> cases flat <;> cases leibniz <;> decide⟩

theorem Mask.ofFin64_toFin64 (m : Mask) : Mask.ofFin64 (Mask.toFin64 m) = m := by
  cases m with
  | mk oom sp ni unique flat leibniz =>
    cases oom <;> cases sp <;> cases ni <;> cases unique <;> cases flat <;> cases leibniz <;> rfl

theorem Mask.toFin64_ofFin64 : ∀ k : Fin 64, Mask.toFin64 (Mask.ofFin64 k) = k := by
  decide

/-- Satisfaction of all enabled axioms in a `Mask`. -/
def Satisfies {U : Type} (m : Mask) (W : PlatoWorld U) : Prop :=
  (m.oom     = true → OOM W) ∧
  (m.sp      = true → SP W) ∧
  (m.ni      = true → NI W) ∧
  (m.unique  = true → Unique W) ∧
  (m.flat    = true → AristotleFlat W) ∧
  (m.leibniz = true → Leibniz W)

/-- Computable finite witness (`Bool`-backed) that erases cleanly to `PlatoWorld (Fin n)`
    and serializes directly into the static web collider dataset. -/
structure FiniteWorld (n : Nat) where
  id                 : String
  name               : String
  summary            : String
  labels             : Fin n → String
  slots              : Fin n → String
  form               : Fin n → Bool
  large              : Fin n → Bool
  encodesLarge       : Fin n → Bool
  part               : Fin n → Fin n → Bool
  encodes_form       : ∀ f, encodesLarge f = true → form f = true
  part_to_form       : ∀ x f, part x f = true → form f = true
  part_encodes_large : ∀ x f, encodesLarge f = true → part x f = true → large x = true
  two_large_particulars :
    ∃ x y : Fin n, x ≠ y ∧ form x = false ∧ form y = false ∧ large x = true ∧ large y = true

def FiniteWorld.toPlatoWorld {n : Nat} (fw : FiniteWorld n) : PlatoWorld (Fin n) where
  Form               := fun x => fw.form x = true
  Large              := fun x => fw.large x = true
  EncodesLarge       := fun x => fw.encodesLarge x = true
  Part               := fun x f => fw.part x f = true
  encodes_form       := fw.encodes_form
  part_to_form       := fw.part_to_form
  part_encodes_large := fw.part_encodes_large
  two_large_particulars := by
    rcases fw.two_large_particulars with ⟨x, y, hne, hfx, hfy, hlx, hly⟩
    exact ⟨x, y, hne, by simp [hfx], by simp [hfy], hlx, hly⟩

instance {n : Nat} (fw : FiniteWorld n) (x : Fin n) : Decidable (fw.toPlatoWorld.Form x) :=
  inferInstanceAs (Decidable (fw.form x = true))

instance {n : Nat} (fw : FiniteWorld n) (x : Fin n) : Decidable (fw.toPlatoWorld.Large x) :=
  inferInstanceAs (Decidable (fw.large x = true))

instance {n : Nat} (fw : FiniteWorld n) (x : Fin n) : Decidable (fw.toPlatoWorld.EncodesLarge x) :=
  inferInstanceAs (Decidable (fw.encodesLarge x = true))

instance {n : Nat} (fw : FiniteWorld n) (x f : Fin n) : Decidable (fw.toPlatoWorld.Part x f) :=
  inferInstanceAs (Decidable (fw.part x f = true))

instance {n : Nat} (fw : FiniteWorld n) : Decidable (SP fw.toPlatoWorld) :=
  inferInstanceAs (Decidable (∀ f, fw.toPlatoWorld.EncodesLarge f → fw.toPlatoWorld.Large f))

instance {n : Nat} (fw : FiniteWorld n) : Decidable (NI fw.toPlatoWorld) :=
  inferInstanceAs (Decidable (∀ x, ¬ fw.toPlatoWorld.Part x x))

instance {n : Nat} (fw : FiniteWorld n) : Decidable (Unique fw.toPlatoWorld) :=
  inferInstanceAs (Decidable (∀ f g, fw.toPlatoWorld.EncodesLarge f → fw.toPlatoWorld.EncodesLarge g → f = g))

instance {n : Nat} (fw : FiniteWorld n) : Decidable (AristotleFlat fw.toPlatoWorld) :=
  inferInstanceAs (Decidable (∀ x f, fw.toPlatoWorld.Part x f → ¬ fw.toPlatoWorld.Form x))

instance {n : Nat} (fw : FiniteWorld n) : Decidable (Leibniz fw.toPlatoWorld) :=
  inferInstanceAs (Decidable (∀ x y, ¬ fw.toPlatoWorld.Form x → ¬ fw.toPlatoWorld.Form y →
    (fw.toPlatoWorld.Large x ↔ fw.toPlatoWorld.Large y) →
    (∀ f, fw.toPlatoWorld.Part x f ↔ fw.toPlatoWorld.Part y f) → x = y))

end MetaphysicalCollider
