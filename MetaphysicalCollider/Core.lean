namespace MetaphysicalCollider

-- @snippet:plato_world
/-- Ambient ontology for Plato's *Parmenides* (132a):
    at least two distinct concrete particulars that are `Large`. -/
structure PlatoWorld (U : Type) where
  Form         : U → Prop       -- Concrete x := ¬ Form x
  Large        : U → Prop       -- Exemplary sensible property
  EncodesLarge : U → Prop       -- "f is a Form of Largeness"
  Part         : U → U → Prop   -- Part x f = "x participates in f"
  encodes_form : ∀ f, EncodesLarge f → Form f
  part_to_form : ∀ x f, Part x f → Form f
  two_large_particulars :
    ∃ x y : U, x ≠ y ∧ ¬ Form x ∧ ¬ Form y ∧ Large x ∧ Large y
-- @end:plato_world

-- @snippet:six_axioms
/-- Bit 0: Plato's One-over-Many (*Parmenides* 132a1–b2). -/
def OOM {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ (xs : List U), xs.Nodup → xs.length ≥ 2 → (∀ x ∈ xs, W.Large x) →
    ∃ f, W.EncodesLarge f ∧ ∀ x ∈ xs, W.Part x f

/-- Bit 1: Plato's Self-Predication (*Parmenides* 132a6–b2).
    Turning this OFF permits the Pelletier & Zalta (2000) Encoding ≠ Exemplifying split. -/
def SP {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f, W.EncodesLarge f → W.Large f

/-- Bit 2: Plato's Non-Identity (*Parmenides* 132a6–b2). -/
def NI {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x, ¬ W.Part x x

/-- Bit 3: Plato's Unique Form (*Parmenides* 132a / *Republic* X 597c). -/
def Unique {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f g, W.EncodesLarge f → W.EncodesLarge g → f = g

/-- Bit 4: Aristotle's Flatness (*Metaphysics* Z.13 1038b8–15):
    Forms are not substances that participate in higher Forms. -/
def AristotleFlat {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x f, W.Part x f → ¬ W.Form x

/-- Bit 5: Leibniz's Identity of Indiscernibles (*Monadology* §9 / Clarke IV §4)
    for concrete particulars over `Large` and participation in Forms. -/
def Leibniz {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y, ¬ W.Form x → ¬ W.Form y →
    (W.Large x ↔ W.Large y) →
    (∀ f, W.Part x f ↔ W.Part y f) →
    x = y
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
  id           : String
  name         : String
  summary      : String
  labels       : Fin n → String
  slots        : Fin n → String
  form         : Fin n → Bool
  large        : Fin n → Bool
  encodesLarge : Fin n → Bool
  part         : Fin n → Fin n → Bool
  encodes_form : ∀ f, encodesLarge f = true → form f = true
  part_to_form : ∀ x f, part x f = true → form f = true
  two_large_particulars :
    ∃ x y : Fin n, x ≠ y ∧ form x = false ∧ form y = false ∧ large x = true ∧ large y = true

def FiniteWorld.toPlatoWorld {n : Nat} (fw : FiniteWorld n) : PlatoWorld (Fin n) where
  Form         := fun x => fw.form x = true
  Large        := fun x => fw.large x = true
  EncodesLarge := fun x => fw.encodesLarge x = true
  Part         := fun x f => fw.part x f = true
  encodes_form := fw.encodes_form
  part_to_form := fw.part_to_form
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
