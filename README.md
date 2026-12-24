# Metaphysical Collider (`formal-metaphysics`)

**Arena 1 — Plato's 6-Axiom Collider (`2^6 = 64` Kernel-Verified Universes in Pure Lean 4)**

**Live Interactive Collider:** https://lskarada.github.io/formal-metaphysics/

An open-source Lean 4 library (zero Mathlib, zero `sorry`) and zero-build static web laboratory for colliding formalizations of historical metaphysical principles—focused in Arena 1 on the participation and regress arguments in Plato's *Parmenides*, *Republic* X, and *Phaedo*, alongside Aristotle's *Metaphysics* Z.13, Leibniz's Identity of Indiscernibles, and Meinwald/Zalta's encoding vs. exemplifying distinction.

> **Epistemic scope:** Formal verification does not "refute" Plato, Aristotle, or Leibniz, nor settle interpretive debates in philosophy. Every result here is strictly conditional: *under the explicit formalization in [`MetaphysicalCollider/Core.lean`](MetaphysicalCollider/Core.lean), these theorems and minimal universes follow deductively.* Fork the `.lean` files to test an alternative formal reading.

---

## Quick Start

### 1. Open the Collider UI locally (zero build step)

Open `web/index.html` directly in any browser (`file://` works out of the box via `web/universes.js`), or serve `web/` over HTTP:

```bash
python3 -m http.server 8000 --directory web
```

### 2. Build, Audit Axioms & Regenerate the Web Dataset in Lean 4

Requires Lean 4 (`v4.36.0` via `elan`; zero Mathlib dependencies, builds in a few seconds):

```bash
lake build
./.lake/build/bin/export-data
```

- `lake build` compiles the entire proof library (`Core`, `Theorems`, `Models`, `Classify`, `Audit`, `Benchmarks`) and prints `#print axioms` for every headline theorem, premise-independence certificate, and benchmark.
- `./.lake/build/bin/export-data` evaluates the `Type`-level classifier `classify : (m : Mask) → MaskResult m` over all 64 masks, extracts verbatim `-- @snippet:` blocks with exact line numbers from the `.lean` sources, and writes `web/universes.json` and `web/universes.js`.

---

## Formal Specification (`PlatoWorld`)

Every universe shares an ambient base ontology (`PlatoWorld U`) assuming at least two distinct concrete `Large` particulars (*Parmenides* 132a) plus Platonic Eponymy/Transmission (`part_encodes_large`: *Phaedo* 100c / *Parmenides* 130e5–131a2):

```lean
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
```

### The 6 Colliding Axioms

| Bit | Name | Primary Passage / Reference | Formal Statement |
| :-: | :--- | :--- | :--- |
| 0 | **Plato: One-over-Many (`OOM`)** | *Parmenides* 132a1–b2 (*polla atta megala*, finite-list quantifier) | `∀ xs, xs.Nodup → xs.length ≥ 2 → (∀ x ∈ xs, W.Large x) → ∃ f, W.EncodesLarge f ∧ ∀ x ∈ xs, W.Part x f` |
| 1 | **Plato: Self-Predication (`SP`)** | *Parmenides* 132a6–b2 (OFF keeps *pros heauto* encoding while dropping *pros ta alla* exemplifying: Meinwald 1991/1992; Pelletier & Zalta 2000) | `∀ f, W.EncodesLarge f → W.Large f` |
| 2 | **Plato: Non-Self-Explanation (`NI`)** | *Parmenides* 132a6–b2 (repaired Non-Identity: Vlastos 1954/1969; Cohen 1971) | `∀ x, ¬ W.Part x x` |
| 3 | **Plato: Unique Form (`Unique`)** | *Parmenides* 132a / *Republic* X 597c | `∀ f g, W.EncodesLarge f → W.EncodesLarge g → f = g` |
| 4 | **Aristotle: Type Flatness (`AristotleFlat`)** | *Metaphysics* Z.13 1038b34–1039a3 (cf. *SE* 22, 178b36; two-level flatness refusing to treat universals as *tode ti* particulars) | `∀ x f, W.Part x f → ¬ W.Form x` |
| 5 | **Leibniz: Form-Grounded PII (`Leibniz` / `PlatonicPII`)** | *Monadology* §9 / Clarke IV §4 (**note:** bundles PII with Form-grounded property realism—no un-Form-backed nominalist predicates beyond `Large`) | `∀ x y, ¬ W.Form x → ¬ W.Form y → (W.Large x ↔ W.Large y) → (∀ f, W.Part x f ↔ W.Part y f) → x = y` |

### Key Modeling Disclosures

1. **`OOM` quantifier sensitivity (proved in `Benchmarks.lean`):** The infinite-only regime depends directly on quantifying `OOM` over finite lists (`List U`):
   - **Pair-OOM** (`xs.length = 2`) + `SP + NI` has a **finite `Fin 5` model** (2 spheres + 3 Forms; 0 infinite-only masks).
   - **Finite-List OOM** (`Core.OOM`) + `SP + NI` yields the **2 infinite-only (`Nat`) masks**.
   - **Unrestricted Set-OOM** (*epi hapanta*, `∀ S : U → Prop, ...`) + `SP + NI` is **outright `False` without `Unique`** (instantiating `S := W.Large`).
2. **Form-grounded PII vs. Nominalism (`Benchmarks.lean`):** Because `PlatoWorld` has only `{Large}` plus `Part · f`, Bit 5 (`Leibniz` / `PlatonicPII`) bundles Leibniz's PII with Form-grounded property realism. `Benchmarks.lean` proves explicitly that adding a single non-Form predicate (`Location`) restores a `Fin 2` nominalist PII model (`take1_nominalism_consistent_with_nonform_pii`).
3. **Vacuous `¬OOM` minimal models:** On the 16 `¬OOM ∧ ¬Leibniz` masks, the minimal `Fin 2` witness has zero Forms, so `SP`, `NI`, `Unique`, and `Flat` hold vacuously. `Audit.lean` separately verifies non-vacuous `OOM`-drop witnesses (`modelFin3NonVacuousNoOOM`, where `∃ f, EncodesLarge f` and `∃ x f, Part x f` both hold).
4. **Arena 1 scope boundary:** Arena 1 covers the participation, uniqueness, likeness, and safe-cause regress arguments (*Parmenides* 132a & 132d, *Republic* X 597c, *Phaedo* 100c–103c). Other major dialogues/objections—*Parmenides* 131a (Whole-Part/Sail), 132b–c (*Noēmata*), 133b–134e (Greatest Difficulty), *Phaedo* 74a (Equal Sticks), and *Sophist* 254b (*Megista Genē*)—require richer ontologies slated for later arenas.

---

## Five Kernel-Verified Multi-Axiom Theorems

Each theorem in [`MetaphysicalCollider/Theorems.lean`](MetaphysicalCollider/Theorems.lean) strictly requires all of its listed premises—verified non-vacuously inside [`MetaphysicalCollider/Audit.lean`](MetaphysicalCollider/Audit.lean):

1. **`third_man_infinite_regress`** (`OOM + SP + NI`): Rules out every finite universe `Fin n`.
2. **`parmenides_reductio`** (`OOM + SP + NI + Unique`): Outright contradiction (`False`) across all types `U` (finite or infinite).
3. **`aristotle_kills_self_predication`** (`OOM + SP + AristotleFlat`): Outright contradiction (`False`) without needing `NI` or `Unique` (`aristotle_implies_ni` is also proved as a lemma).
4. **`oom_leibniz_two_forms`** (`OOM + Leibniz`): Forces at least two distinct Forms (shared vs. differentiating) and minimal size `≥ 4`.
5. **`plato_leibniz_pluralism`** (`OOM + Unique + Leibniz`): Forces a Form that does *not* encode Largeness (`∃ g, W.Form g ∧ ¬ W.EncodesLarge g`).

---

## Plato & Metaphysical Take Stress-Test Suite (`Benchmarks.lean`)

[`MetaphysicalCollider/Benchmarks.lean`](MetaphysicalCollider/Benchmarks.lean) verifies additional canonical Plato arguments and tests 5 external metaphysical takes using a type-indexed 4-way `HasVerdict (k : VerdictKind)` (`entailed`, `refuted`, `independent`, `profileInconsistent`) so consistency (`∃ W`) is never conflated with entailment (`∀ W`) and the verdict is locked into every theorem's type:

- ***Parmenides* 132a Quantifier Split:** `PairOOM` (`Fin 5`) vs. `ListOOM` (`Nat`-only) vs. `SetOOM` (`∅` without `Unique`).
- ***Republic* X 597c ("Third Bed"):** `OOM + SP + NoDistinctSubordinateForm` validly proves `Unique` (consistent non-vacuously in `modelFin3SelfLoop`), and collides to `False` once `NI` is added—with full premise necessity.
- ***Parmenides* 132d–133a ("Likeness Regress"):** Separates symmetric `Resembles` from asymmetric `CopyOf` (`LikenessWorld`), proving the regress/reductio alongside non-vacuous `Fin 3` rescues when rejecting `CopyImpliesResembles` or `CopyNI`, plus the `Nat` infinite witness.
- ***Phaedo* 100c–103c ("Safe Cause & Simmias"):** Derives Form–particular separation non-trivially from `SafeCause + NoOppositeCause + PhaedoUnique` without pre-stipulating `¬ Form s`, with full premise necessity and `Fin 2` consistency.
- **5 X-Style Takes Across Named Consistent Plato Profiles:** Nominalism (+ non-Form PII countermodel), Type-Token Realism (*entailed* by Zalta-Plato and by `OOM + NI + Unique` alone!), Single-Universal Monism (*independent* of single-property Zalta/Self-Loop Plato), Exemplification-Only PII vs. Zalta Encoding-PII, and Universal Grounding + the **Agrippan Grounding Trilemma** (`Foundationalism` vs. `Self-Grounding` vs. `Coherentist Cycles` vs. `Infinitism`).

---

## Complete 64-Universe Classification

Every mask in `Fin 64` is classified in [`MetaphysicalCollider/Classify.lean`](MetaphysicalCollider/Classify.lean) with both a verified model (or refutation) and a tight lower bound:

| Region | Masks | Regime | Minimal Verified Universe |
| :--- | :-: | :--- | :--- |
| `¬OOM ∧ ¬Leibniz` | 16 | Finite | `Fin 2` — Max Black Twins (two indiscernible concrete spheres) |
| `¬OOM ∧ Leibniz` | 16 | Finite | `Fin 3` — Two spheres + differentiating `Form_Diff` |
| `OOM ∧ ¬SP ∧ ¬Leibniz` | 8 | Finite | `Fin 3` — Zalta's Rescue (`Form_Large` encodes without exemplifying) |
| `OOM ∧ ¬SP ∧ Leibniz` | 8 | Finite | `Fin 4` — Zalta + Leibniz (`Form_Large` + `Form_Diff`) |
| `OOM ∧ SP ∧ ¬Flat ∧ ¬NI ∧ ¬Leibniz` | 2 | Finite | `Fin 3` — Self-participating `Form_Large` (`Part 2 2`) |
| `OOM ∧ SP ∧ ¬Flat ∧ ¬NI ∧ Leibniz` | 2 | Finite | `Fin 4` — Self-participating `Form_Large` + `Form_Diff` |
| `OOM ∧ SP ∧ ¬Flat ∧ NI ∧ ¬Unique` | 2 | Infinite-Only | `Nat` cumulative tower (`x < f`; adds `Form_Diff` at node `2` under `Leibniz`) |
| `OOM ∧ SP ∧ Flat` | 8 | Inconsistent | `∅` — Refuted via `aristotle_kills_self_predication` (2 masks also trigger `parmenides_reductio`) |
| `OOM ∧ SP ∧ ¬Flat ∧ NI ∧ Unique` | 2 | Inconsistent | `∅` — Refuted via `parmenides_reductio` |
| **Total** | **64** | **52 Finite · 2 ∞ · 10 ∅** | **100% exhaustive, zero `sorry`** |

---

## Repository Layout

```text
├── lean-toolchain
├── lakefile.toml
├── Main.lean                        # Exports web/universes.json + web/universes.js
├── MetaphysicalCollider.lean
├── MetaphysicalCollider/
│   ├── Core.lean                    # PlatoWorld, 6 axioms, FiniteWorld, Decidable instances
│   ├── Theorems.lean                # 5 multi-axiom theorems + tight finite lower bounds
│   ├── Models.lean                  # Verified Fin 2..4 witnesses, premise countermodels, Nat towers
│   ├── Classify.lean                # Type-level exhaustive 64-mask classifier
│   ├── Audit.lean                   # Master audit, non-vacuous premise necessity, #print axioms
│   └── Benchmarks.lean              # Plato argument benchmarks + 4-way X-take stress tests
└── web/
    ├── index.html                   # Single-page static Collider UI
    ├── style.css                    # Responsive editorial layout + fixed-slot SVG styles
    ├── app.js                       # Switchboard, presets, cumulative-arc SVG, proof drawer
    ├── universes.js                 # Generated dataset (works via file:// and HTTP)
    └── universes.json               # Generated raw JSON dataset
```
