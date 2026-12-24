# Metaphysical Collider

**Arena 1 — Plato's 6-Axiom Collider (`2^6 = 64` Kernel-Verified Universes in Pure Lean 4)**

An open-source Lean 4 library (zero Mathlib, zero `sorry`) and zero-build static web laboratory for colliding formalizations of historical metaphysical principles—starting with Plato's *Parmenides*, Aristotle's *Metaphysics* Z.13, Leibniz's Identity of Indiscernibles, and Edward Zalta's encoding/exemplifying distinction.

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

- `lake build` compiles the entire proof library (`Core`, `Theorems`, `Models`, `Classify`, `Audit`) and prints `#print axioms` for every headline theorem and premise-independence certificate.
- `./.lake/build/bin/export-data` evaluates the `Type`-level classifier `classify : (m : Mask) → MaskResult m` over all 64 masks, extracts verbatim `-- @snippet:` blocks with exact line numbers from the `.lean` sources, and writes `web/universes.json` and `web/universes.js`.

---

## Formal Specification (`PlatoWorld`)

Every universe shares an ambient base ontology (`PlatoWorld U`) assuming at least two distinct concrete `Large` particulars (*Parmenides* 132a):

```lean
structure PlatoWorld (U : Type) where
  Form         : U → Prop       -- Concrete x := ¬ Form x
  Large        : U → Prop       -- Exemplary sensible property
  EncodesLarge : U → Prop       -- "f is a Form of Largeness"
  Part         : U → U → Prop   -- Part x f = "x participates in f"
  encodes_form : ∀ f, EncodesLarge f → Form f
  part_to_form : ∀ x f, Part x f → Form f
  two_large_particulars :
    ∃ x y : U, x ≠ y ∧ ¬ Form x ∧ ¬ Form y ∧ Large x ∧ Large y
```

### The 6 Colliding Axioms

| Bit | Name | Primary Passage / Reference | Formal Statement |
| :-: | :--- | :--- | :--- |
| 0 | **Plato: One-over-Many (`OOM`)** | *Parmenides* 132a1–b2 (*polla atta megala*) | `∀ xs, xs.Nodup → xs.length ≥ 2 → (∀ x ∈ xs, W.Large x) → ∃ f, W.EncodesLarge f ∧ ∀ x ∈ xs, W.Part x f` |
| 1 | **Plato: Self-Predication (`SP`)** | *Parmenides* 132a6–b2 (OFF permits Pelletier & Zalta 2000 Encoding ≠ Exemplifying split) | `∀ f, W.EncodesLarge f → W.Large f` |
| 2 | **Plato: Non-Identity (`NI`)** | *Parmenides* 132a6–b2 (cf. Vlastos 1954) | `∀ x, ¬ W.Part x x` |
| 3 | **Plato: Unique Form (`Unique`)** | *Parmenides* 132a / *Republic* X 597c | `∀ f g, W.EncodesLarge f → W.EncodesLarge g → f = g` |
| 4 | **Aristotle: Flatness (`AristotleFlat`)** | *Metaphysics* Z.13 1038b8–15 | `∀ x f, W.Part x f → ¬ W.Form x` |
| 5 | **Leibniz: Indiscernibles (`Leibniz`)** | *Monadology* §9 / Clarke IV §4 | `∀ x y, ¬ W.Form x → ¬ W.Form y → (W.Large x ↔ W.Large y) → (∀ f, W.Part x f ↔ W.Part y f) → x = y` |

---

## Five Kernel-Verified Multi-Axiom Theorems

Each theorem in [`MetaphysicalCollider/Theorems.lean`](MetaphysicalCollider/Theorems.lean) strictly requires all of its listed premises—verified constructively inside [`MetaphysicalCollider/Audit.lean`](MetaphysicalCollider/Audit.lean) by exhibiting explicit countermodels when any single premise is dropped:

1. **`third_man_infinite_regress`** (`OOM + SP + NI`): Rules out every finite universe `Fin n`.
2. **`parmenides_reductio`** (`OOM + SP + NI + Unique`): Outright contradiction (`False`) across all types `U` (finite or infinite).
3. **`aristotle_kills_self_predication`** (`OOM + SP + AristotleFlat`): Outright contradiction (`False`) without needing `NI` or `Unique` (`aristotle_implies_ni` is also proved as a lemma).
4. **`oom_leibniz_two_forms`** (`OOM + Leibniz`): Forces at least two distinct Forms (shared vs. differentiating) and minimal size `≥ 4`.
5. **`plato_leibniz_pluralism`** (`OOM + Unique + Leibniz`): Forces a Form that does *not* encode Largeness (`∃ g, W.Form g ∧ ¬ W.EncodesLarge g`).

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
│   └── Audit.lean                   # Premise-necessity proofs & #print axioms checks
└── web/
    ├── index.html                   # Single-page static Collider UI
    ├── style.css                    # Responsive editorial layout + fixed-slot SVG styles
    ├── app.js                       # Switchboard, presets, cumulative-arc SVG, proof drawer
    ├── universes.js                 # Generated dataset (works via file:// and HTTP)
    └── universes.json               # Generated raw JSON dataset
```

---

## Axiom Audit Output

`MetaphysicalCollider/Audit.lean` verifies zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms:

- `parmenides_reductio`, `aristotle_kills_self_predication`: `[propext]`
- `third_man_infinite_regress`, all 5 `*_premise_necessity` certificates: `[propext, Quot.sound]`
- `gate1_master_audit`, `oom_leibniz_two_forms`, `plato_leibniz_pluralism`: `[propext, Classical.choice, Quot.sound]`
