import MetaphysicalCollider.Core
import MetaphysicalCollider.Theorems
import MetaphysicalCollider.Models

namespace MetaphysicalCollider.Benchmarks

open MetaphysicalCollider

/-!
# Formal Stress-Test Suite — Canonical Plato Arguments & X-Style Metaphysical Takes

Every benchmark separates:
1. **Formalization (interpretive):** explicit predicate or minimal vocabulary extension.
2. **Kernel Verdict (deductive):** machine-checked classification using a type-indexed 4-way
   `HasVerdict (k : VerdictKind)` (`entailed`, `refuted`, `independent`, `profileInconsistent`) with
   mandatory non-vacuity proofs so consistency (`∃ W`) is never conflated with entailment (`∀ W`).
-/

/-! ## Part 1: Canonical Plato Arguments & Quantifier Sensitivity -/

/-! ### 1.1 *Parmenides* 132a — Quantifier Sensitivity (`PairOOM` vs. `ListOOM` vs. `SetOOM`) -/

/-- Pair-OOM: every distinct pair of `Large` entities shares a Form of Largeness. -/
def PairOOM {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y : U, x ≠ y → W.Large x → W.Large y →
    ∃ f, W.EncodesLarge f ∧ W.Part x f ∧ W.Part y f

/-- Unrestricted Set-OOM (*epi hapanta*, *Parmenides* 132a3, a7; cf. Cohen 1971):
    every nonempty multi-element set `S` of `Large` entities shares a single Form of Largeness. -/
def SetOOM {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ S : U → Prop,
    (∃ x y, x ≠ y ∧ S x ∧ S y) →
    (∀ x, S x → W.Large x) →
    ∃ f, W.EncodesLarge f ∧ ∀ x, S x → W.Part x f

/-- Finite `Fin 5` model (2 concrete spheres + 3 self-predicating Forms of Largeness;
    `Part x f ↔ Form f ∧ x ≠ f`) showing `PairOOM + SP + NI` does NOT force infinity:
    every pair `{x, y}` avoids at least one of the 3 Forms! -/
def modelFin5PairOOM : FiniteWorld 5 where
  id                 := "fin5_pair_oom"
  name               := "Pair-OOM Finite Model"
  summary            := "Two concrete spheres and three self-predicating Forms; every distinct pair shares a third Form without self-participation."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "F₁" | 3 => "F₂" | _ => "F₃"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "tower1" | 3 => "tower2" | _ => "tower3"
  form               := fun i => i.val ≥ 2
  large              := fun _ => true
  encodesLarge       := fun i => i.val ≥ 2
  part               := fun x f => f.val ≥ 2 && x.val != f.val
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

/-- **Quantifier Sensitivity Theorem (3-Way Split):**
    - `PairOOM + SP + NI` has a **finite `Fin 5` model** (zero infinite-only masks).
    - `ListOOM` (`Core.OOM`) `+ SP + NI` is **infinite-only** (no `Fin n`, passes in `Nat`).
    - `SetOOM + SP + NI` is **outright `False` WITHOUT `Unique`** (instantiating `S := W.Large`). -/
theorem parmenides_132a_oom_quantifier_sensitivity :
    (PairOOM modelFin5PairOOM.toPlatoWorld ∧
     SP modelFin5PairOOM.toPlatoWorld ∧
     NI modelFin5PairOOM.toPlatoWorld) ∧
    ((∀ n (W : PlatoWorld (Fin n)), ¬ (OOM W ∧ SP W ∧ NI W)) ∧
     (OOM modelNatTower ∧ SP modelNatTower ∧ NI modelNatTower)) ∧
    (∀ (U : Type) (W : PlatoWorld U), SetOOM W → SP W → NI W → False) := by
  refine ⟨⟨?_, by decide, by decide⟩,
          ⟨fun _ W ⟨hO, hS, hN⟩ => third_man_infinite_regress W hO hS hN,
           modelNatTower_oom, modelNatTower_sp, modelNatTower_ni⟩,
          ?_⟩
  · have h : ∀ x y : Fin 5, x ≠ y →
        modelFin5PairOOM.toPlatoWorld.Large x → modelFin5PairOOM.toPlatoWorld.Large y →
        ∃ f : Fin 5, modelFin5PairOOM.toPlatoWorld.EncodesLarge f ∧
          modelFin5PairOOM.toPlatoWorld.Part x f ∧ modelFin5PairOOM.toPlatoWorld.Part y f := by
      decide
    exact h
  · intro U W hSet hSP hNI
    rcases W.two_large_particulars with ⟨a, b, hab, _, _, hLa, hLb⟩
    rcases hSet W.Large ⟨a, b, hab, hLa, hLb⟩ (fun _ hx => hx) with ⟨f, hEnc, hPart⟩
    exact hNI f (hPart f (hSP f hEnc))


/-! ### 1.2 *Republic* X 597c1–d3 — "The Third Bed" Uniqueness Argument -/

/-- *Republic* X 597c7–9 ("that one would be what a bed is, not those two"):
    no genuine Form of F participates in a **distinct** Form of F.
    Crucially, `f ≠ g` avoids silently baking `NI` (`¬ Part f f`) into this premise! -/
def NoDistinctSubordinateForm {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f g, W.EncodesLarge f → W.EncodesLarge g → f ≠ g → ¬ W.Part f g

/-- **Verdict (Non-Vacuously Valid):** Socrates' *Republic* X 597c premises validly deduce
    `Unique W` inside `PlatoWorld`. -/
theorem republic_597c_third_bed_proves_unique {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hSP : SP W) (hNoSub : NoDistinctSubordinateForm W) : Unique W := by
  intro f₁ f₂ hEnc1 hEnc2
  exact Classical.byContradiction fun hne => by
    have hnd : ([f₁, f₂] : List U).Nodup := by simp [List.nodup_cons, hne]
    have hL : ∀ x ∈ ([f₁, f₂] : List U), W.Large x := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hSP _ hEnc1
      · exact hSP _ hEnc2
    rcases hOOM [f₁, f₂] hnd (Nat.le_refl 2) hL with ⟨f₃, hEnc3, hPart3⟩
    by_cases h13 : f₁ = f₃
    · have h23 : f₂ ≠ f₃ := fun h23 => hne (h13.trans h23.symm)
      exact hNoSub f₂ f₃ hEnc2 hEnc3 h23 (hPart3 f₂ (List.Mem.tail _ (List.Mem.head _)))
    · exact hNoSub f₁ f₃ hEnc1 hEnc3 h13 (hPart3 f₁ (List.Mem.head _))

/-- **Non-Vacuous Consistency Witness in `PlatoWorld`:** `modelFin3SelfLoop` satisfies
    `OOM + SP + NoDistinctSubordinateForm + Unique` with two real concrete particulars
    (`OOM` fires non-vacuously on `[0, 1]`, `[0, 2]`, `[1, 2]`). -/
theorem republic_597c_nonvacuous_consistent :
    OOM modelFin3SelfLoop.toPlatoWorld ∧
    SP modelFin3SelfLoop.toPlatoWorld ∧
    NoDistinctSubordinateForm modelFin3SelfLoop.toPlatoWorld ∧
    Unique modelFin3SelfLoop.toPlatoWorld := by
  refine ⟨modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, ?_, modelFin3SelfLoop_unique⟩
  intro f g hf hg hne _
  exact hne (modelFin3SelfLoop_unique f g hf hg)

/-- **Republic X + Parmenides Collision:** Adding Non-Self-Explanation (`NI`) to the
    *Republic* X 597c premises collapses into `False`—pinpointing `NI` as the exact switch
    that separates consistent *Republic* X uniqueness (`modelFin3SelfLoop`) from the
    *Parmenides* 132a reductio. -/
theorem republic_597c_plus_ni_collides {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hSP : SP W) (hNoSub : NoDistinctSubordinateForm W) (hNI : NI W) : False :=
  parmenides_reductio W hOOM hSP hNI (republic_597c_third_bed_proves_unique W hOOM hSP hNoSub)

/-- Auxiliary countermodel for dropping `OOM` in *Republic* X 597c: two self-predicating
    Forms of Largeness with a non-empty participation edge `0 → 2` (`SP + NoDistinctSubordinateForm + ¬Unique`). -/
def modelFin4TwoSpFormsNoOOM : FiniteWorld 4 where
  id                 := "fin4_two_sp_no_oom"
  name               := "Two Non-Subordinate SP Forms"
  summary            := "Two concrete spheres and two self-predicating Forms of Largeness (Sphere₁ participates in Form₁ only)."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form₁" | _ => "Form₂"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | _ => "form_diff"
  form               := fun i => i.val ≥ 2
  large              := fun _ => true
  encodesLarge       := fun i => i.val ≥ 2
  part               := fun x f => x.val == 0 && f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

/-- Strict premise necessity for *Republic* X 597c's derivation of `Unique`:
    dropping `OOM`, `SP`, or `NoDistinctSubordinateForm` each admits a consistent `PlatoWorld`
    where `¬ Unique W` (and all participation/Form relations are non-empty). -/
theorem republic_597c_premise_necessity :
    (∃ W : PlatoWorld (Fin 4), SP W ∧ NoDistinctSubordinateForm W ∧ (∃ x f, W.Part x f) ∧ ¬ Unique W) ∧
    (∃ W : PlatoWorld (Fin 4), OOM W ∧ NoDistinctSubordinateForm W ∧ ¬ Unique W) ∧
    (∃ W : PlatoWorld Nat, OOM W ∧ SP W ∧ ¬ Unique W) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨modelFin4TwoSpFormsNoOOM.toPlatoWorld, by decide, ?_, ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl⟩, ?_⟩
    · have h : ∀ f g : Fin 4, modelFin4TwoSpFormsNoOOM.toPlatoWorld.EncodesLarge f →
        modelFin4TwoSpFormsNoOOM.toPlatoWorld.EncodesLarge g → f ≠ g →
        ¬ modelFin4TwoSpFormsNoOOM.toPlatoWorld.Part f g := by decide
      exact h
    · intro hU
      have heq := hU ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl
      exact (by decide : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩) heq
  · refine ⟨modelFin4TwoLargeForms.toPlatoWorld, modelFin4TwoLargeForms_oom, ?_, ?_⟩
    · intro f g hf _ _ hpart
      have hff : modelFin4TwoLargeForms.toPlatoWorld.Form f :=
        modelFin4TwoLargeForms.toPlatoWorld.encodes_form f hf
      have hflat : AristotleFlat modelFin4TwoLargeForms.toPlatoWorld := by decide
      exact hflat f g hpart hff
    · intro hU
      have heq := hU ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl
      exact (by decide : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩) heq
  · refine ⟨modelNatTower, modelNatTower_oom, modelNatTower_sp, ?_⟩
    intro hU
    have heq : (2 : Nat) = 3 := hU 2 3 (Nat.le_refl 2) (by show (3 : Nat) ≥ 2; omega)
    omega


/-! ### 1.3 *Parmenides* 132d1–133a6 — The Likeness Regress (Separating `Resembles` vs. `CopyOf`) -/

/-- Vocabulary extension faithfully separating horizontal symmetric `Resembles` from vertical
    paradigm-copy participation `CopyOf` (*Parmenides* 132d1–4). -/
structure LikenessWorld (U : Type) where
  Form           : U → Prop
  EncodesF       : U → Prop
  Resembles      : U → U → Prop
  CopyOf         : U → U → Prop
  encodes_form   : ∀ f, EncodesF f → Form f
  copy_to_enc    : ∀ x f, CopyOf x f → EncodesF f
  resembles_symm : ∀ x y, Resembles x y → Resembles y x
  two_resembling_particulars :
    ∃ a b : U, a ≠ b ∧ ¬ Form a ∧ ¬ Form b ∧ Resembles a b

/-- One-over-Many for Resemblance: any finite clique of ≥ 2 mutually resembling entities
    are all copies of some paradigm Form `g` (`EncodesF g`). -/
def ResemblanceOOM {U : Type} (W : LikenessWorld U) : Prop :=
  ∀ (xs : List U), xs.Nodup → xs.length ≥ 2 →
    (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → W.Resembles x y) →
    ∃ g, W.EncodesF g ∧ ∀ x ∈ xs, W.CopyOf x g

/-- *Parmenides* 132d5–7 bridge premise: being a copy of paradigm `f` entails resembling `f`
    (which by symmetry entails `f` resembles the copy!). -/
def CopyImpliesResembles {U : Type} (W : LikenessWorld U) : Prop :=
  ∀ x f, W.CopyOf x f → W.Resembles x f

/-- Non-Self-Explanation for copies (NOT irreflexivity of resemblance!):
    nothing is a copy of itself. -/
def CopyNI {U : Type} (W : LikenessWorld U) : Prop :=
  ∀ x, ¬ W.CopyOf x x

/-- Uniqueness of the paradigm Form of F (NOT global Form monism). -/
def ParadigmUnique {U : Type} (W : LikenessWorld U) : Prop :=
  ∀ f g, W.EncodesF f → W.EncodesF g → f = g

/-- Inductive clique generator for the *Parmenides* 132d Likeness Regress. -/
theorem likeness_clique_chain {U : Type} (W : LikenessWorld U)
    (hOOM : ResemblanceOOM W) (hBridge : CopyImpliesResembles W) (hNI : CopyNI W) :
    ∀ k : Nat, ∃ xs : List U, xs.Nodup ∧ xs.length = k + 2 ∧
      ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → W.Resembles x y
  | 0 => by
    rcases W.two_resembling_particulars with ⟨a, b, hab, _, _, hRab⟩
    refine ⟨[a, b], by simp [List.nodup_cons, hab], rfl, ?_⟩
    intro x hx y hy hxy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hRab
    · exact W.resembles_symm _ _ hRab
    · exact absurd rfl hxy
  | k + 1 => by
    rcases likeness_clique_chain W hOOM hBridge hNI k with ⟨xs, hnd, hlen, hcl⟩
    rcases hOOM xs hnd (by omega) hcl with ⟨g, _, hCopy⟩
    have hgnot : g ∉ xs := fun hmem => hNI g (hCopy g hmem)
    refine ⟨g :: xs, List.nodup_cons.mpr ⟨hgnot, hnd⟩, by simp [hlen], ?_⟩
    intro x hx y hy hxy
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hyt => exact W.resembles_symm _ _ (hBridge y g (hCopy y hyt))
    | tail _ hxt =>
      cases hy with
      | head => exact hBridge x g (hCopy x hxt)
      | tail _ hyt => exact hcl x hxt y hyt hxy

/-- **Verdict (Likeness Regress):** `ResemblanceOOM + CopyImpliesResembles + CopyNI`
    forbids every finite universe `Fin n`. -/
theorem parmenides_132d_likeness_regress {n : Nat} (W : LikenessWorld (Fin n))
    (hOOM : ResemblanceOOM W) (hBridge : CopyImpliesResembles W) (hNI : CopyNI W) : False := by
  rcases likeness_clique_chain W hOOM hBridge hNI n with ⟨xs, hnd, hlen, _⟩
  exact no_nodup_fin_gt hnd (by omega)

/-- **Verdict (Likeness Reductio):** Adding `ParadigmUnique` collapses even infinite worlds. -/
theorem parmenides_132d_likeness_reductio {U : Type} (W : LikenessWorld U)
    (hOOM : ResemblanceOOM W) (hBridge : CopyImpliesResembles W)
    (hNI : CopyNI W) (hUniq : ParadigmUnique W) : False := by
  rcases W.two_resembling_particulars with ⟨a, b, hab, hFa, _, hRab⟩
  have hnd1 : ([a, b] : List U).Nodup := by simp [List.nodup_cons, hab]
  have hcl1 : ∀ x ∈ ([a, b] : List U), ∀ y ∈ ([a, b] : List U), x ≠ y → W.Resembles x y := by
    intro x hx y hy hxy; simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hRab
    · exact W.resembles_symm _ _ hRab
    · exact absurd rfl hxy
  rcases hOOM [a, b] hnd1 (Nat.le_refl 2) hcl1 with ⟨f₁, hEnc1, hCopy1⟩
  have haf1 : a ≠ f₁ := fun h => hFa (h ▸ W.encodes_form f₁ hEnc1)
  have hRaf1 : W.Resembles a f₁ := hBridge a f₁ (hCopy1 a (List.Mem.head _))
  have hnd2 : ([a, f₁] : List U).Nodup := by simp [List.nodup_cons, haf1]
  have hcl2 : ∀ x ∈ ([a, f₁] : List U), ∀ y ∈ ([a, f₁] : List U), x ≠ y → W.Resembles x y := by
    intro x hx y hy hxy; simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hRaf1
    · exact W.resembles_symm _ _ hRaf1
    · exact absurd rfl hxy
  rcases hOOM [a, f₁] hnd2 (Nat.le_refl 2) hcl2 with ⟨f₂, hEnc2, hCopy2⟩
  have heq : f₁ = f₂ := hUniq f₁ f₂ hEnc1 hEnc2
  exact hNI f₁ (heq ▸ hCopy2 f₁ (List.Mem.tail _ (List.Mem.head _)))

/-- Countably infinite `Nat` witness for the Likeness Regress (`¬ParadigmUnique`). -/
def likenessNatTower : LikenessWorld Nat where
  Form           := fun n => n ≥ 2
  EncodesF       := fun n => n ≥ 2
  Resembles      := fun _ _ => True
  CopyOf         := fun x f => f ≥ 2 ∧ x < f
  encodes_form   := fun _ h => h
  copy_to_enc    := fun _ _ h => h.1
  resembles_symm := fun _ _ _ => trivial
  two_resembling_particulars := ⟨0, 1, by decide, by decide, by decide, trivial⟩

theorem parmenides_132d_infinite_witness :
    ResemblanceOOM likenessNatTower ∧
    CopyImpliesResembles likenessNatTower ∧
    CopyNI likenessNatTower := by
  refine ⟨?_, fun _ _ _ => trivial, fun x h => Nat.lt_irrefl x h.2⟩
  intro xs _ _ _
  refine ⟨max 2 (listMax xs + 1), Nat.le_max_left _ _, fun x hx => ⟨Nat.le_max_left _ _, ?_⟩⟩
  have hle : x ≤ listMax xs := le_listMax xs x hx
  have hmax : listMax xs + 1 ≤ max 2 (listMax xs + 1) := Nat.le_max_right _ _
  omega

/-- **Non-Vacuous Rescue 1 (Reject `CopyImpliesResembles`, Allen/Meinwald asymmetry):**
    `0, 1` are concrete resembling particulars (`Resembles 0 1`), `2` is the unique paradigm Form,
    `CopyOf 0 2` and `CopyOf 1 2` hold, but being a copy of `2` does NOT make `0` and `2`
    symmetrically resemble each other! `ResemblanceOOM` fires NON-VACUOUSLY on `[0, 1]`. -/
def likenessAsymmetricBridgeFin3 : LikenessWorld (Fin 3) where
  Form           := fun i => i.val = 2
  EncodesF       := fun i => i.val = 2
  Resembles      := fun x y => x.val < 2 ∧ y.val < 2
  CopyOf         := fun x f => x.val < 2 ∧ f.val = 2
  encodes_form   := fun _ h => h
  copy_to_enc    := fun _ _ h => h.2
  resembles_symm := fun _ _ ⟨hx, hy⟩ => ⟨hy, hx⟩
  two_resembling_particulars := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide, ⟨by decide, by decide⟩⟩

/-- **Non-Vacuous Rescue 2 (Drop `CopyNI`, Reflexive Paradigm):** `2` is a copy of itself. -/
def likenessReflexiveFin3 : LikenessWorld (Fin 3) where
  Form           := fun i => i.val = 2
  EncodesF       := fun i => i.val = 2
  Resembles      := fun _ _ => True
  CopyOf         := fun _ f => f.val = 2
  encodes_form   := fun _ h => h
  copy_to_enc    := fun _ _ h => h
  resembles_symm := fun _ _ _ => trivial
  two_resembling_particulars := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide, trivial⟩

/-- **Non-Vacuous Rescue 3 (Drop `ResemblanceOOM`):** `CopyOf 0 2` holds without covering `[0, 1]`. -/
def likenessNoOomFin3 : LikenessWorld (Fin 3) where
  Form           := fun i => i.val = 2
  EncodesF       := fun i => i.val = 2
  Resembles      := fun _ _ => True
  CopyOf         := fun x f => x.val = 0 ∧ f.val = 2
  encodes_form   := fun _ h => h
  copy_to_enc    := fun _ _ h => h.2
  resembles_symm := fun _ _ _ => trivial
  two_resembling_particulars := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide, trivial⟩

/-- Complete non-vacuous premise-necessity certificate for `parmenides_132d_likeness_reductio`:
    dropping ANY ONE of `{ResemblanceOOM, CopyImpliesResembles, CopyNI, ParadigmUnique}`
    admits a verified witness (and all 3 finite rescues fire non-vacuously on `Fin 3`). -/
theorem parmenides_132d_premise_necessity :
    (CopyImpliesResembles likenessNoOomFin3 ∧ CopyNI likenessNoOomFin3 ∧
     ParadigmUnique likenessNoOomFin3 ∧ ∃ x f, likenessNoOomFin3.CopyOf x f) ∧
    (ResemblanceOOM likenessAsymmetricBridgeFin3 ∧ CopyNI likenessAsymmetricBridgeFin3 ∧
     ParadigmUnique likenessAsymmetricBridgeFin3) ∧
    (ResemblanceOOM likenessReflexiveFin3 ∧ CopyImpliesResembles likenessReflexiveFin3 ∧
     ParadigmUnique likenessReflexiveFin3) ∧
    (ResemblanceOOM likenessNatTower ∧ CopyImpliesResembles likenessNatTower ∧
     CopyNI likenessNatTower) := by
  refine ⟨⟨fun _ _ _ => trivial, fun _ ⟨h0, h2⟩ => by omega,
           fun _ _ hf hg => Fin.ext (hf.trans hg.symm), ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl⟩⟩,
          ⟨?_, fun _ ⟨h0, h2⟩ => by omega, fun _ _ hf hg => Fin.ext (hf.trans hg.symm)⟩,
          ⟨fun _ _ _ _ => ⟨⟨2, by decide⟩, rfl, fun _ _ => rfl⟩,
           fun _ _ _ => trivial, fun _ _ hf hg => Fin.ext (hf.trans hg.symm)⟩,
          parmenides_132d_infinite_witness⟩
  -- Prove ResemblanceOOM on likenessAsymmetricBridgeFin3 (fires non-vacuously on [0, 1] and [1, 0])
  intro xs hnd hlen hcl
  refine ⟨⟨2, by decide⟩, rfl, fun x hx => ⟨?_, rfl⟩⟩
  -- Since xs has length ≥ 2 and is Nodup, there is some y ∈ xs with y ≠ x, so Resembles x y gives x.val < 2
  have hex : ∃ y ∈ xs, x ≠ y := by
    match xs with
    | [] => simp at hlen
    | [_] => simp at hlen
    | a :: b :: rest =>
      rw [List.nodup_cons] at hnd
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.Mem.head _)
      by_cases hxa : x = a
      · exact ⟨b, List.Mem.tail _ (List.Mem.head _), hxa ▸ hab⟩
      · exact ⟨a, List.Mem.head _, hxa⟩
  rcases hex with ⟨y, hy, hxy⟩
  exact (hcl x hx y hy hxy).1


/-! ### 1.4 *Phaedo* 100c–103c — Safe Cause, No-Opposite-Cause & Compresent Simmias -/

/-- Minimal causal ontology for *Phaedo* 100c4–6 (Beauty), 100e5–102d (Largeness & Simmias),
    and 101a–b (No-Opposite-Cause). Crucially does NOT pre-stipulate `¬ Form s` or
    `¬ EncodesLarge s`, so separating the Form of Largeness from compresent Simmias is
    genuinely derived from the 3 *Phaedo* principles rather than baked into the structure. -/
structure PhaedoCausalWorld (U : Type) where
  Large        : U → Prop
  Small        : U → Prop
  EncodesLarge : U → Prop
  Causes       : U → U → Prop   -- Causes c x = "c is the safe cause of x being Large"
  simmias      : ∃ s : U, Large s ∧ Small s

/-- *Phaedo* 100c–e: whatever is `Large` is `Large` in virtue of a Form of Largeness causing it. -/
def SafeCause {U : Type} (W : PhaedoCausalWorld U) : Prop :=
  ∀ x, W.Large x → ∃ f, W.EncodesLarge f ∧ W.Causes f x

/-- *Phaedo* 101a–b: nothing that possesses the opposite (`Small`) can be the safe cause of `Large`. -/
def NoOppositeCause {U : Type} (W : PhaedoCausalWorld U) : Prop :=
  ∀ c x, W.Causes c x → W.Large x → ¬ W.Small c

/-- *Phaedo* 100e5–102d6: Largeness itself is `Large`. -/
def PhaedoSP {U : Type} (W : PhaedoCausalWorld U) : Prop :=
  ∀ f, W.EncodesLarge f → W.Large f

/-- Uniqueness of the Form of Largeness. -/
def PhaedoUnique {U : Type} (W : PhaedoCausalWorld U) : Prop :=
  ∀ f g, W.EncodesLarge f → W.EncodesLarge g → f = g

/-- **Verdict (Non-Trivial Separation):** From `SafeCause + NoOppositeCause + PhaedoUnique`,
    NO Form of Largeness can be identical to any compresent sensible particular `s` (`Large s ∧ Small s`). -/
theorem phaedo_safe_cause_separates_form_from_simmias {U : Type} (W : PhaedoCausalWorld U)
    (hSafe : SafeCause W) (hNoOpp : NoOppositeCause W) (hUniq : PhaedoUnique W) :
    ∀ s, W.Large s → W.Small s → ∀ f, W.EncodesLarge f → f ≠ s := by
  intro s hLs hSs f hEncf heq
  rcases hSafe s hLs with ⟨f₀, hEnc0, hCause⟩
  have hnSmall0 : ¬ W.Small f₀ := hNoOpp f₀ s hCause hLs
  have hff0 : f = f₀ := hUniq f f₀ hEncf hEnc0
  exact hnSmall0 (hff0 ▸ heq ▸ hSs)

/-- **Consistency in `Fin 2`:** `0 = Simmias (Large ∧ Small)`, `1 = Form_Large (Large ∧ ¬Small)`. -/
def phaedoFin2 : PhaedoCausalWorld (Fin 2) where
  Large        := fun _ => True
  Small        := fun i => i.val = 0
  EncodesLarge := fun i => i.val = 1
  Causes       := fun c _ => c.val = 1
  simmias      := ⟨⟨0, by decide⟩, trivial, rfl⟩

theorem phaedo_core_consistent_fin2 :
    SafeCause phaedoFin2 ∧ NoOppositeCause phaedoFin2 ∧
    PhaedoUnique phaedoFin2 ∧ PhaedoSP phaedoFin2 :=
  ⟨fun _ _ => ⟨⟨1, by decide⟩, rfl, rfl⟩,
   fun _ _ hc _ hs => by change _ = 1 at hc; change _ = 0 at hs; omega,
   fun _ _ hf hg => Fin.ext (hf.trans hg.symm),
   fun _ _ => trivial⟩

/-- Non-vacuous strict premise necessity for `phaedo_safe_cause_separates_form_from_simmias`:
    dropping `SafeCause`, `NoOppositeCause`, OR `PhaedoUnique` each admits a `Fin 2` model
    with non-empty `Causes` where Simmias itself encodes Largeness
    (`∃ s, Large s ∧ Small s ∧ EncodesLarge s`). -/
theorem phaedo_premise_necessity :
    (∃ W : PhaedoCausalWorld (Fin 2), NoOppositeCause W ∧ PhaedoUnique W ∧
      (∃ c x, W.Causes c x ∧ W.Large x) ∧
      ∃ s, W.Large s ∧ W.Small s ∧ W.EncodesLarge s) ∧
    (∃ W : PhaedoCausalWorld (Fin 2), SafeCause W ∧ PhaedoUnique W ∧
      ∃ s, W.Large s ∧ W.Small s ∧ W.EncodesLarge s) ∧
    (∃ W : PhaedoCausalWorld (Fin 2), SafeCause W ∧ NoOppositeCause W ∧
      ∃ s, W.Large s ∧ W.Small s ∧ W.EncodesLarge s) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Drop SafeCause (1 is a pure non-Small cause of 0, so NoOppositeCause fires non-vacuously on (1, 0),
    -- while 0 = Simmias is the unique EncodesLarge entity without being a safe cause of itself)
    let W : PhaedoCausalWorld (Fin 2) := {
      Large := fun _ => True, Small := fun i => i.val = 0,
      EncodesLarge := fun i => i.val = 0,
      Causes := fun c x => c.val = 1 ∧ x.val = 0,
      simmias := ⟨⟨0, by decide⟩, trivial, rfl⟩
    }
    exact ⟨W,
           fun _ _ ⟨hc, _⟩ _ hs => by change _ = 1 at hc; change _ = 0 at hs; omega,
           fun _ _ hf hg => Fin.ext (hf.trans hg.symm),
           ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨rfl, rfl⟩, trivial⟩,
           ⟨⟨0, by decide⟩, trivial, rfl, rfl⟩⟩
  · -- Drop NoOppositeCause (0 = Simmias is the unique Form & causes everything on Fin 2)
    let W : PhaedoCausalWorld (Fin 2) := {
      Large := fun _ => True, Small := fun i => i.val = 0,
      EncodesLarge := fun i => i.val = 0,
      Causes := fun c _ => c.val = 0,
      simmias := ⟨⟨0, by decide⟩, trivial, rfl⟩
    }
    exact ⟨W,
           fun _ _ => ⟨⟨0, by decide⟩, rfl, rfl⟩,
           fun _ _ hf hg => Fin.ext (hf.trans hg.symm),
           ⟨⟨0, by decide⟩, trivial, rfl, rfl⟩⟩
  · -- Drop PhaedoUnique (0 = compresent Simmias encoding Large; 1 = pure non-Small safe cause)
    let W : PhaedoCausalWorld (Fin 2) := {
      Large := fun _ => True, Small := fun i => i.val = 0, EncodesLarge := fun _ => True,
      Causes := fun c _ => c.val = 1, simmias := ⟨⟨0, by decide⟩, trivial, rfl⟩
    }
    exact ⟨W, fun _ _ => ⟨⟨1, by decide⟩, trivial, rfl⟩,
           fun _ _ hc _ hs => by change _ = 1 at hc; change _ = 0 at hs; omega,
           ⟨⟨0, by decide⟩, trivial, rfl, trivial⟩⟩


/-! ## Part 2: Strict 4-Way Indexed Verdict Framework for Testing X-Style Takes Against Plato -/

/-- Explicit verdict tag locked directly into every theorem's type (no `Prop` erasure). -/
inductive VerdictKind where
  | entailed
  | refuted
  | independent
  | profileInconsistent
  deriving DecidableEq, Repr

/-- Indexed 4-way verdict predicate preventing both (1) conflation of consistency (`∃ W`)
    with entailment (`∀ W`) and (2) proof-irrelevance erasure of which verdict was proved. -/
def HasVerdict (k : VerdictKind) (Profile Take : ∀ {U : Type}, PlatoWorld U → Prop) : Prop :=
  match k with
  | .entailed =>
      (∃ (U : Type) (W : PlatoWorld U), Profile W) ∧
      (∀ (U : Type) (W : PlatoWorld U), Profile W → Take W)
  | .refuted =>
      (∃ (U : Type) (W : PlatoWorld U), Profile W) ∧
      (∀ (U : Type) (W : PlatoWorld U), Profile W → ¬ Take W)
  | .independent =>
      (∃ (U : Type) (W : PlatoWorld U), Profile W ∧ Take W) ∧
      (∃ (U : Type) (W : PlatoWorld U), Profile W ∧ ¬ Take W)
  | .profileInconsistent =>
      ∀ (U : Type) (W : PlatoWorld U), ¬ Profile W

/-! ### Named Platonic Profiles -/

def ProfileNaivePlato {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ SP W ∧ NI W ∧ Unique W

def ProfileZaltaPlato {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ NI W ∧ Unique W ∧ AristotleFlat W

def ProfileZaltaLeibnizPlato {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ NI W ∧ Unique W ∧ AristotleFlat W ∧ Leibniz W

def ProfileSelfLoopPlato {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ SP W ∧ Unique W

def ProfileThirdManPlato {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ SP W ∧ NI W

def ProfileOomNi {U : Type} (W : PlatoWorld U) : Prop :=
  OOM W ∧ NI W

theorem profile_naive_plato_inconsistent :
    ∀ (Take : ∀ {U : Type}, PlatoWorld U → Prop),
      HasVerdict .profileInconsistent ProfileNaivePlato Take :=
  fun _ _ W ⟨hO, hS, hN, hU⟩ => parmenides_reductio W hO hS hN hU

private theorem zalta_consistent : ∃ (U : Type) (W : PlatoWorld U), ProfileZaltaPlato W :=
  ⟨Fin 3, modelFin3Zalta.toPlatoWorld,
   modelFin3Zalta_oom, modelFin3Zalta_ni, modelFin3Zalta_unique, modelFin3Zalta_flat⟩

private theorem zalta_leibniz_consistent : ∃ (U : Type) (W : PlatoWorld U), ProfileZaltaLeibnizPlato W :=
  ⟨Fin 4, modelFin4ZaltaLeibniz.toPlatoWorld,
   modelFin4ZaltaLeibniz_oom, modelFin4ZaltaLeibniz_ni,
   modelFin4ZaltaLeibniz_unique, modelFin4ZaltaLeibniz_flat, modelFin4ZaltaLeibniz_leibniz⟩

private theorem self_loop_consistent : ∃ (U : Type) (W : PlatoWorld U), ProfileSelfLoopPlato W :=
  ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld,
   modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, modelFin3SelfLoop_unique⟩

private theorem third_man_consistent : ∃ (U : Type) (W : PlatoWorld U), ProfileThirdManPlato W :=
  ⟨Nat, modelNatTower, modelNatTower_oom, modelNatTower_sp, modelNatTower_ni⟩


/-! ### Take 1: Strict Nominalism — "Abstract universals don't exist; only concrete particulars do." -/

def TakeNominalism {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x, ¬ W.Form x

/-- **Verdict:** Strictly **refuted** by every consistent Plato profile (`OOM` forces ≥ 1 Form). -/
theorem take1_nominalism_verdicts :
    HasVerdict .refuted ProfileZaltaPlato TakeNominalism ∧
    HasVerdict .refuted ProfileSelfLoopPlato TakeNominalism ∧
    HasVerdict .refuted ProfileThirdManPlato TakeNominalism := by
  refine ⟨⟨zalta_consistent, ?_⟩,
          ⟨self_loop_consistent, ?_⟩,
          ⟨third_man_consistent, ?_⟩⟩
  · intro _ W ⟨hO, _, _, _⟩ hNom; rcases oom_forces_form W hO with ⟨f, _, hFf⟩; exact hNom f hFf
  · intro _ W ⟨hO, _, _⟩ hNom; rcases oom_forces_form W hO with ⟨f, _, hFf⟩; exact hNom f hFf
  · intro _ W ⟨hO, _, _⟩ hNom; rcases oom_forces_form W hO with ⟨f, _, hFf⟩; exact hNom f hFf

/-- **Sensitivity Countermodel (Fixing F4):** Adding a single non-Form monadic property
    (`Location : U → Prop`) makes Nominalism (`∀ x, ¬ Form x`) **completely consistent**
    with Leibniz's PII in `Fin 2`. Thus it is *Platonic Form-grounded property realism*
    (`PlatonicPII` in `Core.lean`), NOT Leibniz's PII alone, that refutes Nominalism. -/
structure NominalistPIIWorld (U : Type) where
  Form     : U → Prop
  Large    : U → Prop
  Location : U → Prop
  two_large_particulars : ∃ x y : U, x ≠ y ∧ ¬ Form x ∧ ¬ Form y ∧ Large x ∧ Large y

def NonFormPII {U : Type} (W : NominalistPIIWorld U) : Prop :=
  ∀ x y, ¬ W.Form x → ¬ W.Form y →
    (W.Large x ↔ W.Large y) → (W.Location x ↔ W.Location y) → x = y

def nominalistFin2 : NominalistPIIWorld (Fin 2) where
  Form     := fun _ => False
  Large    := fun _ => True
  Location := fun i => i.val = 0
  two_large_particulars := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, id, id, trivial, trivial⟩

theorem take1_nominalism_consistent_with_nonform_pii :
    (∀ x, ¬ nominalistFin2.Form x) ∧ NonFormPII nominalistFin2 := by
  refine ⟨fun _ h => h, ?_⟩
  intro x y _ _ _ hLoc
  apply Fin.ext
  have hx : x.val < 2 := x.isLt
  have hy : y.val < 2 := y.isLt
  by_cases hx0 : x.val = 0
  · have hy0 : y.val = 0 := hLoc.mp hx0
    omega
  · have hy0 : y.val ≠ 0 := fun hy0 => hx0 (hLoc.mpr hy0)
    omega


/-! ### Take 2: Type-Token Realism — "A Form of Largeness is never itself a Large thing." -/

def TakeCategoryNotInstance {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f, W.EncodesLarge f → ¬ W.Large f

/-- Non-obvious lemma: even WITHOUT `AristotleFlat`, `OOM + NI + Unique` strictly entails
    `∀ f, EncodesLarge f → ¬ Large f`! -/
theorem oom_ni_unique_entails_not_sp {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hNI : NI W) (hUniq : Unique W) : TakeCategoryNotInstance W := by
  intro f hEnc hLf
  rcases W.two_large_particulars with ⟨a, _, _, hFa, _, hLa, _⟩
  have haf : a ≠ f := fun h => hFa (h ▸ W.encodes_form f hEnc)
  have hnd : ([a, f] : List U).Nodup := by simp [List.nodup_cons, haf]
  have hL : ∀ x ∈ ([a, f] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, f] hnd (Nat.le_refl 2) hL with ⟨g, hEncg, hPart⟩
  have heq : f = g := hUniq f g hEnc hEncg
  exact hNI f (heq ▸ hPart f (List.Mem.tail _ (List.Mem.head _)))

/-- **Verdict:**
    - **Entailed** by `ProfileZaltaPlato` (`101110`, and even by `OOM + NI + Unique` alone!)
    - **Refuted** by `ProfileSelfLoopPlato` (`110100`) and `ProfileThirdManPlato` (`111000`)
    - **Independent** of `ProfileOomNi` (`101000`: holds in `modelFin3Zalta`, fails in `modelNatTower`). -/
theorem take2_category_not_instance_verdicts :
    HasVerdict .entailed    ProfileZaltaPlato    TakeCategoryNotInstance ∧
    HasVerdict .refuted     ProfileSelfLoopPlato TakeCategoryNotInstance ∧
    HasVerdict .refuted     ProfileThirdManPlato TakeCategoryNotInstance ∧
    HasVerdict .independent ProfileOomNi         TakeCategoryNotInstance := by
  refine ⟨⟨zalta_consistent, fun _ W ⟨hO, hN, hU, _⟩ => oom_ni_unique_entails_not_sp W hO hN hU⟩,
          ⟨self_loop_consistent, ?_⟩,
          ⟨third_man_consistent, ?_⟩,
          ⟨?_, ?_⟩⟩
  · intro _ W ⟨hO, hS, _⟩ hTake; rcases oom_forces_form W hO with ⟨f, hEnc, _⟩; exact hTake f hEnc (hS f hEnc)
  · intro _ W ⟨hO, hS, _⟩ hTake; rcases oom_forces_form W hO with ⟨f, hEnc, _⟩; exact hTake f hEnc (hS f hEnc)
  · refine ⟨Fin 3, modelFin3Zalta.toPlatoWorld, ⟨modelFin3Zalta_oom, modelFin3Zalta_ni⟩, ?_⟩
    exact oom_ni_unique_entails_not_sp _ modelFin3Zalta_oom modelFin3Zalta_ni modelFin3Zalta_unique
  · refine ⟨Nat, modelNatTower, ⟨modelNatTower_oom, modelNatTower_ni⟩, ?_⟩
    intro hTake
    exact hTake 2 (Nat.le_refl 2) trivial


/-! ### Take 3: Single-Universal Monism — "At most one abstract Form exists in all reality." -/

def TakeMonisticForms {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ f g, W.Form f → W.Form g → f = g

/-- **Verdict (Exposing why consistency ≠ agreement):**
    - **Independent** of `ProfileZaltaPlato` (`101110`) and `ProfileSelfLoopPlato` (`110100`):
      Plato's single-property formalization is *silent* on Form Monism (both 1-Form and 2-Form models exist!).
    - **Refuted** by `ProfileZaltaLeibnizPlato` (`101111`, via `oom_leibniz_two_forms`)
      and by `ProfileThirdManPlato` (`111000`, since Monism entails `Unique`). -/
theorem take3_monism_verdicts :
    HasVerdict .independent ProfileZaltaPlato        TakeMonisticForms ∧
    HasVerdict .independent ProfileSelfLoopPlato     TakeMonisticForms ∧
    HasVerdict .refuted     ProfileZaltaLeibnizPlato TakeMonisticForms ∧
    HasVerdict .refuted     ProfileThirdManPlato     TakeMonisticForms := by
  refine ⟨⟨?_, ?_⟩,
          ⟨?_, ?_⟩,
          ⟨zalta_leibniz_consistent, ?_⟩,
          ⟨third_man_consistent, ?_⟩⟩
  · refine ⟨Fin 3, modelFin3Zalta.toPlatoWorld,
            ⟨modelFin3Zalta_oom, modelFin3Zalta_ni, modelFin3Zalta_unique, modelFin3Zalta_flat⟩, ?_⟩
    have h : ∀ f g : Fin 3, modelFin3Zalta.toPlatoWorld.Form f →
        modelFin3Zalta.toPlatoWorld.Form g → f = g := by decide
    exact h
  · refine ⟨Fin 4, modelFin4ZaltaLeibniz.toPlatoWorld,
            ⟨modelFin4ZaltaLeibniz_oom, modelFin4ZaltaLeibniz_ni,
             modelFin4ZaltaLeibniz_unique, modelFin4ZaltaLeibniz_flat⟩, ?_⟩
    intro hMon
    have heq := hMon ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl
    exact (by decide : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩) heq
  · refine ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld,
            ⟨modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, modelFin3SelfLoop_unique⟩, ?_⟩
    have h : ∀ f g : Fin 3, modelFin3SelfLoop.toPlatoWorld.Form f →
        modelFin3SelfLoop.toPlatoWorld.Form g → f = g := by decide
    exact h
  · refine ⟨Fin 4, modelFin4SelfLoopLeibniz.toPlatoWorld,
            ⟨modelFin4SelfLoopLeibniz_oom, modelFin4SelfLoopLeibniz_sp, modelFin4SelfLoopLeibniz_unique⟩, ?_⟩
    intro hMon
    have heq := hMon ⟨2, by decide⟩ ⟨3, by decide⟩ rfl rfl
    exact (by decide : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩) heq
  · intro _ W ⟨hO, _, _, _, hL⟩ hMon
    rcases oom_leibniz_two_forms W hO hL with ⟨f, g, _, hFf, hFg, hfg⟩
    exact hfg (hMon f g hFf hFg)
  · intro _ W ⟨hO, hS, hN⟩ hMon
    exact parmenides_reductio W hO hS hN
      (fun f g hf hg => hMon f g (W.encodes_form f hf) (W.encodes_form g hg))


/-! ### Take 4: Exemplification-Only PII vs. Zalta Encoding-PII (Fixing F3) -/

/-- Exemplification-Only PII: compares ONLY *exemplified* monadic/outgoing properties
    `{Form, Large, Part x ·}`, **explicitly excluding** Zalta's encoding copula `EncodesLarge`. -/
def TakeExemplificationOnlyPII {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y, (W.Form x ↔ W.Form y) → (W.Large x ↔ W.Large y) →
    (∀ f, W.Part x f ↔ W.Part y f) → x = y

/-- Zalta Monadic PII: restores Zalta's intrinsic encoding property `EncodesLarge` alongside
    exemplified properties (still purely monadic/outgoing, without needing relational incoming `Part`). -/
def TakeZaltaMonadicPII {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y, (W.Form x ↔ W.Form y) → (W.Large x ↔ W.Large y) →
    (W.EncodesLarge x ↔ W.EncodesLarge y) →
    (∀ f, W.Part x f ↔ W.Part y f) → x = y

/-- Lemma: `OOM + AristotleFlat` forces EVERY Form (not just Forms of Largeness) to be `¬ Large`. -/
theorem oom_flat_forbids_large_forms {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hFlat : AristotleFlat W) : ∀ g, W.Form g → ¬ W.Large g := by
  intro g hFg hLg
  rcases W.two_large_particulars with ⟨a, _, _, hFa, _, hLa, _⟩
  have hag : a ≠ g := fun h => hFa (h ▸ hFg)
  have hnd : ([a, g] : List U).Nodup := by simp [List.nodup_cons, hag]
  have hL : ∀ x ∈ ([a, g] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, g] hnd (Nat.le_refl 2) hL with ⟨h, _, hPart⟩
  exact hFlat g h (hPart g (List.Mem.tail _ (List.Mem.head _))) hFg

/-- `OOM + AristotleFlat` refutes `TakeExemplificationOnlyPII` (excluding `EncodesLarge`). -/
theorem take4_exemplification_pii_clashes_oom_flat {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hFlat : AristotleFlat W) (hPII : TakeExemplificationOnlyPII W) : False := by
  have hLeib : Leibniz W := fun x y hFx hFy hL hP =>
    hPII x y ⟨fun hx => absurd hx hFx, fun hy => absurd hy hFy⟩ hL hP
  rcases oom_leibniz_two_forms W hOOM hLeib with ⟨f, g, _, hFf, hFg, hfg⟩
  have hnLf : ¬ W.Large f := oom_flat_forbids_large_forms W hOOM hFlat f hFf
  have hnLg : ¬ W.Large g := oom_flat_forbids_large_forms W hOOM hFlat g hFg
  exact hfg (hPII f g
    ⟨fun _ => hFg, fun _ => hFf⟩
    ⟨fun h => absurd h hnLf, fun h => absurd h hnLg⟩
    (fun h => ⟨fun hp => absurd hFf (hFlat f h hp), fun hp => absurd hFg (hFlat g h hp)⟩))

/-- `Fin 5` witness for `ProfileZaltaLeibnizPlato` containing two distinct `¬ EncodesLarge`
    Forms (`3` and `4`), showing `TakeZaltaMonadicPII` is **independent** of `101111`. -/
def modelFin5TwoDiffForms : FiniteWorld 5 where
  id                 := "fin5_two_diff_forms"
  name               := "Zalta + Two Differentiating Forms"
  summary            := "Two non-Largeness Forms indistinguishable by monadic predicates alone (exposing single-property signature boundary)."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form_Large" | 3 => "Form_Diff₁" | _ => "Form_Diff₂"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | 3 => "form_diff" | _ => "tower3"
  form               := fun i => i.val ≥ 2
  large              := fun i => i.val < 2
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => (x.val < 2 && f.val == 2) || (x.val == 0 && f.val == 3)
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

/-- **Verdict (Zalta Encoding Copula Rescue):**
    - `TakeExemplificationOnlyPII` is **refuted** by `ProfileZaltaPlato` (`101110`) and
      `ProfileZaltaLeibnizPlato` (`101111`), and **independent** of `ProfileSelfLoopPlato` (`110100`).
    - Restoring Zalta's monadic encoding copula (`TakeZaltaMonadicPII`) IMMEDIATELY rescues
      `modelFin4ZaltaLeibniz`, making `TakeZaltaMonadicPII` **independent** of `ProfileZaltaLeibnizPlato`! -/
theorem take4_pii_verdicts :
    HasVerdict .refuted     ProfileZaltaPlato        TakeExemplificationOnlyPII ∧
    HasVerdict .refuted     ProfileZaltaLeibnizPlato TakeExemplificationOnlyPII ∧
    HasVerdict .independent ProfileSelfLoopPlato     TakeExemplificationOnlyPII ∧
    HasVerdict .independent ProfileZaltaLeibnizPlato TakeZaltaMonadicPII := by
  refine ⟨⟨zalta_consistent, fun _ W ⟨hO, _, _, hF⟩ hP => take4_exemplification_pii_clashes_oom_flat W hO hF hP⟩,
          ⟨zalta_leibniz_consistent, fun _ W ⟨hO, _, _, hF, _⟩ hP => take4_exemplification_pii_clashes_oom_flat W hO hF hP⟩,
          ⟨?_, ?_⟩,
          ⟨?_, ?_⟩⟩
  · refine ⟨Fin 4, modelFin4SelfLoopLeibniz.toPlatoWorld,
            ⟨modelFin4SelfLoopLeibniz_oom, modelFin4SelfLoopLeibniz_sp, modelFin4SelfLoopLeibniz_unique⟩, ?_⟩
    have h : ∀ x y : Fin 4,
      (modelFin4SelfLoopLeibniz.toPlatoWorld.Form x ↔ modelFin4SelfLoopLeibniz.toPlatoWorld.Form y) →
      (modelFin4SelfLoopLeibniz.toPlatoWorld.Large x ↔ modelFin4SelfLoopLeibniz.toPlatoWorld.Large y) →
      (∀ f, modelFin4SelfLoopLeibniz.toPlatoWorld.Part x f ↔ modelFin4SelfLoopLeibniz.toPlatoWorld.Part y f) →
      x = y := by decide
    exact h
  · refine ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld,
            ⟨modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, modelFin3SelfLoop_unique⟩, ?_⟩
    intro hP
    have h01 : (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩ :=
      hP ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    exact (by decide : (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩) h01
  · refine ⟨Fin 4, modelFin4ZaltaLeibniz.toPlatoWorld,
            ⟨modelFin4ZaltaLeibniz_oom, modelFin4ZaltaLeibniz_ni,
             modelFin4ZaltaLeibniz_unique, modelFin4ZaltaLeibniz_flat, modelFin4ZaltaLeibniz_leibniz⟩, ?_⟩
    have h : ∀ x y : Fin 4,
      (modelFin4ZaltaLeibniz.toPlatoWorld.Form x ↔ modelFin4ZaltaLeibniz.toPlatoWorld.Form y) →
      (modelFin4ZaltaLeibniz.toPlatoWorld.Large x ↔ modelFin4ZaltaLeibniz.toPlatoWorld.Large y) →
      (modelFin4ZaltaLeibniz.toPlatoWorld.EncodesLarge x ↔ modelFin4ZaltaLeibniz.toPlatoWorld.EncodesLarge y) →
      (∀ f, modelFin4ZaltaLeibniz.toPlatoWorld.Part x f ↔ modelFin4ZaltaLeibniz.toPlatoWorld.Part y f) →
      x = y := by decide
    exact h
  · refine ⟨Fin 5, modelFin5TwoDiffForms.toPlatoWorld,
            ⟨oom_of_universal_form modelFin5TwoDiffForms.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide),
             by decide, by decide, by decide, by decide⟩, ?_⟩
    intro hP
    have h34 : (⟨3, by decide⟩ : Fin 5) = ⟨4, by decide⟩ :=
      hP ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    exact (by decide : (⟨3, by decide⟩ : Fin 5) ≠ ⟨4, by decide⟩) h34


/-! ### Take 5: Universal Grounding & The Agrippan Grounding Trilemma (Fixing X1) -/

def TakeUniversalGrounding {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x, ∃ f, W.Part x f

def TransitivePart {U : Type} (W : PlatoWorld U) : Prop :=
  ∀ x y z, W.Part x y → W.Part y z → W.Part x z

/-- Mutual 2-Form witness satisfying `part_encodes_large`, `OOM`, `NI`, `Unique`, and
    `TakeUniversalGrounding` in `Fin 4` (coherentist cycle / *Sophist* communion of Forms:
    `Form_Large` (2) and `Form_Meta` (3) participate in each other; `Large 3 = true`). -/
def modelFin4MutualGrounded : FiniteWorld 4 where
  id                 := "fin4_mutual_grounded"
  name               := "Mutually Grounded Forms (Coherentist Cycle)"
  summary            := "Sphere₁, Sphere₂, and Form_Meta participate in Form_Large; Form_Large participates in Form_Meta (non-transitive cycle)."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form_Large" | _ => "Form_Meta"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | _ => "form_diff"
  form               := fun i => i.val ≥ 2
  large              := fun i => i.val != 2
  encodesLarge       := fun i => i.val == 2
  part               := fun x f =>
    (x.val != 2 && f.val == 2) || (x.val == 2 && f.val == 3)
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

/-- Inductive chain generator for the Agrippan Grounding Trilemma (`UniversalGrounding + NI + TransitivePart`). -/
theorem grounding_chain {U : Type} (W : PlatoWorld U)
    (hGnd : TakeUniversalGrounding W) (hNI : NI W) (hTrans : TransitivePart W) :
    ∀ k : Nat, ∃ xs : List U, xs.Nodup ∧ xs.length = k + 1 ∧
      ∀ a, xs.head? = some a → ∀ y ∈ xs, y ≠ a → W.Part y a
  | 0 => by
    rcases W.two_large_particulars with ⟨a, _, _, _, _, _, _⟩
    refine ⟨[a], by simp, rfl, fun x hx y hy hne => ?_⟩
    simp at hx hy
    exact absurd (hy.trans hx) hne
  | k + 1 => by
    rcases grounding_chain W hGnd hNI hTrans k with ⟨xs, hnd, hlen, hdom⟩
    cases xs with
    | nil => simp at hlen
    | cons a tail =>
      rcases hGnd a with ⟨f, hPaf⟩
      have hfnot : f ∉ a :: tail := by
        intro hmem
        cases hmem with
        | head => exact hNI a hPaf
        | tail _ hyt =>
          have hfa : f ≠ a := fun h => hNI a (h ▸ hPaf)
          have hPfa : W.Part f a := hdom a rfl f (List.Mem.tail _ hyt) hfa
          exact hNI f (hTrans f a f hPfa hPaf)
      refine ⟨f :: a :: tail, List.nodup_cons.mpr ⟨hfnot, hnd⟩, by simp [hlen], fun x hx y hy hne => ?_⟩
      simp at hx
      subst hx
      cases hy with
      | head => exact absurd rfl hne
      | tail _ hya =>
        cases hya with
        | head => exact hPaf
        | tail _ hyt =>
          have hya' : y ≠ a := fun h => by
            rw [List.nodup_cons] at hnd
            exact hnd.1 (h ▸ hyt)
          exact hTrans y a f (hdom a rfl y (List.Mem.tail _ hyt) hya') hPaf

/-- **The Agrippan Grounding Trilemma (Exact 4-Way Separation):**
    1. **Strict Acyclic Universal Grounding (`TakeUniversalGrounding + NI + TransitivePart`)**
       rules out ALL finite worlds `Fin n` — forcing **Infinitism** (`modelNatTower`).
    2. Dropping `TakeUniversalGrounding` → **Foundationalism** (`modelFin3Zalta` with `NI + TransitivePart + AristotleFlat`).
    3. Dropping `NI` → **Self-Grounding** (`modelFin3SelfLoop`).
    4. Dropping `TransitivePart` → **Coherentist Cycles / *Sophist* Communion** (`modelFin4MutualGrounded`). -/
theorem take5_agrippan_grounding_trilemma :
    (∀ n (W : PlatoWorld (Fin n)), ¬ (TakeUniversalGrounding W ∧ NI W ∧ TransitivePart W)) ∧
    (TakeUniversalGrounding modelNatTower ∧ NI modelNatTower ∧ TransitivePart modelNatTower) ∧
    (NI modelFin3Zalta.toPlatoWorld ∧ TransitivePart modelFin3Zalta.toPlatoWorld ∧ AristotleFlat modelFin3Zalta.toPlatoWorld) ∧
    (TakeUniversalGrounding modelFin3SelfLoop.toPlatoWorld ∧ TransitivePart modelFin3SelfLoop.toPlatoWorld) ∧
    (OOM modelFin4MutualGrounded.toPlatoWorld ∧ NI modelFin4MutualGrounded.toPlatoWorld ∧
     Unique modelFin4MutualGrounded.toPlatoWorld ∧ TakeUniversalGrounding modelFin4MutualGrounded.toPlatoWorld) := by
  refine ⟨?_, ⟨fun x => ⟨max 2 (x + 1), Nat.le_max_left _ _, by omega⟩,
               modelNatTower_ni, fun _ _ _ ⟨_, hxy⟩ ⟨hz, hyz⟩ => ⟨hz, Nat.lt_trans hxy hyz⟩⟩,
          ⟨modelFin3Zalta_ni, ?_, modelFin3Zalta_flat⟩,
          ⟨fun _ => ⟨⟨2, by decide⟩, rfl⟩, ?_⟩,
          ⟨oom_of_universal_form modelFin4MutualGrounded.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide),
           by decide, by decide, ?_⟩⟩
  · intro n W ⟨hG, hN, hT⟩
    rcases grounding_chain W hG hN hT n with ⟨xs, hnd, hlen, _⟩
    exact no_nodup_fin_gt hnd (by omega)
  · have h : ∀ x y z : Fin 3, modelFin3Zalta.toPlatoWorld.Part x y →
        modelFin3Zalta.toPlatoWorld.Part y z → modelFin3Zalta.toPlatoWorld.Part x z := by decide
    exact h
  · have h : ∀ x y z : Fin 3, modelFin3SelfLoop.toPlatoWorld.Part x y →
        modelFin3SelfLoop.toPlatoWorld.Part y z → modelFin3SelfLoop.toPlatoWorld.Part x z := by decide
    exact h
  · have h : ∀ x : Fin 4, ∃ f : Fin 4, modelFin4MutualGrounded.toPlatoWorld.Part x f := by decide
    exact h

/-- **Verdict:** `TakeUniversalGrounding` is **refuted** by `ProfileZaltaPlato` (`AristotleFlat`),
    and **independent** of both `ProfileSelfLoopPlato` (`110100`) and `ProfileThirdManPlato` (`111000`). -/
theorem take5_grounding_verdicts :
    HasVerdict .refuted     ProfileZaltaPlato    TakeUniversalGrounding ∧
    HasVerdict .independent ProfileSelfLoopPlato TakeUniversalGrounding ∧
    HasVerdict .independent ProfileThirdManPlato TakeUniversalGrounding := by
  refine ⟨⟨zalta_consistent, ?_⟩,
          ⟨?_, ?_⟩,
          ⟨?_, ?_⟩⟩
  · intro _ W ⟨_, _, _, hFlat⟩ hGnd
    rcases W.two_large_particulars with ⟨a, _, _, _, _, _, _⟩
    rcases hGnd a with ⟨f, hPaf⟩
    rcases hGnd f with ⟨g, hPfg⟩
    exact hFlat f g hPfg (W.part_to_form a f hPaf)
  · exact ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld,
           ⟨modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, modelFin3SelfLoop_unique⟩,
           fun _ => ⟨⟨2, by decide⟩, rfl⟩⟩
  · refine ⟨Fin 4, modelFin4SelfLoopLeibniz.toPlatoWorld,
            ⟨modelFin4SelfLoopLeibniz_oom, modelFin4SelfLoopLeibniz_sp, modelFin4SelfLoopLeibniz_unique⟩, ?_⟩
    intro hGnd
    rcases hGnd ⟨3, by decide⟩ with ⟨f, hp⟩
    have hno : ∀ f : Fin 4, ¬ modelFin4SelfLoopLeibniz.toPlatoWorld.Part ⟨3, by decide⟩ f := by decide
    exact hno f hp
  · exact ⟨Nat, modelNatTower,
           ⟨modelNatTower_oom, modelNatTower_sp, modelNatTower_ni⟩,
           fun x => ⟨max 2 (x + 1), Nat.le_max_left _ _, by omega⟩⟩
  · refine ⟨Nat, modelNatTowerLeibniz,
            ⟨modelNatTowerLeibniz_oom, modelNatTowerLeibniz_sp, modelNatTowerLeibniz_ni⟩, ?_⟩
    intro hGnd
    rcases hGnd 2 with ⟨f, hp⟩
    rcases hp with ⟨_, h0⟩ | ⟨_, hne, _⟩
    · omega
    · exact hne rfl


/-! ## Part 3: Axiom Audit for All Benchmarks (Zero `sorry`, Standard Axioms Only) -/

#print axioms parmenides_132a_oom_quantifier_sensitivity
#print axioms republic_597c_third_bed_proves_unique
#print axioms republic_597c_nonvacuous_consistent
#print axioms republic_597c_plus_ni_collides
#print axioms republic_597c_premise_necessity
#print axioms parmenides_132d_likeness_regress
#print axioms parmenides_132d_likeness_reductio
#print axioms parmenides_132d_infinite_witness
#print axioms parmenides_132d_premise_necessity
#print axioms phaedo_safe_cause_separates_form_from_simmias
#print axioms phaedo_core_consistent_fin2
#print axioms phaedo_premise_necessity
#print axioms profile_naive_plato_inconsistent
#print axioms take1_nominalism_verdicts
#print axioms take1_nominalism_consistent_with_nonform_pii
#print axioms take2_category_not_instance_verdicts
#print axioms take3_monism_verdicts
#print axioms take4_pii_verdicts
#print axioms take5_agrippan_grounding_trilemma
#print axioms take5_grounding_verdicts

end MetaphysicalCollider.Benchmarks
