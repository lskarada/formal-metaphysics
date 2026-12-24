import MetaphysicalCollider.Core

namespace MetaphysicalCollider

/-! ### Finite Minimal Witnesses (`Fin 2`, `Fin 3`, `Fin 4`) -/

-- @snippet:model_fin2_twins
/-- Minimal `Fin 2` witness (Max Black Twins): two indiscernible concrete `Large`
    particulars and zero Forms. Satisfies every mask with `OOM = false` and `Leibniz = false`
    (note: `SP`, `NI`, `Unique`, and `Flat` hold vacuously when zero Forms exist). -/
def modelFin2Twins : FiniteWorld 2 where
  id                 := "fin2_twins"
  name               := "Max Black Twins"
  summary            := "Two indiscernible concrete Large particulars and zero Forms."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | _ => "Sphere₂"
  slots              := fun i => match i.val with | 0 => "sphere1" | _ => "sphere2"
  form               := fun _ => false
  large              := fun _ => true
  encodesLarge       := fun _ => false
  part               := fun _ _ => false
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin2Twins_sp : SP modelFin2Twins.toPlatoWorld := by decide
theorem modelFin2Twins_ni : NI modelFin2Twins.toPlatoWorld := by decide
theorem modelFin2Twins_unique : Unique modelFin2Twins.toPlatoWorld := by decide
theorem modelFin2Twins_flat : AristotleFlat modelFin2Twins.toPlatoWorld := by decide
-- @end:model_fin2_twins

-- @snippet:model_fin3_leibniz
/-- Minimal `Fin 3` witness (Leibniz Differentiator): two concrete `Large` particulars
    distinguished by a single Form `Form_Diff` (`Part 0 2`, `¬ Part 1 2`). -/
def modelFin3Leibniz : FiniteWorld 3 where
  id                 := "fin3_leibniz"
  name               := "Leibniz Differentiator"
  summary            := "Two concrete Large spheres distinguished by one non-Largeness Form."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | 1 => "Sphere₂" | _ => "Form_Diff"
  slots              := fun i => match i.val with | 0 => "sphere1" | 1 => "sphere2" | _ => "form_diff"
  form               := fun i => i.val == 2
  large              := fun i => i.val < 2
  encodesLarge       := fun _ => false
  part               := fun x f => x.val == 0 && f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin3Leibniz_sp : SP modelFin3Leibniz.toPlatoWorld := by decide
theorem modelFin3Leibniz_ni : NI modelFin3Leibniz.toPlatoWorld := by decide
theorem modelFin3Leibniz_unique : Unique modelFin3Leibniz.toPlatoWorld := by decide
theorem modelFin3Leibniz_flat : AristotleFlat modelFin3Leibniz.toPlatoWorld := by decide
theorem modelFin3Leibniz_leibniz : Leibniz modelFin3Leibniz.toPlatoWorld := by decide
-- @end:model_fin3_leibniz

-- @snippet:model_fin3_zalta
/-- Minimal `Fin 3` witness (Zalta's Rescue): `Form_Large` encodes Largeness without
    exemplifying `Large`, allowing consistent finite Platonism under `OOM + NI + Unique + Flat`. -/
def modelFin3Zalta : FiniteWorld 3 where
  id                 := "fin3_zalta"
  name               := "Zalta's Rescue"
  summary            := "Two concrete Large spheres participating in Form_Large, which encodes without exemplifying Large."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | 1 => "Sphere₂" | _ => "Form_Large"
  slots              := fun i => match i.val with | 0 => "sphere1" | 1 => "sphere2" | _ => "form_large"
  form               := fun i => i.val == 2
  large              := fun i => i.val < 2
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => x.val < 2 && f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin3Zalta_oom : OOM modelFin3Zalta.toPlatoWorld :=
  oom_of_universal_form modelFin3Zalta.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide)
theorem modelFin3Zalta_ni : NI modelFin3Zalta.toPlatoWorld := by decide
theorem modelFin3Zalta_unique : Unique modelFin3Zalta.toPlatoWorld := by decide
theorem modelFin3Zalta_flat : AristotleFlat modelFin3Zalta.toPlatoWorld := by decide
-- @end:model_fin3_zalta

-- @snippet:model_fin4_zalta_leibniz
/-- Minimal `Fin 4` witness (Zalta + Leibniz): adding Form-grounded PII to Zalta's Rescue
    forces a fourth node `Form_Diff` to distinguish the two concrete spheres. -/
def modelFin4ZaltaLeibniz : FiniteWorld 4 where
  id                 := "fin4_zalta_leibniz"
  name               := "Plato + Leibniz Pluralism"
  summary            := "Two concrete spheres share Form_Large (encoding-only) while Form_Diff distinguishes Sphere₁."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form_Large" | _ => "Form_Diff"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | _ => "form_diff"
  form               := fun i => i.val ≥ 2
  large              := fun i => i.val < 2
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => (x.val < 2 && f.val == 2) || (x.val == 0 && f.val == 3)
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin4ZaltaLeibniz_oom : OOM modelFin4ZaltaLeibniz.toPlatoWorld :=
  oom_of_universal_form modelFin4ZaltaLeibniz.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide)
theorem modelFin4ZaltaLeibniz_ni : NI modelFin4ZaltaLeibniz.toPlatoWorld := by decide
theorem modelFin4ZaltaLeibniz_unique : Unique modelFin4ZaltaLeibniz.toPlatoWorld := by decide
theorem modelFin4ZaltaLeibniz_flat : AristotleFlat modelFin4ZaltaLeibniz.toPlatoWorld := by decide
theorem modelFin4ZaltaLeibniz_leibniz : Leibniz modelFin4ZaltaLeibniz.toPlatoWorld := by decide
-- @end:model_fin4_zalta_leibniz

-- @snippet:model_fin3_self_loop
/-- Minimal `Fin 3` witness (Self-Participation Loop): dropping `NI` and `AristotleFlat`
    lets a self-predicating `Form_Large` participate in itself (`Part 2 2`). -/
def modelFin3SelfLoop : FiniteWorld 3 where
  id                 := "fin3_self_loop"
  name               := "Self-Participation Loop"
  summary            := "Form_Large is itself Large and halts the regress by participating in itself."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | 1 => "Sphere₂" | _ => "Form_Large"
  slots              := fun i => match i.val with | 0 => "sphere1" | 1 => "sphere2" | _ => "form_large"
  form               := fun i => i.val == 2
  large              := fun _ => true
  encodesLarge       := fun i => i.val == 2
  part               := fun _ f => f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin3SelfLoop_oom : OOM modelFin3SelfLoop.toPlatoWorld :=
  oom_of_universal_form modelFin3SelfLoop.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide)
theorem modelFin3SelfLoop_sp : SP modelFin3SelfLoop.toPlatoWorld := by decide
theorem modelFin3SelfLoop_unique : Unique modelFin3SelfLoop.toPlatoWorld := by decide
-- @end:model_fin3_self_loop

-- @snippet:model_fin4_self_loop_leibniz
/-- Minimal `Fin 4` witness (Self-Participation Loop + Leibniz): self-participating
    `Form_Large` plus a differentiating `Form_Diff` for `Sphere₁`. -/
def modelFin4SelfLoopLeibniz : FiniteWorld 4 where
  id                 := "fin4_self_loop_leibniz"
  name               := "Self-Loop + Leibniz"
  summary            := "Self-participating Form_Large covers all Large nodes while Form_Diff distinguishes Sphere₁."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form_Large" | _ => "Form_Diff"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | _ => "form_diff"
  form               := fun i => i.val ≥ 2
  large              := fun i => i.val < 3
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => (x.val < 3 && f.val == 2) || (x.val == 0 && f.val == 3)
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin4SelfLoopLeibniz_oom : OOM modelFin4SelfLoopLeibniz.toPlatoWorld :=
  oom_of_universal_form modelFin4SelfLoopLeibniz.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide)
theorem modelFin4SelfLoopLeibniz_sp : SP modelFin4SelfLoopLeibniz.toPlatoWorld := by decide
theorem modelFin4SelfLoopLeibniz_unique : Unique modelFin4SelfLoopLeibniz.toPlatoWorld := by decide
theorem modelFin4SelfLoopLeibniz_leibniz : Leibniz modelFin4SelfLoopLeibniz.toPlatoWorld := by decide
-- @end:model_fin4_self_loop_leibniz

/-! ### Auxiliary Countermodels for Non-Vacuous Premise-Independence Audits -/

/-- Non-vacuous `OOM`-drop witness (`Fin 3`): two concrete `Large` spheres plus an isolated
    self-predicating `Form_Large` (`EncodesLarge 2 = true, Large 2 = true, Part 0 2 = true, ¬ Part 1 2`).
    Satisfies `SP + NI + Unique + AristotleFlat + (∃ f, EncodesLarge f) + (∃ x f, Part x f)`
    NON-VACUOUSLY without `OOM`. -/
def modelFin3NonVacuousNoOOM : FiniteWorld 3 where
  id                 := "fin3_nonvacuous_no_oom"
  name               := "Non-Vacuous SP Form Without OOM"
  summary            := "A real self-predicating Form_Large participated in by Sphere₁ only; satisfies SP, NI, Unique, and Flat non-vacuously while OOM fails."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | 1 => "Sphere₂" | _ => "Form_Large"
  slots              := fun i => match i.val with | 0 => "sphere1" | 1 => "sphere2" | _ => "form_large"
  form               := fun i => i.val == 2
  large              := fun _ => true
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => x.val == 0 && f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin3NonVacuousNoOOM_sp : SP modelFin3NonVacuousNoOOM.toPlatoWorld := by decide
theorem modelFin3NonVacuousNoOOM_ni : NI modelFin3NonVacuousNoOOM.toPlatoWorld := by decide
theorem modelFin3NonVacuousNoOOM_unique : Unique modelFin3NonVacuousNoOOM.toPlatoWorld := by decide
theorem modelFin3NonVacuousNoOOM_flat : AristotleFlat modelFin3NonVacuousNoOOM.toPlatoWorld := by decide

/-- Countermodel showing `OOM + Leibniz` without `Unique` does NOT force a non-Largeness Form:
    both Forms (`2` and `3`) encode Largeness. -/
def modelFin4TwoLargeForms : FiniteWorld 4 where
  id                 := "fin4_two_large_forms"
  name               := "Two Forms of Largeness"
  summary            := "Without Unique, a second Form of Largeness can distinguish the spheres."
  labels             := fun i => match i.val with
    | 0 => "Sphere₁" | 1 => "Sphere₂" | 2 => "Form_Large₁" | _ => "Form_Large₂"
  slots              := fun i => match i.val with
    | 0 => "sphere1" | 1 => "sphere2" | 2 => "form_large" | _ => "form_diff"
  form               := fun i => i.val ≥ 2
  large              := fun i => i.val < 2
  encodesLarge       := fun i => i.val ≥ 2
  part               := fun x f => (x.val < 2 && f.val == 2) || (x.val == 0 && f.val == 3)
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin4TwoLargeForms_oom : OOM modelFin4TwoLargeForms.toPlatoWorld :=
  oom_of_universal_form modelFin4TwoLargeForms.toPlatoWorld ⟨2, by decide⟩ (by decide) (by decide)
theorem modelFin4TwoLargeForms_leibniz : Leibniz modelFin4TwoLargeForms.toPlatoWorld := by decide
theorem modelFin4TwoLargeForms_all_encode :
    ∀ g, modelFin4TwoLargeForms.toPlatoWorld.Form g →
      modelFin4TwoLargeForms.toPlatoWorld.EncodesLarge g := by decide

/-- Countermodel showing `Unique + Leibniz` without `OOM` does NOT force a non-Largeness Form:
    the single differentiating Form `2` can itself encode Largeness. -/
def modelFin3SingleLargeDiff : FiniteWorld 3 where
  id                 := "fin3_single_large_diff"
  name               := "Single Differentiating Form of Largeness"
  summary            := "Without OOM, a single Form of Largeness can cover only Sphere₁."
  labels             := fun i => match i.val with | 0 => "Sphere₁" | 1 => "Sphere₂" | _ => "Form_Large"
  slots              := fun i => match i.val with | 0 => "sphere1" | 1 => "sphere2" | _ => "form_large"
  form               := fun i => i.val == 2
  large              := fun i => i.val < 2
  encodesLarge       := fun i => i.val == 2
  part               := fun x f => x.val == 0 && f.val == 2
  encodes_form       := by decide
  part_to_form       := by decide
  part_encodes_large := by decide
  two_large_particulars := by decide

theorem modelFin3SingleLargeDiff_unique : Unique modelFin3SingleLargeDiff.toPlatoWorld := by decide
theorem modelFin3SingleLargeDiff_leibniz : Leibniz modelFin3SingleLargeDiff.toPlatoWorld := by decide
theorem modelFin3SingleLargeDiff_all_encode :
    ∀ g, modelFin3SingleLargeDiff.toPlatoWorld.Form g →
      modelFin3SingleLargeDiff.toPlatoWorld.EncodesLarge g := by decide

/-! ### Countably Infinite `Nat` Cumulative Tower Witnesses -/

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ listMax xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head => exact Nat.le_max_left y (listMax ys)
    | tail _ hys => exact Nat.le_trans (le_listMax ys x hys) (Nat.le_max_right y (listMax ys))

-- @snippet:model_nat_tower
/-- Countably infinite cumulative tower over `Nat` (`OOM + SP + NI`, `Unique = OFF`):
    `0, 1` are concrete spheres; `2, 3, 4, ...` are Forms `F₁, F₂, F₃, ...` with `Part x f ↔ f ≥ 2 ∧ x < f`. -/
def modelNatTower : PlatoWorld Nat where
  Form               := fun n => n ≥ 2
  Large              := fun _ => True
  EncodesLarge       := fun n => n ≥ 2
  Part               := fun x f => f ≥ 2 ∧ x < f
  encodes_form       := fun _ h => h
  part_to_form       := fun _ _ h => h.1
  part_encodes_large := fun _ _ _ _ => trivial
  two_large_particulars := ⟨0, 1, by decide, by decide, by decide, trivial, trivial⟩

theorem modelNatTower_oom : OOM modelNatTower := by
  intro xs _ _ _
  refine ⟨max 2 (listMax xs + 1), Nat.le_max_left _ _, fun x hx => ⟨Nat.le_max_left _ _, ?_⟩⟩
  have hle : x ≤ listMax xs := le_listMax xs x hx
  have hmax : listMax xs + 1 ≤ max 2 (listMax xs + 1) := Nat.le_max_right _ _
  omega

theorem modelNatTower_sp : SP modelNatTower := fun _ _ => trivial
theorem modelNatTower_ni : NI modelNatTower := fun x h => Nat.lt_irrefl x h.2
-- @end:model_nat_tower

-- @snippet:model_nat_tower_leibniz
/-- Countably infinite cumulative tower with Leibniz (`OOM + SP + NI + Leibniz`, `Unique = OFF`):
    `0, 1` are concrete spheres; `2` is `Form_Diff` (`Part 0 2`); `3, 4, 5, ...` form the
    cumulative Largeness tower `F₁, F₂, F₃, ...` over all `Large` nodes (`x ≠ 2`). -/
def modelNatTowerLeibniz : PlatoWorld Nat where
  Form               := fun n => n ≥ 2
  Large              := fun n => n ≠ 2
  EncodesLarge       := fun n => n ≥ 3
  Part               := fun x f => (f = 2 ∧ x = 0) ∨ (f ≥ 3 ∧ x ≠ 2 ∧ x < f)
  encodes_form       := fun _ h => by omega
  part_to_form       := fun _ _ h => by rcases h with ⟨rfl, _⟩ | ⟨h3, _, _⟩ <;> omega
  part_encodes_large := fun x f hf hp => by
    rcases hp with ⟨rfl, _⟩ | ⟨_, hne, _⟩
    · omega
    · exact hne
  two_large_particulars := ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem modelNatTowerLeibniz_oom : OOM modelNatTowerLeibniz := by
  intro xs _ _ hLarge
  refine ⟨max 3 (listMax xs + 1), Nat.le_max_left _ _, fun x hx => Or.inr ⟨Nat.le_max_left _ _, hLarge x hx, ?_⟩⟩
  have hle : x ≤ listMax xs := le_listMax xs x hx
  have hmax : listMax xs + 1 ≤ max 3 (listMax xs + 1) := Nat.le_max_right _ _
  omega

theorem modelNatTowerLeibniz_sp : SP modelNatTowerLeibniz := fun f h => by
  change f ≠ 2
  change f ≥ 3 at h
  omega

theorem modelNatTowerLeibniz_ni : NI modelNatTowerLeibniz := by
  intro x h
  rcases h with ⟨h2, h0⟩ | ⟨_, _, hlt⟩
  · omega
  · exact Nat.lt_irrefl x hlt

theorem modelNatTowerLeibniz_leibniz : Leibniz modelNatTowerLeibniz := by
  intro x y hFx hFy _ hPart
  have hx : x < 2 := by
    change ¬ (x ≥ 2) at hFx
    omega
  have hy : y < 2 := by
    change ¬ (y ≥ 2) at hFy
    omega
  have h2 := hPart 2
  have hx0 : x = 0 ↔ y = 0 := by
    constructor
    · intro hx0
      have hp : modelNatTowerLeibniz.Part x 2 := Or.inl ⟨rfl, hx0⟩
      rcases h2.mp hp with ⟨_, hy0⟩ | ⟨h3, _, _⟩
      · exact hy0
      · omega
    · intro hy0
      have hp : modelNatTowerLeibniz.Part y 2 := Or.inl ⟨rfl, hy0⟩
      rcases h2.mpr hp with ⟨_, hx0⟩ | ⟨h3, _, _⟩
      · exact hx0
      · omega
  omega
-- @end:model_nat_tower_leibniz

end MetaphysicalCollider
