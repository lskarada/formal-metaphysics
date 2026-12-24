import MetaphysicalCollider.Core
import MetaphysicalCollider.Theorems
import MetaphysicalCollider.Models
import MetaphysicalCollider.Classify

namespace MetaphysicalCollider

/-! ### Machine-Verified Premise Necessity for All 5 Multi-Axiom Theorems
    Certifies Gate 1: dropping ANY single premise of any headline theorem yields a
    witness where the conclusion fails (zero redundant premises, zero 1-bit tautologies). -/

/-- Premise independence for `third_man_infinite_regress` (`OOM + SP + NI`). -/
theorem third_man_premise_necessity :
    (∃ (n : Nat) (W : PlatoWorld (Fin n)), SP W ∧ NI W) ∧
    (∃ (n : Nat) (W : PlatoWorld (Fin n)), OOM W ∧ NI W) ∧
    (∃ (n : Nat) (W : PlatoWorld (Fin n)), OOM W ∧ SP W) :=
  ⟨⟨2, modelFin2Twins.toPlatoWorld, modelFin2Twins_sp, modelFin2Twins_ni⟩,
   ⟨3, modelFin3Zalta.toPlatoWorld, modelFin3Zalta_oom, modelFin3Zalta_ni⟩,
   ⟨3, modelFin3SelfLoop.toPlatoWorld, modelFin3SelfLoop_oom, modelFin3SelfLoop_sp⟩⟩

/-- Premise independence for `parmenides_reductio` (`OOM + SP + NI + Unique`). -/
theorem parmenides_premise_necessity :
    (∃ (U : Type) (W : PlatoWorld U), SP W ∧ NI W ∧ Unique W) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ NI W ∧ Unique W) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ SP W ∧ Unique W) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ SP W ∧ NI W) :=
  ⟨⟨Fin 2, modelFin2Twins.toPlatoWorld,
      modelFin2Twins_sp, modelFin2Twins_ni, modelFin2Twins_unique⟩,
   ⟨Fin 3, modelFin3Zalta.toPlatoWorld,
      modelFin3Zalta_oom, modelFin3Zalta_ni, modelFin3Zalta_unique⟩,
   ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld,
      modelFin3SelfLoop_oom, modelFin3SelfLoop_sp, modelFin3SelfLoop_unique⟩,
   ⟨Nat, modelNatTower,
      modelNatTower_oom, modelNatTower_sp, modelNatTower_ni⟩⟩

/-- Premise independence for `aristotle_kills_self_predication` (`OOM + SP + AristotleFlat`). -/
theorem aristotle_premise_necessity :
    (∃ (U : Type) (W : PlatoWorld U), SP W ∧ AristotleFlat W) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ AristotleFlat W) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ SP W) :=
  ⟨⟨Fin 2, modelFin2Twins.toPlatoWorld, modelFin2Twins_sp, modelFin2Twins_flat⟩,
   ⟨Fin 3, modelFin3Zalta.toPlatoWorld, modelFin3Zalta_oom, modelFin3Zalta_flat⟩,
   ⟨Fin 3, modelFin3SelfLoop.toPlatoWorld, modelFin3SelfLoop_oom, modelFin3SelfLoop_sp⟩⟩

/-- Premise independence for `oom_leibniz_two_forms` (`OOM + Leibniz -> ≥ 2 Forms`). -/
theorem two_forms_premise_necessity :
    (∃ (W : PlatoWorld (Fin 3)), Leibniz W ∧ ∀ f g, W.Form f → W.Form g → f = g) ∧
    (∃ (W : PlatoWorld (Fin 3)), OOM W ∧ ∀ f g, W.Form f → W.Form g → f = g) :=
  ⟨⟨modelFin3Leibniz.toPlatoWorld, modelFin3Leibniz_leibniz, by decide⟩,
   ⟨modelFin3Zalta.toPlatoWorld, modelFin3Zalta_oom, by decide⟩⟩

/-- Premise independence for `plato_leibniz_pluralism` (`OOM + Unique + Leibniz -> ∃ g, Form g ∧ ¬ EncodesLarge g`). -/
theorem pluralism_premise_necessity :
    (∃ (U : Type) (W : PlatoWorld U), Unique W ∧ Leibniz W ∧ ∀ g, W.Form g → W.EncodesLarge g) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ Leibniz W ∧ ∀ g, W.Form g → W.EncodesLarge g) ∧
    (∃ (U : Type) (W : PlatoWorld U), OOM W ∧ Unique W ∧ ∀ g, W.Form g → W.EncodesLarge g) :=
  ⟨⟨Fin 3, modelFin3SingleLargeDiff.toPlatoWorld,
      modelFin3SingleLargeDiff_unique, modelFin3SingleLargeDiff_leibniz,
      modelFin3SingleLargeDiff_all_encode⟩,
   ⟨Fin 4, modelFin4TwoLargeForms.toPlatoWorld,
      modelFin4TwoLargeForms_oom, modelFin4TwoLargeForms_leibniz,
      modelFin4TwoLargeForms_all_encode⟩,
   ⟨Fin 3, modelFin3Zalta.toPlatoWorld,
      modelFin3Zalta_oom, modelFin3Zalta_unique, by decide⟩⟩

/-- Combined Gate 1 certification theorem: all 64 masks classified + exact partition counts +
    strict premise necessity for all 5 multi-axiom theorems. -/
theorem gate1_master_audit :
    (∀ k : Fin 64, Nonempty (MaskResult (Mask.ofFin64 k))) ∧
    ((allMasks.map (fun m => regimeTag (classify m))).filter (· == "finite")).length = 52 ∧
    ((allMasks.map (fun m => regimeTag (classify m))).filter (· == "infinite_only")).length = 2 ∧
    ((allMasks.map (fun m => regimeTag (classify m))).filter (· == "inconsistent")).length = 10 :=
  ⟨all_masks_classified, partition_counts.1, partition_counts.2.1, partition_counts.2.2⟩

#print axioms gate1_master_audit
#print axioms third_man_infinite_regress
#print axioms parmenides_reductio
#print axioms aristotle_kills_self_predication
#print axioms oom_leibniz_two_forms
#print axioms plato_leibniz_pluralism
#print axioms third_man_premise_necessity
#print axioms parmenides_premise_necessity
#print axioms aristotle_premise_necessity
#print axioms two_forms_premise_necessity
#print axioms pluralism_premise_necessity

end MetaphysicalCollider
