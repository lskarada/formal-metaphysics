import MetaphysicalCollider.Core
import MetaphysicalCollider.Theorems
import MetaphysicalCollider.Models

namespace MetaphysicalCollider

/-- Computable `Type`-level infinite witness bundled with satisfaction and `noFinite` proof. -/
structure InfiniteWitness (m : Mask) where
  id           : String
  name         : String
  summary      : String
  hasDiffForm  : Bool
  world        : PlatoWorld Nat
  sat          : Satisfies m world
  noFinite     : ∀ n (W : PlatoWorld (Fin n)), ¬ Satisfies m W

/-- Proof-carrying inconsistency reason distinguishing single vs. dual unsat cores. -/
inductive InconsistentReason (m : Mask) where
  | aristotleClash
      (proof : ∀ (U : Type) (W : PlatoWorld U), ¬ Satisfies m W)
  | parmenidesReductio
      (proof : ∀ (U : Type) (W : PlatoWorld U), ¬ Satisfies m W)
  | bothClashes
      (aristotleProof  : ∀ (U : Type) (W : PlatoWorld U), ¬ Satisfies m W)
      (parmenidesProof : ∀ (U : Type) (W : PlatoWorld U), ¬ Satisfies m W)

/-- `Type`-level exhaustive classification result (zero `Prop` erasure):
    every mask yields either a minimal finite model, a countably infinite tower
    with a no-finite-model proof, or an outright inconsistency proof. -/
inductive MaskResult (m : Mask) : Type where
  | finite (n : Nat)
      (witness : FiniteWorld n)
      (sat : Satisfies m witness.toPlatoWorld)
      (minimal : ∀ k, k < n → ∀ (W : PlatoWorld (Fin k)), ¬ Satisfies m W)
      (lowerBoundTheoremId : String)
      (witnessSnippetId : String)
  | infiniteOnly
      (witness : InfiniteWitness m)
      (lowerBoundTheoremId : String)
      (witnessSnippetId : String)
  | inconsistent
      (reason : InconsistentReason m)
      (primaryTheoremId : String)

/-- Exhaustive kernel-verified classifier for all `2^6 = 64` axiom masks. -/
def classify (m : Mask) : MaskResult m :=
  match m with
  -- Region 1: ¬OOM ∧ ¬Leibniz (16 masks) -> Fin 2 Max Black Twins
  | ⟨false, _, _, _, _, false⟩ =>
    .finite 2 modelFin2Twins
      ⟨fun h => Bool.noConfusion h,
       fun _ => modelFin2Twins_sp,
       fun _ => modelFin2Twins_ni,
       fun _ => modelFin2Twins_unique,
       fun _ => modelFin2Twins_flat,
       fun h => Bool.noConfusion h⟩
      (fun _ hk W _ => two_particulars_min_2 W hk)
      "two_particulars_min_2"
      "model_fin2_twins"

  -- Region 2: ¬OOM ∧ Leibniz (16 masks) -> Fin 3 Leibniz Differentiator
  | ⟨false, _, _, _, _, true⟩ =>
    .finite 3 modelFin3Leibniz
      ⟨fun h => Bool.noConfusion h,
       fun _ => modelFin3Leibniz_sp,
       fun _ => modelFin3Leibniz_ni,
       fun _ => modelFin3Leibniz_unique,
       fun _ => modelFin3Leibniz_flat,
       fun _ => modelFin3Leibniz_leibniz⟩
      (fun _ hk W hSat => leibniz_min_size_ge_3 W (hSat.2.2.2.2.2 rfl) hk)
      "leibniz_forces_forms"
      "model_fin3_leibniz"

  -- Region 3: OOM ∧ ¬SP ∧ ¬Leibniz (8 masks) -> Fin 3 Zalta's Rescue
  | ⟨true, false, _, _, _, false⟩ =>
    .finite 3 modelFin3Zalta
      ⟨fun _ => modelFin3Zalta_oom,
       fun h => Bool.noConfusion h,
       fun _ => modelFin3Zalta_ni,
       fun _ => modelFin3Zalta_unique,
       fun _ => modelFin3Zalta_flat,
       fun h => Bool.noConfusion h⟩
      (fun _ hk W hSat => oom_min_size_ge_3 W (hSat.1 rfl) hk)
      "oom_forces_form"
      "model_fin3_zalta"

  -- Region 4: OOM ∧ ¬SP ∧ Leibniz (8 masks) -> Fin 4 Zalta + Leibniz
  | ⟨true, false, _, _, _, true⟩ =>
    .finite 4 modelFin4ZaltaLeibniz
      ⟨fun _ => modelFin4ZaltaLeibniz_oom,
       fun h => Bool.noConfusion h,
       fun _ => modelFin4ZaltaLeibniz_ni,
       fun _ => modelFin4ZaltaLeibniz_unique,
       fun _ => modelFin4ZaltaLeibniz_flat,
       fun _ => modelFin4ZaltaLeibniz_leibniz⟩
      (fun _ hk W hSat => oom_leibniz_min_size_ge_4 W (hSat.1 rfl) (hSat.2.2.2.2.2 rfl) hk)
      "oom_leibniz_two_forms"
      "model_fin4_zalta_leibniz"

  -- Region 5: OOM ∧ SP ∧ ¬Flat ∧ ¬NI ∧ ¬Leibniz (2 masks) -> Fin 3 Self-Loop
  | ⟨true, true, false, _, false, false⟩ =>
    .finite 3 modelFin3SelfLoop
      ⟨fun _ => modelFin3SelfLoop_oom,
       fun _ => modelFin3SelfLoop_sp,
       fun h => Bool.noConfusion h,
       fun _ => modelFin3SelfLoop_unique,
       fun h => Bool.noConfusion h,
       fun h => Bool.noConfusion h⟩
      (fun _ hk W hSat => oom_min_size_ge_3 W (hSat.1 rfl) hk)
      "oom_forces_form"
      "model_fin3_self_loop"

  -- Region 6: OOM ∧ SP ∧ ¬Flat ∧ ¬NI ∧ Leibniz (2 masks) -> Fin 4 Self-Loop + Leibniz
  | ⟨true, true, false, _, false, true⟩ =>
    .finite 4 modelFin4SelfLoopLeibniz
      ⟨fun _ => modelFin4SelfLoopLeibniz_oom,
       fun _ => modelFin4SelfLoopLeibniz_sp,
       fun h => Bool.noConfusion h,
       fun _ => modelFin4SelfLoopLeibniz_unique,
       fun h => Bool.noConfusion h,
       fun _ => modelFin4SelfLoopLeibniz_leibniz⟩
      (fun _ hk W hSat => oom_leibniz_min_size_ge_4 W (hSat.1 rfl) (hSat.2.2.2.2.2 rfl) hk)
      "oom_leibniz_two_forms"
      "model_fin4_self_loop_leibniz"

  -- Region 7a: OOM ∧ SP ∧ ¬Flat ∧ NI ∧ ¬Unique ∧ ¬Leibniz (1 mask: 111000) -> Nat Tower
  | ⟨true, true, true, false, false, false⟩ =>
    .infiniteOnly
      { id          := "nat_tower"
        name        := "Third Man Infinite Tower"
        summary     := "No finite universe exists; an infinite cumulative tower F₁, F₂, F₃, … over Nat satisfies OOM + SP + NI."
        hasDiffForm := false
        world       := modelNatTower
        sat         := ⟨fun _ => modelNatTower_oom,
                        fun _ => modelNatTower_sp,
                        fun _ => modelNatTower_ni,
                        fun h => Bool.noConfusion h,
                        fun h => Bool.noConfusion h,
                        fun h => Bool.noConfusion h⟩
        noFinite    := fun _ W hSat =>
          third_man_infinite_regress W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.1 rfl) }
      "third_man_infinite_regress"
      "model_nat_tower"

  -- Region 7b: OOM ∧ SP ∧ ¬Flat ∧ NI ∧ ¬Unique ∧ Leibniz (1 mask: 111001) -> Nat Tower + Form_Diff
  | ⟨true, true, true, false, false, true⟩ =>
    .infiniteOnly
      { id          := "nat_tower_leibniz"
        name        := "Third Man Tower + Form_Diff"
        summary     := "Infinite cumulative Largeness tower plus Form_Diff at node 2 distinguishing Sphere₁ from Sphere₂."
        hasDiffForm := true
        world       := modelNatTowerLeibniz
        sat         := ⟨fun _ => modelNatTowerLeibniz_oom,
                        fun _ => modelNatTowerLeibniz_sp,
                        fun _ => modelNatTowerLeibniz_ni,
                        fun h => Bool.noConfusion h,
                        fun h => Bool.noConfusion h,
                        fun _ => modelNatTowerLeibniz_leibniz⟩
        noFinite    := fun _ W hSat =>
          third_man_infinite_regress W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.1 rfl) }
      "third_man_infinite_regress"
      "model_nat_tower_leibniz"

  -- Region 8a: OOM ∧ SP ∧ Flat ∧ NI ∧ Unique (2 masks: 111110, 111111) -> Both Clashes
  | ⟨true, true, true, true, true, _⟩ =>
    .inconsistent
      (.bothClashes
        (fun _ W hSat =>
          aristotle_kills_self_predication W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.2.2.1 rfl))
        (fun _ W hSat =>
          parmenides_reductio W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.1 rfl) (hSat.2.2.2.1 rfl)))
      "aristotle_kills_self_predication"

  -- Region 8b: OOM ∧ SP ∧ Flat ∧ ¬(NI ∧ Unique) (6 masks) -> Aristotle Clash
  | ⟨true, true, false, _, true, _⟩ =>
    .inconsistent
      (.aristotleClash fun _ W hSat =>
        aristotle_kills_self_predication W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.2.2.1 rfl))
      "aristotle_kills_self_predication"

  | ⟨true, true, true, false, true, _⟩ =>
    .inconsistent
      (.aristotleClash fun _ W hSat =>
        aristotle_kills_self_predication W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.2.2.1 rfl))
      "aristotle_kills_self_predication"

  -- Region 9: OOM ∧ SP ∧ ¬Flat ∧ NI ∧ Unique (2 masks: 111100, 111101) -> Parmenides Reductio
  | ⟨true, true, true, true, false, _⟩ =>
    .inconsistent
      (.parmenidesReductio fun _ W hSat =>
        parmenides_reductio W (hSat.1 rfl) (hSat.2.1 rfl) (hSat.2.2.1 rfl) (hSat.2.2.2.1 rfl))
      "parmenides_reductio"

/-- Master exhaustive theorem over all 64 masks. -/
theorem all_masks_classified : ∀ k : Fin 64, Nonempty (MaskResult (Mask.ofFin64 k)) :=
  fun k => ⟨classify (Mask.ofFin64 k)⟩

def regimeTag {m : Mask} : MaskResult m → String
  | .finite ..       => "finite"
  | .infiniteOnly .. => "infinite_only"
  | .inconsistent .. => "inconsistent"

def allMasks : List Mask :=
  (List.finRange 64).map Mask.ofFin64

/-- Verified counts across all 64 masks: 52 finite, 2 infinite-only, 10 inconsistent. -/
theorem partition_counts :
    let tags := allMasks.map (fun m => regimeTag (classify m))
    (tags.filter (· == "finite")).length = 52 ∧
    (tags.filter (· == "infinite_only")).length = 2 ∧
    (tags.filter (· == "inconsistent")).length = 10 := by
  decide

end MetaphysicalCollider
