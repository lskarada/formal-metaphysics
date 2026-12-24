import MetaphysicalCollider.Core

namespace MetaphysicalCollider

/-! ### Self-contained finite pigeonhole helper (zero Mathlib) -/

private def removeFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: removeFirst a xs

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (hne : b ≠ a) (h : b ∈ l) : b ∈ removeFirst a l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [removeFirst]
    split
    · rename_i hxa
      cases h with
      | head => exact absurd hxa hne
      | tail _ hxs => exact hxs
    · cases h with
      | head => exact List.Mem.head _
      | tail _ hxs => exact List.Mem.tail _ (ih hxs)

private theorem length_removeFirst_add_one {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : (removeFirst a l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [removeFirst]
    split
    · rfl
    · rename_i hxa
      cases h with
      | head => exact absurd rfl hxa
      | tail _ hxs => simp [ih hxs]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    have hsub' : ∀ x ∈ t, x ∈ removeFirst a l₂ := fun x hx =>
      mem_removeFirst_of_ne (fun hxa => hnd.1 (hxa ▸ hx)) (hsub x (List.Mem.tail _ hx))
    have ih := nodup_length_le_of_subset t (removeFirst a l₂) hnd.2 hsub'
    have hlen := length_removeFirst_add_one ha
    simp only [List.length_cons]
    omega

theorem no_nodup_fin_gt {n : Nat} {xs : List (Fin n)} (hnd : xs.Nodup) (hlen : xs.length > n) :
    False := by
  have hsub : ∀ x ∈ xs, x ∈ List.finRange n := fun x _ => List.mem_finRange x
  have hle := nodup_length_le_of_subset xs (List.finRange n) hnd hsub
  rw [List.length_finRange] at hle
  omega

/-! ### Core Multi-Axiom Theorems & Tight Lower Bounds -/

-- @snippet:two_particulars_min_2
/-- Ambient lower bound: `two_large_particulars` forbids any universe of size `< 2`. -/
theorem two_particulars_min_2 {n : Nat} (W : PlatoWorld (Fin n)) (hn : n < 2) : False := by
  rcases W.two_large_particulars with ⟨a, b, hab, _, _, _, _⟩
  have hnd : ([a, b] : List (Fin n)).Nodup := by simp [List.nodup_cons, hab]
  exact no_nodup_fin_gt hnd (by simp; omega)
-- @end:two_particulars_min_2

-- @snippet:aristotle_implies_ni
/-- Aristotle's Flatness implies Plato's Non-Identity: since participation targets Forms,
    no entity can participate in itself without a Form participating in a Form. -/
theorem aristotle_implies_ni {U : Type} (W : PlatoWorld U) (hFlat : AristotleFlat W) : NI W :=
  fun x hxx => hFlat x x hxx (W.part_to_form x x hxx)
-- @end:aristotle_implies_ni

-- @snippet:third_man_infinite_regress
/-- Inductive Third Man generator: under `OOM + SP + NI`, for every `k : Nat` there exist
    at least `k + 2` pairwise distinct `Large` entities. -/
theorem third_man_chain {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hSP : SP W) (hNI : NI W) :
    ∀ k : Nat, ∃ xs : List U, xs.Nodup ∧ xs.length = k + 2 ∧ ∀ x ∈ xs, W.Large x
  | 0 => by
    rcases W.two_large_particulars with ⟨a, b, hab, _, _, hLa, hLb⟩
    refine ⟨[a, b], by simp [List.nodup_cons, hab], rfl, ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  | k + 1 => by
    rcases third_man_chain W hOOM hSP hNI k with ⟨xs, hnd, hlen, hL⟩
    rcases hOOM xs hnd (by omega) hL with ⟨f, hEnc, hPart⟩
    have hfnot : f ∉ xs := fun hfmem => hNI f (hPart f hfmem)
    refine ⟨f :: xs, (List.nodup_cons.mpr ⟨hfnot, hnd⟩), by simp [hlen], ?_⟩
    intro x hx
    cases hx with
    | head => exact hSP f hEnc
    | tail _ hxt => exact hL x hxt

/-- Theorem 1 (Third Man Regress): `OOM + SP + NI` rules out every finite universe `Fin n`. -/
theorem third_man_infinite_regress {n : Nat} (W : PlatoWorld (Fin n))
    (hOOM : OOM W) (hSP : SP W) (hNI : NI W) : False := by
  rcases third_man_chain W hOOM hSP hNI n with ⟨xs, hnd, hlen, _⟩
  exact no_nodup_fin_gt hnd (by omega)
-- @end:third_man_infinite_regress

-- @snippet:parmenides_reductio
/-- Theorem 2 (Parmenides Reductio): `OOM + SP + NI + Unique` is inconsistent in EVERY
    universe (finite or infinite). -/
theorem parmenides_reductio {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hSP : SP W) (hNI : NI W) (hUniq : Unique W) : False := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, _, hLa, hLb⟩
  have hnd1 : ([a, b] : List U).Nodup := by simp [List.nodup_cons, hab]
  have hL1 : ∀ x ∈ ([a, b] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, b] hnd1 (Nat.le_refl 2) hL1 with ⟨f₁, hEnc1, hPart1⟩
  have haf1 : a ≠ f₁ := fun h => hFa (h ▸ W.encodes_form f₁ hEnc1)
  have hnd2 : ([a, f₁] : List U).Nodup := by simp [List.nodup_cons, haf1]
  have hL2 : ∀ x ∈ ([a, f₁] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact hLa
    · exact hSP _ hEnc1
  rcases hOOM [a, f₁] hnd2 (Nat.le_refl 2) hL2 with ⟨f₂, hEnc2, hPart2⟩
  have heq : f₁ = f₂ := hUniq f₁ f₂ hEnc1 hEnc2
  have hf1_in : f₁ ∈ ([a, f₁] : List U) := List.Mem.tail _ (List.Mem.head _)
  exact hNI f₁ (heq ▸ hPart2 f₁ hf1_in)
-- @end:parmenides_reductio

-- @snippet:aristotle_kills_self_predication
/-- Theorem 3 (Aristotle Clash): `OOM + SP + AristotleFlat` is outright inconsistent
    without needing either `NI` or `Unique`. -/
theorem aristotle_kills_self_predication {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hSP : SP W) (hFlat : AristotleFlat W) : False := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, _, hLa, hLb⟩
  have hnd1 : ([a, b] : List U).Nodup := by simp [List.nodup_cons, hab]
  have hL1 : ∀ x ∈ ([a, b] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, b] hnd1 (Nat.le_refl 2) hL1 with ⟨f₁, hEnc1, _⟩
  have hFf1 : W.Form f₁ := W.encodes_form f₁ hEnc1
  have haf1 : a ≠ f₁ := fun h => hFa (h ▸ hFf1)
  have hnd2 : ([a, f₁] : List U).Nodup := by simp [List.nodup_cons, haf1]
  have hL2 : ∀ x ∈ ([a, f₁] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact hLa
    · exact hSP _ hEnc1
  rcases hOOM [a, f₁] hnd2 (Nat.le_refl 2) hL2 with ⟨f₂, _, hPart2⟩
  have hf1_in : f₁ ∈ ([a, f₁] : List U) := List.Mem.tail _ (List.Mem.head _)
  exact hFlat f₁ f₂ (hPart2 f₁ hf1_in) hFf1
-- @end:aristotle_kills_self_predication

-- @snippet:oom_forces_form
/-- `OOM` alone forces at least one Form of Largeness, so every finite model has size `≥ 3`. -/
theorem oom_forces_form {U : Type} (W : PlatoWorld U) (hOOM : OOM W) :
    ∃ f, W.EncodesLarge f ∧ W.Form f := by
  rcases W.two_large_particulars with ⟨a, b, hab, _, _, hLa, hLb⟩
  have hnd : ([a, b] : List U).Nodup := by simp [List.nodup_cons, hab]
  have hL : ∀ x ∈ ([a, b] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, b] hnd (Nat.le_refl 2) hL with ⟨f, hEnc, _⟩
  exact ⟨f, hEnc, W.encodes_form f hEnc⟩

theorem oom_min_size_ge_3 {n : Nat} (W : PlatoWorld (Fin n)) (hOOM : OOM W) (hn : n < 3) :
    False := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, hFb, _, _⟩
  rcases oom_forces_form W hOOM with ⟨f, _, hFf⟩
  have hfa : f ≠ a := fun h => hFa (h ▸ hFf)
  have hfb : f ≠ b := fun h => hFb (h ▸ hFf)
  have hnd : ([f, a, b] : List (Fin n)).Nodup := by simp [List.nodup_cons, hfa, hfb, hab]
  exact no_nodup_fin_gt hnd (by simp; omega)
-- @end:oom_forces_form

-- @snippet:leibniz_forces_forms
/-- Under `Leibniz`, two distinct concrete `Large` particulars cannot share all Form
    participations, forcing a differentiating Form `g` and minimal universe size `≥ 3`. -/
theorem leibniz_differentiating_form {U : Type} (W : PlatoWorld U)
    (hLeib : Leibniz W) {a b : U}
    (hab : a ≠ b) (hFa : ¬ W.Form a) (hFb : ¬ W.Form b)
    (hLa : W.Large a) (hLb : W.Large b) :
    ∃ g, W.Form g ∧ ¬ (W.Part a g ↔ W.Part b g) := by
  have hNotAll : ¬ ∀ g, W.Part a g ↔ W.Part b g := fun hall =>
    hab (hLeib a b hFa hFb ⟨fun _ => hLb, fun _ => hLa⟩ hall)
  have hEx : ∃ g, ¬ (W.Part a g ↔ W.Part b g) :=
    Classical.byContradiction fun hne =>
      hNotAll fun g => Classical.byContradiction fun hng => hne ⟨g, hng⟩
  rcases hEx with ⟨g, hdiff⟩
  have hFg : W.Form g :=
    Classical.byContradiction fun hNotFg =>
      hdiff ⟨fun hpa => absurd (W.part_to_form a g hpa) hNotFg,
             fun hpb => absurd (W.part_to_form b g hpb) hNotFg⟩
  exact ⟨g, hFg, hdiff⟩

theorem leibniz_forces_forms {U : Type} (W : PlatoWorld U) (hLeib : Leibniz W) :
    ∃ g, W.Form g := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, hFb, hLa, hLb⟩
  rcases leibniz_differentiating_form W hLeib hab hFa hFb hLa hLb with ⟨g, hFg, _⟩
  exact ⟨g, hFg⟩

theorem leibniz_min_size_ge_3 {n : Nat} (W : PlatoWorld (Fin n)) (hLeib : Leibniz W)
    (hn : n < 3) : False := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, hFb, _, _⟩
  rcases leibniz_forces_forms W hLeib with ⟨g, hFg⟩
  have hga : g ≠ a := fun h => hFa (h ▸ hFg)
  have hgb : g ≠ b := fun h => hFb (h ▸ hFg)
  have hnd : ([g, a, b] : List (Fin n)).Nodup := by simp [List.nodup_cons, hga, hgb, hab]
  exact no_nodup_fin_gt hnd (by simp; omega)
-- @end:leibniz_forces_forms

-- @snippet:oom_leibniz_two_forms
/-- Theorem 4 (Two-Form Floor): `OOM + Leibniz` forces at least two distinct Forms — one
    shared by both concrete particulars (`OOM`), and a second differentiating them (`Leibniz`) —
    ruling out every finite universe of size `< 4`. -/
theorem oom_leibniz_two_forms {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hLeib : Leibniz W) :
    ∃ f g, W.EncodesLarge f ∧ W.Form f ∧ W.Form g ∧ f ≠ g := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, hFb, hLa, hLb⟩
  have hnd : ([a, b] : List U).Nodup := by simp [List.nodup_cons, hab]
  have hL : ∀ x ∈ ([a, b] : List U), W.Large x := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  rcases hOOM [a, b] hnd (Nat.le_refl 2) hL with ⟨f, hEnc, hPart⟩
  rcases leibniz_differentiating_form W hLeib hab hFa hFb hLa hLb with ⟨g, hFg, hdiff⟩
  have hfg : f ≠ g := fun heq => by
    subst heq
    have hpa : W.Part a f := hPart a (List.Mem.head _)
    have hpb : W.Part b f := hPart b (List.Mem.tail _ (List.Mem.head _))
    exact hdiff ⟨fun _ => hpb, fun _ => hpa⟩
  exact ⟨f, g, hEnc, W.encodes_form f hEnc, hFg, hfg⟩

theorem oom_leibniz_min_size_ge_4 {n : Nat} (W : PlatoWorld (Fin n))
    (hOOM : OOM W) (hLeib : Leibniz W) (hn : n < 4) : False := by
  rcases W.two_large_particulars with ⟨a, b, hab, hFa, hFb, _, _⟩
  rcases oom_leibniz_two_forms W hOOM hLeib with ⟨f, g, _, hFf, hFg, hfg⟩
  have hfa : f ≠ a := fun h => hFa (h ▸ hFf)
  have hfb : f ≠ b := fun h => hFb (h ▸ hFf)
  have hga : g ≠ a := fun h => hFa (h ▸ hFg)
  have hgb : g ≠ b := fun h => hFb (h ▸ hFg)
  have hnd : ([f, g, a, b] : List (Fin n)).Nodup := by
    simp [List.nodup_cons, hfg, hfa, hfb, hga, hgb, hab]
  exact no_nodup_fin_gt hnd (by simp; omega)
-- @end:oom_leibniz_two_forms

-- @snippet:plato_leibniz_pluralism
/-- Theorem 5 (Qualitative Form Pluralism): `OOM + Unique + Leibniz` forces a Form that
    does NOT encode Largeness (`¬ W.EncodesLarge g`) — no single-kind Platonic world can
    satisfy Leibniz's Identity of Indiscernibles. -/
theorem plato_leibniz_pluralism {U : Type} (W : PlatoWorld U)
    (hOOM : OOM W) (hUniq : Unique W) (hLeib : Leibniz W) :
    ∃ g, W.Form g ∧ ¬ W.EncodesLarge g := by
  rcases oom_leibniz_two_forms W hOOM hLeib with ⟨f, g, hEncf, _, hFg, hfg⟩
  refine ⟨g, hFg, fun hEncg => hfg (hUniq f g hEncf hEncg)⟩
-- @end:plato_leibniz_pluralism

end MetaphysicalCollider
