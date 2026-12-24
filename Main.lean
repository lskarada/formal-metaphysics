import MetaphysicalCollider.Core
import MetaphysicalCollider.Theorems
import MetaphysicalCollider.Models
import MetaphysicalCollider.Classify

open MetaphysicalCollider

/-! ### Minimal RFC-8259 JSON Serializer (Zero Extra Dependencies) -/

private def jsonEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c    => acc.push c

private def jStr (s : String) : String := "\"" ++ jsonEscape s ++ "\""
private def jBool (b : Bool) : String := if b then "true" else "false"
private def jNat (n : Nat) : String := toString n
private def jNull : String := "null"

private def jArr (xs : List String) : String :=
  "[" ++ String.intercalate ", " xs ++ "]"

private def jObj (fields : List (String × String)) : String :=
  "{" ++ String.intercalate ", " (fields.map fun (k, v) => jStr k ++ ": " ++ v) ++ "}"

/-! ### Source Snippet Extractor (`-- @snippet:<id>` ... `-- @end:<id>`) -/

private structure Snippet where
  id        : String
  file      : String
  startLine : Nat
  endLine   : Nat
  code      : String

private def extractSnippetsFromText (relPath : String) (content : String) : IO (List Snippet) := do
  let lines := content.splitOn "\n"
  let mut results : List Snippet := []
  let mut activeId : Option String := none
  let mut startLine : Nat := 0
  let mut buf : List String := []
  let mut lineNo : Nat := 0
  for line in lines do
    lineNo := lineNo + 1
    let trimmed := line.trimAscii.toString
    if trimmed.startsWith "-- @snippet:" then
      let sid := (trimmed.drop 12).trimAscii.toString
      if activeId.isSome then
        throw <| IO.userError s!"Nested @snippet:{sid} inside {relPath}:{lineNo}"
      activeId := some sid
      startLine := lineNo + 1
      buf := []
    else if trimmed.startsWith "-- @end:" then
      let eid := (trimmed.drop 8).trimAscii.toString
      match activeId with
      | none => throw <| IO.userError s!"Unmatched @end:{eid} at {relPath}:{lineNo}"
      | some sid =>
        if sid != eid then
          throw <| IO.userError s!"Mismatched @end:{eid} (expected {sid}) at {relPath}:{lineNo}"
        results := results ++ [{
          id        := sid
          file      := relPath
          startLine := startLine
          endLine   := lineNo - 1
          code      := String.intercalate "\n" buf
        }]
        activeId := none
        buf := []
    else
      if activeId.isSome then
        buf := buf ++ [line]
  if let some sid := activeId then
    throw <| IO.userError s!"Unclosed @snippet:{sid} in {relPath}"
  return results

private def loadAllSnippets : IO (List Snippet) := do
  let files := [
    "MetaphysicalCollider/Core.lean",
    "MetaphysicalCollider/Theorems.lean",
    "MetaphysicalCollider/Models.lean"
  ]
  let mut all : List Snippet := []
  for f in files do
    let text ← IO.FS.readFile f
    let snips ← extractSnippetsFromText f text
    all := all ++ snips
  return all

private def snippetToJson (s : Snippet) : String :=
  jObj [
    ("id",        jStr s.id),
    ("file",      jStr s.file),
    ("startLine", jNat s.startLine),
    ("endLine",   jNat s.endLine),
    ("code",      jStr s.code)
  ]

/-! ### Axiom, Theorem & Preset Metadata -/

private def axiomsJson : String :=
  jArr [
    jObj [
      ("bit", jNat 0), ("key", jStr "oom"), ("short", jStr "OOM"),
      ("name", jStr "Plato: One-over-Many"),
      ("thinker", jStr "Plato"),
      ("citation", jStr "Parmenides 132a1–b2"),
      ("gloss", jStr "Any 2+ distinct Large entities participate in some Form that encodes Largeness."),
      ("formal", jStr "∀ xs, xs.Nodup → xs.length ≥ 2 → (∀ x ∈ xs, Large x) → ∃ f, EncodesLarge f ∧ ∀ x ∈ xs, Part x f")
    ],
    jObj [
      ("bit", jNat 1), ("key", jStr "sp"), ("short", jStr "SP"),
      ("name", jStr "Plato: Self-Predication"),
      ("thinker", jStr "Plato"),
      ("citation", jStr "Parmenides 132a6–b2 (OFF: Meinwald 1991; Pelletier & Zalta 2000)"),
      ("gloss", jStr "Every Form of Largeness exemplifies Large. Turning this OFF keeps encoding (pros heauto) while dropping exemplifying (pros ta alla)."),
      ("formal", jStr "∀ f, EncodesLarge f → Large f")
    ],
    jObj [
      ("bit", jNat 2), ("key", jStr "ni"), ("short", jStr "NI"),
      ("name", jStr "Plato: Non-Self-Explanation"),
      ("thinker", jStr "Plato"),
      ("citation", jStr "Parmenides 132a6–b2 (cf. Vlastos 1954/1969; Cohen 1971)"),
      ("gloss", jStr "No entity participates in itself (repaired Non-Identity / Non-Self-Explanation)."),
      ("formal", jStr "∀ x, ¬ Part x x")
    ],
    jObj [
      ("bit", jNat 3), ("key", jStr "unique"), ("short", jStr "Unique"),
      ("name", jStr "Plato: Unique Form"),
      ("thinker", jStr "Plato"),
      ("citation", jStr "Parmenides 132a / Republic X 597c"),
      ("gloss", jStr "There is at most one Form of Largeness."),
      ("formal", jStr "∀ f g, EncodesLarge f → EncodesLarge g → f = g")
    ],
    jObj [
      ("bit", jNat 4), ("key", jStr "flat"), ("short", jStr "Flatness"),
      ("name", jStr "Aristotle: Type Flatness"),
      ("thinker", jStr "Aristotle"),
      ("citation", jStr "Metaphysics Z.13 1038b34–1039a3 (cf. SE 22 178b36)"),
      ("gloss", jStr "Two-level flatness: Forms are not tode ti particulars that participate in higher Forms."),
      ("formal", jStr "∀ x f, Part x f → ¬ Form x")
    ],
    jObj [
      ("bit", jNat 5), ("key", jStr "leibniz"), ("short", jStr "Leibniz"),
      ("name", jStr "Leibniz: Form-Grounded PII"),
      ("thinker", jStr "Leibniz"),
      ("citation", jStr "Monadology §9 / Clarke IV §4 (Form-grounded property realism)"),
      ("gloss", jStr "Assuming all differences among Large concrete particulars are Form-mediated, indiscernibles are identical."),
      ("formal", jStr "∀ x y, ¬Form x → ¬Form y → (Large x ↔ Large y) → (∀ f, Part x f ↔ Part y f) → x = y")
    ]
  ]

private def theoremsJson : String :=
  jArr [
    jObj [
      ("id", jStr "third_man_infinite_regress"),
      ("title", jStr "Third Man Regress"),
      ("kind", jStr "infinite"),
      ("requires", jArr [jStr "oom", jStr "sp", jStr "ni"]),
      ("snippetId", jStr "third_man_infinite_regress"),
      ("summary", jStr "OOM + SP + NI generate a strictly larger Large set at every step, ruling out every finite universe Fin n."),
      ("plainProof", jStr "Start with the two concrete Large spheres [a, b]. OOM yields a Form F₁ of Largeness; SP makes F₁ itself Large; NI forces F₁ ∉ [a, b]. Repeating on F₁ :: xs constructs an arbitrarily long duplicate-free list of Large objects, impossible in any Fin n by pigeonhole.")
    ],
    jObj [
      ("id", jStr "parmenides_reductio"),
      ("title", jStr "Parmenides Reductio"),
      ("kind", jStr "inconsistent"),
      ("requires", jArr [jStr "oom", jStr "sp", jStr "ni", jStr "unique"]),
      ("snippetId", jStr "parmenides_reductio"),
      ("summary", jStr "Adding Unique to OOM + SP + NI collapses even infinite worlds into an outright contradiction (∅)."),
      ("plainProof", jStr "OOM on [a, b] yields a Form F₁; SP makes F₁ Large, so OOM on [a, F₁] yields a Form F₂ with Part F₁ F₂. Uniqueness forces F₁ = F₂, yielding Part F₁ F₁ — contradicting Non-Identity.")
    ],
    jObj [
      ("id", jStr "aristotle_kills_self_predication"),
      ("title", jStr "Aristotle Clash"),
      ("kind", jStr "inconsistent"),
      ("requires", jArr [jStr "oom", jStr "sp", jStr "flat"]),
      ("snippetId", jStr "aristotle_kills_self_predication"),
      ("summary", jStr "Aristotle's Flatness destroys OOM + SP directly (∅) without needing Non-Identity or Uniqueness."),
      ("plainProof", jStr "OOM on [a, b] yields a Form F₁; SP makes F₁ Large; OOM on [a, F₁] yields a Form F₂ such that Part F₁ F₂. Since F₁ is a Form, a Form now participates in a Form — directly violating Aristotle's Flatness.")
    ],
    jObj [
      ("id", jStr "oom_leibniz_two_forms"),
      ("title", jStr "Two-Form Floor (≥ 4)"),
      ("kind", jStr "structural"),
      ("requires", jArr [jStr "oom", jStr "leibniz"]),
      ("snippetId", jStr "oom_leibniz_two_forms"),
      ("summary", jStr "OOM + Leibniz force at least two distinct Forms (shared vs. differentiating), pushing minimal universe size to Fin 4."),
      ("plainProof", jStr "OOM gives a Form F covering both concrete spheres a and b. Because a ≠ b and both are Large, Leibniz forbids them from sharing all participations, forcing a Form G where Part a G ↔ Part b G fails. Thus G ≠ F, giving 4 distinct entities.")
    ],
    jObj [
      ("id", jStr "plato_leibniz_pluralism"),
      ("title", jStr "Qualitative Form Pluralism"),
      ("kind", jStr "structural"),
      ("requires", jArr [jStr "oom", jStr "unique", jStr "leibniz"]),
      ("snippetId", jStr "plato_leibniz_pluralism"),
      ("summary", jStr "OOM + Unique + Leibniz force a Form that does NOT encode Largeness — a single-kind Platonic world cannot satisfy Leibniz."),
      ("plainProof", jStr "By OOM + Leibniz there is a Form F encoding Largeness and a distinct differentiating Form G ≠ F. If G also encoded Largeness, Uniqueness would force F = G. Therefore G must be a Form of some other property (¬ EncodesLarge G).")
    ]
  ]

private def lowerBoundExplanationsJson : String :=
  jObj [
    ("two_particulars_min_2", jObj [
      ("title", jStr "Ambient Baseline (≥ 2)"),
      ("snippetId", jStr "two_particulars_min_2"),
      ("explanation", jStr "Every world assumes at least two distinct concrete Large particulars (Parmenides 132a), so no universe of size 0 or 1 exists.")
    ]),
    ("oom_forces_form", jObj [
      ("title", jStr "One-over-Many Floor (≥ 3)"),
      ("snippetId", jStr "oom_forces_form"),
      ("explanation", jStr "OOM applied to the two concrete Large spheres forces at least one Form of Largeness, distinct from both concrete spheres (size ≥ 3).")
    ]),
    ("leibniz_forces_forms", jObj [
      ("title", jStr "Leibniz Differentiator Floor (≥ 3)"),
      ("snippetId", jStr "leibniz_forces_forms"),
      ("explanation", jStr "Because both concrete spheres are Large, Leibniz's Identity of Indiscernibles forces at least one Form in which one participates and the other does not (size ≥ 3).")
    ]),
    ("oom_leibniz_two_forms", jObj [
      ("title", jStr "OOM + Leibniz Floor (≥ 4)"),
      ("snippetId", jStr "oom_leibniz_two_forms"),
      ("explanation", jStr "OOM forces a shared Form of Largeness while Leibniz forces a second Form that distinguishes the two spheres — requiring at least 4 entities.")
    ]),
    ("third_man_infinite_regress", jObj [
      ("title", jStr "No Finite Universe Exists"),
      ("snippetId", jStr "third_man_infinite_regress"),
      ("explanation", jStr "OOM + SP + NI generate an unbounded chain of distinct Large Forms; by pigeonhole no Fin n model exists.")
    ])
  ]

private def presetsJson : String :=
  jArr [
    jObj [
      ("id", jStr "max_black"), ("label", jStr "Max Black Twins"), ("mask", jStr "000000"),
      ("tagline", jStr "Fin 2 — two indiscernible concrete spheres, zero Forms")
    ],
    jObj [
      ("id", jStr "zalta_rescue"), ("label", jStr "Zalta's Rescue"), ("mask", jStr "101110"),
      ("tagline", jStr "Fin 3 — consistent finite Platonism via Encoding ≠ Exemplifying")
    ],
    jObj [
      ("id", jStr "plato_leibniz"), ("label", jStr "Plato + Leibniz"), ("mask", jStr "101111"),
      ("tagline", jStr "Fin 4 — Leibniz forces a second non-Largeness Form into existence")
    ],
    jObj [
      ("id", jStr "self_loop"), ("label", jStr "Self-Part Loop"), ("mask", jStr "110100"),
      ("tagline", jStr "Fin 3 — dropping NI lets Form_Large halt the regress by self-participation")
    ],
    jObj [
      ("id", jStr "third_man"), ("label", jStr "Third Man Regress"), ("mask", jStr "111000"),
      ("tagline", jStr "∞ — finite worlds vanish; cumulative infinite tower over Nat")
    ],
    jObj [
      ("id", jStr "parmenides_reductio"), ("label", jStr "Parmenides Reductio"), ("mask", jStr "111100"),
      ("tagline", jStr "∅ — adding Uniqueness destroys even infinite universes")
    ],
    jObj [
      ("id", jStr "aristotle_clash"), ("label", jStr "Aristotle Clash"), ("mask", jStr "110010"),
      ("tagline", jStr "∅ — Flatness kills OOM + SP directly without NI or Uniqueness")
    ]
  ]

/-! ### MaskResult Serialization Directly from Kernel-Verified Classifier -/

private def finiteWitnessToJson {n : Nat} (fw : FiniteWorld n) : String :=
  let idxs := List.finRange n
  let nodes := idxs.map fun i =>
    jObj [
      ("id",           jNat i.val),
      ("label",        jStr (fw.labels i)),
      ("slot",         jStr (fw.slots i)),
      ("form",         jBool (fw.form i)),
      ("large",        jBool (fw.large i)),
      ("encodesLarge", jBool (fw.encodesLarge i))
    ]
  let edges := idxs.foldl (init := []) fun acc x =>
    idxs.foldl (init := acc) fun acc2 f =>
      if fw.part x f then
        acc2 ++ [jObj [
          ("from",     jNat x.val),
          ("to",       jNat f.val),
          ("selfLoop", jBool (x.val == f.val))
        ]]
      else acc2
  jObj [
    ("kind",    jStr "finite"),
    ("id",      jStr fw.id),
    ("name",    jStr fw.name),
    ("summary", jStr fw.summary),
    ("size",    jNat n),
    ("nodes",   jArr nodes),
    ("edges",   jArr edges)
  ]

private def infiniteWitnessToJson {m : Mask} (iw : InfiniteWitness m) : String :=
  -- Concrete preview of the verified Nat tower (Sphere₁, Sphere₂, optional Form_Diff, F₁, F₂, F₃)
  -- with cumulative participation edges x < f over Large nodes, matching the Lean definition verbatim.
  let previewNodes : List String :=
    if iw.hasDiffForm then
      [ jObj [("id", jNat 0), ("label", jStr "Sphere₁"),   ("slot", jStr "sphere1"),   ("form", jBool false), ("large", jBool true),  ("encodesLarge", jBool false)],
        jObj [("id", jNat 1), ("label", jStr "Sphere₂"),   ("slot", jStr "sphere2"),   ("form", jBool false), ("large", jBool true),  ("encodesLarge", jBool false)],
        jObj [("id", jNat 2), ("label", jStr "Form_Diff"), ("slot", jStr "form_diff"), ("form", jBool true),  ("large", jBool false), ("encodesLarge", jBool false)],
        jObj [("id", jNat 3), ("label", jStr "F₁"),        ("slot", jStr "tower1"),    ("form", jBool true),  ("large", jBool true),  ("encodesLarge", jBool true)],
        jObj [("id", jNat 4), ("label", jStr "F₂"),        ("slot", jStr "tower2"),    ("form", jBool true),  ("large", jBool true),  ("encodesLarge", jBool true)],
        jObj [("id", jNat 5), ("label", jStr "F₃"),        ("slot", jStr "tower3"),    ("form", jBool true),  ("large", jBool true),  ("encodesLarge", jBool true)] ]
    else
      [ jObj [("id", jNat 0), ("label", jStr "Sphere₁"), ("slot", jStr "sphere1"), ("form", jBool false), ("large", jBool true), ("encodesLarge", jBool false)],
        jObj [("id", jNat 1), ("label", jStr "Sphere₂"), ("slot", jStr "sphere2"), ("form", jBool false), ("large", jBool true), ("encodesLarge", jBool false)],
        jObj [("id", jNat 2), ("label", jStr "F₁"),      ("slot", jStr "tower1"),  ("form", jBool true),  ("large", jBool true), ("encodesLarge", jBool true)],
        jObj [("id", jNat 3), ("label", jStr "F₂"),      ("slot", jStr "tower2"),  ("form", jBool true),  ("large", jBool true), ("encodesLarge", jBool true)],
        jObj [("id", jNat 4), ("label", jStr "F₃"),      ("slot", jStr "tower3"),  ("form", jBool true),  ("large", jBool true), ("encodesLarge", jBool true)] ]
  let previewEdges : List String :=
    if iw.hasDiffForm then
      let pairs : List (Nat × Nat × Bool) := [
        (0, 2, false), -- Sphere₁ -> Form_Diff
        (0, 3, false), (1, 3, false),
        (0, 4, true),  (1, 4, true),  (3, 4, false),
        (0, 5, true),  (1, 5, true),  (3, 5, true),  (4, 5, false)
      ]
      pairs.map fun (a, b, cum) =>
        jObj [("from", jNat a), ("to", jNat b), ("selfLoop", jBool false), ("cumulative", jBool cum)]
    else
      let pairs : List (Nat × Nat × Bool) := [
        (0, 2, false), (1, 2, false),
        (0, 3, true),  (1, 3, true),  (2, 3, false),
        (0, 4, true),  (1, 4, true),  (2, 4, true),  (3, 4, false)
      ]
      pairs.map fun (a, b, cum) =>
        jObj [("from", jNat a), ("to", jNat b), ("selfLoop", jBool false), ("cumulative", jBool cum)]
  jObj [
    ("kind",        jStr "infinite"),
    ("id",          jStr iw.id),
    ("name",        jStr iw.name),
    ("summary",     jStr iw.summary),
    ("hasDiffForm", jBool iw.hasDiffForm),
    ("rule",        jStr (if iw.hasDiffForm then "Part x f ↔ (f = 2 ∧ x = 0) ∨ (f ≥ 3 ∧ x ≠ 2 ∧ x < f)" else "Part x f ↔ f ≥ 2 ∧ x < f")),
    ("nodes",       jArr previewNodes),
    ("edges",       jArr previewEdges)
  ]

private def activeTheoremsFor (m : Mask) : List String :=
  let t1 := if m.oom && m.sp && m.ni then ["third_man_infinite_regress"] else []
  let t2 := if m.oom && m.sp && m.ni && m.unique then ["parmenides_reductio"] else []
  let t3 := if m.oom && m.sp && m.flat then ["aristotle_kills_self_predication"] else []
  let t4 := if m.oom && m.leibniz then ["oom_leibniz_two_forms"] else []
  let t5 := if m.oom && m.unique && m.leibniz then ["plato_leibniz_pluralism"] else []
  t1 ++ t2 ++ t3 ++ t4 ++ t5

private def maskEntryToJson (m : Mask) (snipIds : List String) : IO String := do
  let res := classify m
  let bitStr := m.toBitString
  let active := activeTheoremsFor m
  let checkSnip (sid : String) : IO Unit := do
    if !snipIds.contains sid then
      throw <| IO.userError s!"Missing snippet '{sid}' referenced by mask {bitStr}"
  match res with
  | .finite n fw _ _ lbId witSnipId =>
    checkSnip lbId
    checkSnip witSnipId
    return jObj [
      ("mask",                jStr bitStr),
      ("index",               jNat (Mask.toFin64 m).val),
      ("bits",                jObj [
        ("oom", jBool m.oom), ("sp", jBool m.sp), ("ni", jBool m.ni),
        ("unique", jBool m.unique), ("flat", jBool m.flat), ("leibniz", jBool m.leibniz)
      ]),
      ("regime",              jStr "finite"),
      ("minSize",             jNat n),
      ("minSizeLabel",        jStr s!"Fin {n}"),
      ("activeTheorems",      jArr (active.map jStr)),
      ("unsatCores",          jArr []),
      ("lowerBoundTheoremId", jStr lbId),
      ("witnessSnippetId",    jStr witSnipId),
      ("witness",             finiteWitnessToJson fw)
    ]
  | .infiniteOnly iw lbId witSnipId =>
    checkSnip lbId
    checkSnip witSnipId
    return jObj [
      ("mask",                jStr bitStr),
      ("index",               jNat (Mask.toFin64 m).val),
      ("bits",                jObj [
        ("oom", jBool m.oom), ("sp", jBool m.sp), ("ni", jBool m.ni),
        ("unique", jBool m.unique), ("flat", jBool m.flat), ("leibniz", jBool m.leibniz)
      ]),
      ("regime",              jStr "infinite_only"),
      ("minSize",             jNull),
      ("minSizeLabel",        jStr "∞ (Nat)"),
      ("activeTheorems",      jArr (active.map jStr)),
      ("unsatCores",          jArr []),
      ("lowerBoundTheoremId", jStr lbId),
      ("witnessSnippetId",    jStr witSnipId),
      ("witness",             infiniteWitnessToJson iw)
    ]
  | .inconsistent reason primaryId =>
    checkSnip primaryId
    let unsatCores : List String := match reason with
      | .aristotleClash _ =>
        [jObj [
          ("theoremId", jStr "aristotle_kills_self_predication"),
          ("label", jStr "Aristotle Clash"),
          ("axioms", jArr [jStr "oom", jStr "sp", jStr "flat"])
        ]]
      | .parmenidesReductio _ =>
        [jObj [
          ("theoremId", jStr "parmenides_reductio"),
          ("label", jStr "Parmenides Reductio"),
          ("axioms", jArr [jStr "oom", jStr "sp", jStr "ni", jStr "unique"])
        ]]
      | .bothClashes _ _ =>
        [jObj [
          ("theoremId", jStr "aristotle_kills_self_predication"),
          ("label", jStr "Aristotle Clash"),
          ("axioms", jArr [jStr "oom", jStr "sp", jStr "flat"])
        ],
        jObj [
          ("theoremId", jStr "parmenides_reductio"),
          ("label", jStr "Parmenides Reductio"),
          ("axioms", jArr [jStr "oom", jStr "sp", jStr "ni", jStr "unique"])
        ]]
    return jObj [
      ("mask",                jStr bitStr),
      ("index",               jNat (Mask.toFin64 m).val),
      ("bits",                jObj [
        ("oom", jBool m.oom), ("sp", jBool m.sp), ("ni", jBool m.ni),
        ("unique", jBool m.unique), ("flat", jBool m.flat), ("leibniz", jBool m.leibniz)
      ]),
      ("regime",              jStr "inconsistent"),
      ("minSize",             jNull),
      ("minSizeLabel",        jStr "∅ (None)"),
      ("activeTheorems",      jArr (active.map jStr)),
      ("unsatCores",          jArr unsatCores),
      ("lowerBoundTheoremId", jStr primaryId),
      ("witnessSnippetId",    jNull),
      ("witness",             jNull)
    ]

def main : IO Unit := do
  let snippets ← loadAllSnippets
  let snipIds := snippets.map (·.id)
  let mut universePairs : List (String × String) := []
  for m in allMasks do
    let entryJson ← maskEntryToJson m snipIds
    universePairs := universePairs ++ [(m.toBitString, entryJson)]
  let snippetsObj := jObj (snippets.map fun s => (s.id, snippetToJson s))
  let rootJson := jObj [
    ("meta", jObj [
      ("arena",       jStr "Arena 1 — Plato's 6-Axiom Collider"),
      ("leanVersion", jStr "v4.36.0"),
      ("totalMasks",  jNat 64),
      ("counts",      jObj [("finite", jNat 52), ("infinite_only", jNat 2), ("inconsistent", jNat 10)])
    ]),
    ("axioms",       axiomsJson),
    ("theorems",     theoremsJson),
    ("lowerBounds",  lowerBoundExplanationsJson),
    ("presets",      presetsJson),
    ("snippets",     snippetsObj),
    ("universes",    jObj universePairs)
  ]
  IO.FS.writeFile "web/universes.json" (rootJson ++ "\n")
  IO.FS.writeFile "web/universes.js" ("// Auto-generated by `lake exe export-data` from kernel-verified Lean 4 proofs.\nwindow.COLLIDER_DATA = " ++ rootJson ++ ";\n")
  IO.println s!"Exported {universePairs.length} verified universes and {snippets.length} verbatim Lean 4 snippets to web/universes.json and web/universes.js."
