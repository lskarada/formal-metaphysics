(() => {
  "use strict";

  const DATA = window.COLLIDER_DATA;
  if (!DATA) {
    document.body.innerHTML =
      '<div style="padding:32px;font-family:sans-serif">Missing <code>web/universes.js</code>. Run <code>lake build &amp;&amp; ./.lake/build/bin/export-data</code> first.</div>';
    return;
  }

  const AXIOM_KEYS = DATA.axioms.map((a) => a.key);
  const AXIOM_BY_KEY = Object.fromEntries(DATA.axioms.map((a) => [a.key, a]));
  const THEOREM_BY_ID = Object.fromEntries(DATA.theorems.map((t) => [t.id, t]));

  const SLOT_COORDS = {
    sphere1:    { x: 96,  y: 154, r: 28 },
    sphere2:    { x: 96,  y: 254, r: 28 },
    form_diff:  { x: 116, y: 56,  r: 28 },
    form_large: { x: 370, y: 204, r: 32 },
    tower1:     { x: 282, y: 204, r: 28 },
    tower2:     { x: 432, y: 204, r: 28 },
    tower3:     { x: 582, y: 204, r: 28 },
    tower_inf:  { x: 662, y: 204, r: 22 }
  };

  // Default starting state: Zalta's Rescue (Fin 3) so visitors immediately see a clean finite model
  // and can flip Leibniz (Fin 4) or Self-Predication (Infinite / Contradiction) in one click.
  let state = {
    oom: true,
    sp: false,
    ni: true,
    unique: true,
    flat: true,
    leibniz: false
  };

  let activeDrawerTabs = [];
  let activeDrawerIndex = 0;

  // DOM refs
  const elPresetList = document.getElementById("preset-list");
  const elPresetTagline = document.getElementById("preset-tagline");
  const elAxiomList = document.getElementById("axiom-list");
  const elHeaderMask = document.getElementById("header-mask");
  const elCopyLinkBtn = document.getElementById("btn-copy-link");
  const elCopyLinkLabel = document.getElementById("copy-link-label");
  const elResetBtn = document.getElementById("btn-reset");
  const elBaselineBtn = document.getElementById("btn-baseline");
  const elOntologyBtn = document.getElementById("btn-ontology");

  const elRegimePanel = document.getElementById("regime-panel");
  const elRegimePill = document.getElementById("regime-pill");
  const elRegimeIndex = document.getElementById("regime-index");
  const elMinSizeValue = document.getElementById("min-size-value");
  const elRegimeSummary = document.getElementById("regime-summary");
  const elViewProofBtn = document.getElementById("btn-view-proof");
  const elViewWitnessBtn = document.getElementById("btn-view-witness");

  const elCanvasTitle = document.getElementById("canvas-title");
  const elCanvasSubtitle = document.getElementById("canvas-subtitle");
  const elSvgStage = document.getElementById("svg-stage");
  const elSvgEdges = document.getElementById("svg-edges");
  const elFormLargeTag = document.getElementById("form-large-tag");
  const elContradictionText = document.getElementById("contradiction-text");
  const elUnsatCoreList = document.getElementById("unsat-core-list");
  const elEscapeHints = document.getElementById("escape-hints");
  const elRelationRule = document.getElementById("relation-rule");
  const elCanvasNote = document.getElementById("canvas-note");

  const elTheoremGrid = document.getElementById("theorem-grid");
  const elAtlasGrid = document.getElementById("atlas-grid");

  const elDrawerBackdrop = document.getElementById("drawer-backdrop");
  const elDrawer = document.getElementById("proof-drawer");
  const elDrawerClose = document.getElementById("drawer-close");
  const elDrawerKicker = document.getElementById("drawer-kicker");
  const elDrawerTitle = document.getElementById("drawer-title");
  const elDrawerTabs = document.getElementById("drawer-tabs");
  const elDrawerProse = document.getElementById("drawer-prose");
  const elCodeLocation = document.getElementById("code-location");
  const elDrawerCode = document.getElementById("drawer-code");
  const elCopyCodeBtn = document.getElementById("btn-copy-code");

  function maskString() {
    return AXIOM_KEYS.map((k) => (state[k] ? "1" : "0")).join("");
  }

  function applyMaskString(str, pushHash = true) {
    if (!/^[01]{6}$/.test(str)) return false;
    AXIOM_KEYS.forEach((k, idx) => {
      state[k] = str[idx] === "1";
    });
    if (pushHash) {
      updateHash(str);
    }
    render();
    return true;
  }

  function updateHash(str) {
    try {
      if (window.location.hash !== "#" + str) {
        history.replaceState(null, "", "#" + str);
      }
    } catch (_) {
      window.location.hash = str;
    }
  }

  function currentUniverse() {
    return DATA.universes[maskString()];
  }

  function escapeHtml(s) {
    return s
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  // Single-pass Lean 4 syntax highlighter (escapes HTML cleanly, never nests inside comments/strings)
  function highlightLean(code) {
    const tokenRe =
      /\/--[\s\S]*?-\/|--[^\n]*|"(?:\\.|[^"\\])*"|\b(?:structure|def|theorem|lemma|where|fun|match|with|if|then|else|let|in|by|Prop|Type|Nat|Fin|Bool|List|True|False)\b|\b(?:decide|omega|simp|rcases|refine|exact|intro|have|cases|subst|change|assumption|rfl|trivial)\b|[∀∃→↔¬∧∨≠≥≤∈∉▸]/g;
    const kwSet = new Set([
      "structure", "def", "theorem", "lemma", "where", "fun", "match", "with",
      "if", "then", "else", "let", "in", "by", "Prop", "Type", "Nat", "Fin",
      "Bool", "List", "True", "False"
    ]);
    const tacticSet = new Set([
      "decide", "omega", "simp", "rcases", "refine", "exact", "intro", "have",
      "cases", "subst", "change", "assumption", "rfl", "trivial"
    ]);

    let out = "";
    let last = 0;
    let m;
    while ((m = tokenRe.exec(code)) !== null) {
      if (m.index > last) {
        out += escapeHtml(code.slice(last, m.index));
      }
      const tok = m[0];
      const safe = escapeHtml(tok);
      if (tok.startsWith("/--") || tok.startsWith("--")) {
        out += `<span class="tok-cmt">${safe}</span>`;
      } else if (tok.startsWith('"')) {
        out += `<span class="tok-str">${safe}</span>`;
      } else if (kwSet.has(tok)) {
        out += `<span class="tok-kw">${safe}</span>`;
      } else if (tacticSet.has(tok)) {
        out += `<span class="tok-tactic">${safe}</span>`;
      } else {
        out += `<span class="tok-sym">${safe}</span>`;
      }
      last = tokenRe.lastIndex;
    }
    if (last < code.length) {
      out += escapeHtml(code.slice(last));
    }
    return out;
  }

  /* ---------- Build Static Controls ---------- */

  function buildPresets() {
    elPresetList.innerHTML = "";
    DATA.presets.forEach((p) => {
      const u = DATA.universes[p.mask];
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "preset-btn";
      btn.dataset.mask = p.mask;
      btn.title = p.tagline;
      const chip =
        u.regime === "finite"
          ? `Fin ${u.minSize}`
          : u.regime === "infinite_only"
          ? "∞"
          : "∅";
      btn.innerHTML = `<span>${escapeHtml(p.label)}</span><span class="preset-chip">${chip}</span>`;
      btn.addEventListener("click", () => applyMaskString(p.mask));
      elPresetList.appendChild(btn);
    });
  }

  function buildAxiomSwitchboard() {
    elAxiomList.innerHTML = "";
    DATA.axioms.forEach((ax) => {
      const thinkerClass = "thinker-" + ax.thinker.toLowerCase();
      const card = document.createElement("button");
      card.type = "button";
      card.className = `axiom-card ${thinkerClass}`;
      card.dataset.key = ax.key;
      card.setAttribute("role", "switch");
      card.setAttribute("aria-checked", String(state[ax.key]));
      card.innerHTML = `
        <span class="toggle-switch" aria-hidden="true"></span>
        <div>
          <div class="axiom-head">
            <span class="axiom-name">${escapeHtml(ax.name)}</span>
            <span class="axiom-pills">
              <span class="clash-pill">CLASH</span>
              <span class="axiom-bit">${escapeHtml(ax.short)}</span>
            </span>
          </div>
          <div class="axiom-citation">${escapeHtml(ax.citation)}</div>
          <div class="axiom-gloss">${escapeHtml(ax.gloss)}</div>
        </div>
      `;
      card.addEventListener("click", () => {
        state[ax.key] = !state[ax.key];
        updateHash(maskString());
        render();
      });
      elAxiomList.appendChild(card);
    });
  }

  function buildAtlas() {
    elAtlasGrid.innerHTML = "";
    const masks = Object.keys(DATA.universes).sort(
      (a, b) => DATA.universes[a].index - DATA.universes[b].index
    );
    masks.forEach((m) => {
      const u = DATA.universes[m];
      const cell = document.createElement("button");
      cell.type = "button";
      cell.className = `atlas-cell regime-${u.regime}`;
      cell.dataset.mask = m;
      const shortSize =
        u.regime === "finite"
          ? `F${u.minSize}`
          : u.regime === "infinite_only"
          ? "∞"
          : "∅";
      cell.innerHTML = `<span>${m}</span><span>${shortSize}</span>`;
      cell.title = `Mask ${m}: ${u.minSizeLabel}`;
      cell.addEventListener("click", () => applyMaskString(m));
      elAtlasGrid.appendChild(cell);
    });
  }

  /* ---------- SVG Renderer (Fixed Semantic Slots + Cumulative Arcs) ---------- */

  function svgEl(tag, attrs = {}) {
    const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [k, v] of Object.entries(attrs)) {
      el.setAttribute(k, String(v));
    }
    return el;
  }

  function lineBetween(fromSlot, toSlot) {
    const a = SLOT_COORDS[fromSlot];
    const b = SLOT_COORDS[toSlot];
    const dx = b.x - a.x;
    const dy = b.y - a.y;
    const dist = Math.hypot(dx, dy) || 1;
    const ux = dx / dist;
    const uy = dy / dist;
    const x1 = a.x + ux * (a.r + 3);
    const y1 = a.y + uy * (a.r + 3);
    const x2 = b.x - ux * (b.r + 7);
    const y2 = b.y - uy * (b.r + 7);
    return `M ${x1.toFixed(1)} ${y1.toFixed(1)} L ${x2.toFixed(1)} ${y2.toFixed(1)}`;
  }

  function quadBetween(fromSlot, toSlot, cx, cy) {
    const a = SLOT_COORDS[fromSlot];
    const b = SLOT_COORDS[toSlot];
    // Trim endpoints along tangent toward/from control point
    const d1 = Math.hypot(cx - a.x, cy - a.y) || 1;
    const x1 = a.x + ((cx - a.x) / d1) * (a.r + 3);
    const y1 = a.y + ((cy - a.y) / d1) * (a.r + 3);

    const d2 = Math.hypot(b.x - cx, b.y - cy) || 1;
    const x2 = b.x - ((b.x - cx) / d2) * (b.r + 7);
    const y2 = b.y - ((b.y - cy) / d2) * (b.r + 7);
    return `M ${x1.toFixed(1)} ${y1.toFixed(1)} Q ${cx} ${cy} ${x2.toFixed(1)} ${y2.toFixed(1)}`;
  }

  function renderSvgUniverse(u) {
    const isInconsistent = u.regime === "inconsistent";
    elSvgStage.classList.toggle("is-inconsistent", isInconsistent);
    elSvgEdges.innerHTML = "";

    const visibleSlots = new Set();
    const largeSlots = new Set();

    if (!isInconsistent && u.witness) {
      const nodeById = Object.fromEntries(u.witness.nodes.map((n) => [n.id, n]));
      u.witness.nodes.forEach((n) => {
        visibleSlots.add(n.slot);
        if (n.large) largeSlots.add(n.slot);
      });
      if (u.regime === "infinite_only") {
        visibleSlots.add("tower_inf");
      }

      // Update Form_Large sub-label dynamically (Self-Predicating vs Encoding-Only)
      const formLargeNode = u.witness.nodes.find((n) => n.slot === "form_large");
      if (formLargeNode) {
        elFormLargeTag.textContent = formLargeNode.large
          ? "Form · Encodes & Exemplifies Large"
          : "Form · Encodes Large (¬Large)";
      }

      // Draw edges
      u.witness.edges.forEach((e) => {
        const fromNode = nodeById[e.from];
        const toNode = nodeById[e.to];
        if (!fromNode || !toNode) return;
        const fs = fromNode.slot;
        const ts = toNode.slot;

        if (e.selfLoop && fs === "form_large") {
          const p = svgEl("path", {
            d: "M 398 184 C 462 126, 466 280, 398 224",
            class: "edge-path edge-loop",
            "marker-end": "url(#arrow-loop)"
          });
          elSvgEdges.appendChild(p);
          const lbl = svgEl("text", { x: 458, y: 207, class: "edge-badge-text" });
          lbl.textContent = "Part(F, F)";
          elSvgEdges.appendChild(lbl);
          return;
        }

        if (ts === "form_diff") {
          const p = svgEl("path", {
            d: lineBetween(fs, ts),
            class: "edge-path edge-diff",
            "marker-end": "url(#arrow-diff)"
          });
          elSvgEdges.appendChild(p);
          return;
        }

        if (e.cumulative) {
          // Non-adjacent cumulative arcs in the Nat tower (x < y)
          let cx = 350;
          let cy = 120;
          if (fs === "sphere1" && ts === "tower2") { cx = 270; cy = 128; }
          else if (fs === "sphere1" && ts === "tower3") { cx = 355; cy = 72; }
          else if (fs === "tower1" && ts === "tower3") { cx = 432; cy = 122; }
          else if (fs === "sphere2" && ts === "tower2") { cx = 270; cy = 286; }
          else if (fs === "sphere2" && ts === "tower3") { cx = 355; cy = 326; }

          const p = svgEl("path", {
            d: quadBetween(fs, ts, cx, cy),
            class: "edge-path edge-cumulative",
            "marker-end": "url(#arrow-cum)"
          });
          elSvgEdges.appendChild(p);
          return;
        }

        const p = svgEl("path", {
          d: lineBetween(fs, ts),
          class: "edge-path",
          "marker-end": "url(#arrow-solid)"
        });
        elSvgEdges.appendChild(p);
      });

      if (u.regime === "infinite_only") {
        // Continuation arrow F₃ -> … ∞
        const cont = svgEl("path", {
          d: lineBetween("tower3", "tower_inf"),
          class: "edge-path edge-continuation",
          "marker-end": "url(#arrow-cum)"
        });
        elSvgEdges.appendChild(cont);

        const lbl = svgEl("text", { x: 686, y: 24, "text-anchor": "end", class: "edge-cum-label" });
        lbl.textContent = "Cumulative arcs (x < y): every earlier Large node → higher Fₖ";
        elSvgEdges.appendChild(lbl);
      }
    }

    // Toggle fixed slots
    document.querySelectorAll(".node-slot").forEach((slotEl) => {
      const s = slotEl.dataset.slot;
      slotEl.classList.toggle("is-visible", visibleSlots.has(s));
      slotEl.classList.toggle("is-large", largeSlots.has(s));
    });

    // Update Canvas Header, Footer, & Contradiction Overlay
    if (isInconsistent) {
      elCanvasTitle.textContent = "No Model Exists (∅)";
      elCanvasSubtitle.textContent = "Kernel-verified refutation across all finite and infinite universes";
      elRelationRule.textContent = "∀ (U : Type) (W : PlatoWorld U), ¬ Satisfies mask W";
      elCanvasNote.textContent = `${u.unsatCores.length} minimal unsat core${u.unsatCores.length > 1 ? "s" : ""} active`;

      const coreSummary =
        u.unsatCores.length === 2
          ? "Two independent collisions fire simultaneously: Aristotle's Flatness and Parmenides' Uniqueness both refute this axiom set."
          : u.unsatCores[0].theoremId === "aristotle_kills_self_predication"
          ? "OOM + Self-Predication force a Form to participate in another Form, directly violating Aristotle's Flatness."
          : "OOM + Self-Predication + Uniqueness force the unique Form of Largeness to participate in itself, violating Non-Identity.";
      elContradictionText.textContent = coreSummary;

      elUnsatCoreList.innerHTML = "";
      u.unsatCores.forEach((core) => {
        const div = document.createElement("div");
        div.className = "unsat-core-item";
        const names = core.axioms.map((k) => AXIOM_BY_KEY[k].short).join(" + ");
        div.innerHTML = `<span>${escapeHtml(core.label)}:</span> <code>${escapeHtml(names)} &vdash; &perp;</code>`;
        elUnsatCoreList.appendChild(div);
      });

      // Escape hints: list single-bit flips that restore consistency
      elEscapeHints.innerHTML = "";
      AXIOM_KEYS.forEach((k) => {
        if (!state[k]) return;
        const altMask = AXIOM_KEYS.map((ak) =>
          ak === k ? "0" : state[ak] ? "1" : "0"
        ).join("");
        const alt = DATA.universes[altMask];
        if (alt && alt.regime !== "inconsistent") {
          const btn = document.createElement("button");
          btn.type = "button";
          btn.className = "escape-btn";
          const targetLabel = alt.regime === "finite" ? `Fin ${alt.minSize}` : "∞ Nat Tower";
          btn.textContent = `Drop ${AXIOM_BY_KEY[k].short} → ${targetLabel}`;
          btn.addEventListener("click", () => applyMaskString(altMask));
          elEscapeHints.appendChild(btn);
        }
      });
    } else if (u.regime === "infinite_only") {
      elCanvasTitle.textContent = u.witness.name;
      elCanvasSubtitle.textContent = "Verified countably infinite witness over Nat (previewing first 3 Forms)";
      elRelationRule.textContent = u.witness.rule;
      elCanvasNote.textContent = "No Fin n universe satisfies this mask";
    } else {
      elCanvasTitle.textContent = `${u.witness.name} (Fin ${u.minSize})`;
      elCanvasSubtitle.textContent = "Verified minimal finite universe — no smaller Fin k exists";
      const edgeText =
        u.witness.edges.length === 0
          ? "Part = ∅ (zero participation arrows)"
          : "Part = { " +
            u.witness.edges
              .map((e) => {
                const fn = u.witness.nodes.find((n) => n.id === e.from).label;
                const tn = u.witness.nodes.find((n) => n.id === e.to).label;
                return `${fn}→${tn}`;
              })
              .join(", ") +
            " }";
      elRelationRule.textContent = edgeText;
      elCanvasNote.textContent = `Strict lower bound proved for all k < ${u.minSize}`;
    }
  }

  /* ---------- Consequences Panel ---------- */

  function renderTheorems(u) {
    elTheoremGrid.innerHTML = "";
    DATA.theorems.forEach((th) => {
      const isActive = u.activeTheorems.includes(th.id);
      const missing = th.requires.filter((k) => !state[k]);
      const card = document.createElement("button");
      card.type = "button";
      card.className = `theorem-card kind-${th.kind} ${isActive ? "is-active" : ""}`;

      const statusText = isActive
        ? "PROVED"
        : `NEEDS ${missing.map((k) => AXIOM_BY_KEY[k].short).join("+")}`;

      const reqChips = th.requires
        .map((k) => `<span class="req-chip ${state[k] ? "met" : ""}">${escapeHtml(AXIOM_BY_KEY[k].short)}</span>`)
        .join("");

      card.innerHTML = `
        <div class="theorem-top">
          <span class="theorem-title">${escapeHtml(th.title)}</span>
          <span class="theorem-status">${escapeHtml(statusText)}</span>
        </div>
        <div class="theorem-reqs">${reqChips}</div>
        <div class="theorem-desc">${escapeHtml(th.summary)}</div>
        <span class="theorem-cta">Inspect Lean 4 proof &rarr;</span>
      `;
      card.addEventListener("click", () => openTheoremDrawer(th.id));
      elTheoremGrid.appendChild(card);
    });
  }

  /* ---------- Verbatim Proof Drawer ---------- */

  function openDrawerWithTabs(tabs, initialIndex = 0) {
    activeDrawerTabs = tabs;
    activeDrawerIndex = initialIndex;
    renderDrawerContent();
    elDrawerBackdrop.hidden = false;
    elDrawer.hidden = false;
    elDrawerClose.focus();
  }

  function closeDrawer() {
    elDrawerBackdrop.hidden = true;
    elDrawer.hidden = true;
  }

  function renderDrawerContent() {
    elDrawerTabs.innerHTML = "";
    activeDrawerTabs.forEach((tab, idx) => {
      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = `drawer-tab ${idx === activeDrawerIndex ? "active" : ""}`;
      btn.setAttribute("role", "tab");
      btn.setAttribute("aria-selected", String(idx === activeDrawerIndex));
      btn.textContent = tab.tabLabel;
      btn.addEventListener("click", () => {
        activeDrawerIndex = idx;
        renderDrawerContent();
      });
      elDrawerTabs.appendChild(btn);
    });

    const tab = activeDrawerTabs[activeDrawerIndex];
    const snip = DATA.snippets[tab.snippetId];
    elDrawerKicker.textContent = tab.kicker;
    elDrawerTitle.textContent = tab.title;
    elDrawerProse.innerHTML = tab.proseHtml;
    if (snip) {
      elCodeLocation.textContent = `${snip.file}#L${snip.startLine}-L${snip.endLine}`;
      elDrawerCode.innerHTML = highlightLean(snip.code);
      elDrawerCode.dataset.raw = snip.code;
    } else {
      elCodeLocation.textContent = "Source unavailable";
      elDrawerCode.textContent = "";
      elDrawerCode.dataset.raw = "";
    }
  }

  function openTheoremDrawer(theoremId) {
    const th = THEOREM_BY_ID[theoremId];
    if (!th) return;
    const u = currentUniverse();
    const tabs = [
      {
        tabLabel: th.title,
        kicker: "Verbatim Lean 4 Theorem",
        title: th.title,
        snippetId: th.snippetId,
        proseHtml: `<p><strong>Plain-English Proof:</strong> ${escapeHtml(th.plainProof)}</p><p><strong>Required Axioms:</strong> ${th.requires
          .map((k) => `<code>${escapeHtml(AXIOM_BY_KEY[k].name)}</code>`)
          .join(", ")} (all premises strictly necessary).</p>`
      }
    ];
    if (u.witnessSnippetId) {
      tabs.push({
        tabLabel: "Current Witness",
        kicker: "Verified Model Witness",
        title: u.witness.name,
        snippetId: u.witnessSnippetId,
        proseHtml: `<p>${escapeHtml(u.witness.summary)}</p>`
      });
    }
    tabs.push({
      tabLabel: "Core Axioms",
      kicker: "Formal Specification",
      title: "The 6 Colliding Axioms",
      snippetId: "six_axioms",
      proseHtml: `<p>Every axiom is formalized as a predicate over <code>PlatoWorld U</code> in pure Lean 4 (zero Mathlib).</p>`
    });
    openDrawerWithTabs(tabs, 0);
  }

  function openUniverseProofDrawer(defaultTab = 0) {
    const u = currentUniverse();
    const tabs = [];

    if (u.regime === "inconsistent") {
      u.unsatCores.forEach((core) => {
        const th = THEOREM_BY_ID[core.theoremId];
        tabs.push({
          tabLabel: core.label,
          kicker: "Kernel-Verified Contradiction (∅)",
          title: th.title,
          snippetId: th.snippetId,
          proseHtml: `<p><strong>Why no universe exists:</strong> ${escapeHtml(th.plainProof)}</p>`
        });
      });
    } else {
      const lb = DATA.lowerBounds[u.lowerBoundTheoremId];
      tabs.push({
        tabLabel: u.regime === "finite" ? `Minimality (≥ ${u.minSize})` : "No Finite Model",
        kicker: "Tight Lower Bound Proof",
        title: lb ? lb.title : "Lower Bound",
        snippetId: lb ? lb.snippetId : u.lowerBoundTheoremId,
        proseHtml: `<p>${escapeHtml(lb ? lb.explanation : "")}</p>`
      });
      if (u.witnessSnippetId && u.witness) {
        tabs.push({
          tabLabel: `Witness (${u.minSizeLabel})`,
          kicker: "Kernel-Verified Model Witness",
          title: u.witness.name,
          snippetId: u.witnessSnippetId,
          proseHtml: `<p>${escapeHtml(u.witness.summary)}</p>`
        });
      }
    }

    tabs.push({
      tabLabel: "PlatoWorld",
      kicker: "Ambient Ontology",
      title: "PlatoWorld Structure",
      snippetId: "plato_world",
      proseHtml: `<p>Every configuration is evaluated inside <code>PlatoWorld U</code>, assuming at least two distinct concrete <code>Large</code> particulars (<em>Parmenides</em> 132a).</p>`
    });
    tabs.push({
      tabLabel: "6 Axioms",
      kicker: "Formal Definitions",
      title: "The 6 Colliding Axioms",
      snippetId: "six_axioms",
      proseHtml: `<p>Exact Lean 4 definitions of the six toggleable axioms.</p>`
    });

    openDrawerWithTabs(tabs, Math.min(defaultTab, tabs.length - 1));
  }

  function openOntologyDrawer() {
    openDrawerWithTabs(
      [
        {
          tabLabel: "PlatoWorld",
          kicker: "Ambient Ontology",
          title: "PlatoWorld Structure",
          snippetId: "plato_world",
          proseHtml: `<p>Base structure shared by all 64 universes. Concrete particulars are defined as entities satisfying <code>¬ Form x</code>.</p>`
        },
        {
          tabLabel: "6 Axioms",
          kicker: "Formal Definitions",
          title: "The 6 Colliding Axioms",
          snippetId: "six_axioms",
          proseHtml: `<p>Each toggle in the switchboard turns one of these six predicates ON or OFF.</p>`
        },
        {
          tabLabel: "Flatness → NI",
          kicker: "Structural Lemma",
          title: "Aristotle's Flatness Implies Non-Identity",
          snippetId: "aristotle_implies_ni",
          proseHtml: `<p>Because participation only targets Forms (<code>part_to_form</code>), forbidding Forms from participating in anything immediately forbids self-participation.</p>`
        }
      ],
      0
    );
  }

  /* ---------- Main Render ---------- */

  function render() {
    const m = maskString();
    const u = currentUniverse();

    elHeaderMask.textContent = "#" + m;

    // Highlight matching preset if any
    const matchedPreset = DATA.presets.find((p) => p.mask === m);
    elPresetTagline.textContent = matchedPreset
      ? matchedPreset.tagline
      : `Custom mask #${m} — toggle any axiom or pick a preset`;
    document.querySelectorAll(".preset-btn").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.mask === m);
    });

    // Collect all axioms in active unsat cores
    const unsatAxioms = new Set();
    u.unsatCores.forEach((c) => c.axioms.forEach((k) => unsatAxioms.add(k)));

    // Update switchboard cards
    document.querySelectorAll(".axiom-card").forEach((card) => {
      const k = card.dataset.key;
      const isOn = state[k];
      card.classList.toggle("is-on", isOn);
      card.classList.toggle("in-unsat-core", unsatAxioms.has(k));
      card.setAttribute("aria-checked", String(isOn));
    });

    // Update Regime Banner
    elRegimePanel.dataset.regime = u.regime;
    elRegimeIndex.textContent = `Mask #${m} · Universe ${u.index + 1} / 64`;
    elMinSizeValue.textContent = u.minSizeLabel;

    if (u.regime === "finite") {
      elRegimePill.textContent = "FINITE MODEL";
      const lb = DATA.lowerBounds[u.lowerBoundTheoremId];
      elRegimeSummary.textContent = `${u.witness.summary} ${lb ? lb.explanation : ""}`;
      elViewWitnessBtn.style.display = "";
      elViewWitnessBtn.textContent = `Inspect Fin ${u.minSize} Witness`;
    } else if (u.regime === "infinite_only") {
      elRegimePill.textContent = "INFINITE-ONLY (∞)";
      elRegimeSummary.textContent = u.witness.summary;
      elViewWitnessBtn.style.display = "";
      elViewWitnessBtn.textContent = "Inspect Nat Tower Witness";
    } else {
      elRegimePill.textContent = "INCONSISTENT (∅)";
      const coreNames = u.unsatCores.map((c) => c.label).join(" + ");
      elRegimeSummary.textContent = `Outright contradiction proved across all types U via ${coreNames}. No finite or infinite model satisfies this axiom set.`;
      elViewWitnessBtn.style.display = "none";
    }

    renderSvgUniverse(u);
    renderTheorems(u);

    // Update Atlas highlight
    document.querySelectorAll(".atlas-cell").forEach((cell) => {
      cell.classList.toggle("is-current", cell.dataset.mask === m);
    });
  }

  /* ---------- Event Wiring ---------- */

  elResetBtn.addEventListener("click", () => applyMaskString("000000"));
  elBaselineBtn.addEventListener("click", openOntologyDrawer);
  elOntologyBtn.addEventListener("click", openOntologyDrawer);
  elViewProofBtn.addEventListener("click", () => openUniverseProofDrawer(0));
  elViewWitnessBtn.addEventListener("click", () => openUniverseProofDrawer(1));

  elCopyLinkBtn.addEventListener("click", async () => {
    const url = window.location.href.split("#")[0] + "#" + maskString();
    try {
      await navigator.clipboard.writeText(url);
      elCopyLinkLabel.textContent = "Copied!";
    } catch (_) {
      elCopyLinkLabel.textContent = "#" + maskString();
    }
    setTimeout(() => {
      elCopyLinkLabel.textContent = "Copy Link";
    }, 1500);
  });

  elCopyCodeBtn.addEventListener("click", async () => {
    const raw = elDrawerCode.dataset.raw || "";
    try {
      await navigator.clipboard.writeText(raw);
      elCopyCodeBtn.textContent = "Copied!";
    } catch (_) {
      elCopyCodeBtn.textContent = "Select & Copy";
    }
    setTimeout(() => {
      elCopyCodeBtn.textContent = "Copy Lean 4";
    }, 1500);
  });

  elDrawerClose.addEventListener("click", closeDrawer);
  elDrawerBackdrop.addEventListener("click", closeDrawer);
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape" && !elDrawer.hidden) {
      closeDrawer();
    }
  });

  window.addEventListener("hashchange", () => {
    const h = window.location.hash.replace(/^#/, "");
    if (/^[01]{6}$/.test(h)) {
      applyMaskString(h, false);
    }
  });

  // Boot
  buildPresets();
  buildAxiomSwitchboard();
  buildAtlas();

  const initialHash = window.location.hash.replace(/^#/, "");
  if (/^[01]{6}$/.test(initialHash)) {
    applyMaskString(initialHash, false);
  } else {
    render();
  }
})();
