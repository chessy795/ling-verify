"""Step 3 & 4 Automation: Generate LingMath.lean, AuditAxioms.lean, run lake build + #print axioms,
and emit formalization.yaml + THEOREM_INDEX.md + README.md updates cleanly."""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

CORPUS_LEAN_DIR = Path(os.path.realpath(r"C:\Users\mwp5a\claude\corpus_lean"))
ELAN_HOME = Path(r"F:\MovedFromC\lean\elan")
ELAN_BIN = ELAN_HOME / "bin"

MODULES = [
    ("Diversity", "Pillar 1 — Lexical Diversity, Frequency Moments & Information-Theoretic Richness"),
    ("Dispersion", "Pillar 2a — Corpus Dispersion Bounds, Contraction & Rank Compatibility"),
    ("Keyness", "Pillar 2b — Keyness, Collocation Scaling & Association Bounds"),
    ("Agreement", "Pillar 3a — Inter-Annotator Agreement, Prevalence & Bias Paradoxes"),
    ("EvalMetrics", "Pillar 3b — Classification, MT Evaluation & Stratified Aggregation"),
    ("Laws", "Pillar 4 — Quantitative Linguistic Laws & Zipf-Shannon Coding Bounds"),
    ("RosettaStone", "Rosetta Stone — Cross-Convention Bridges & Measurement Invariants"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_comments(text: str) -> str:
    # Remove block comments /-- ... -/ carefully only when extracting decls, not docstrings
    return text


def parse_declarations(path: Path) -> list[dict]:
    lines = path.read_text(encoding="utf-8").splitlines()
    decls: list[dict] = []
    namespace = ""
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        ns_m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
        if ns_m:
            namespace = ns_m.group(1)
        m = re.match(r"^(?:private\s+|protected\s+)?(theorem|lemma)\s+([A-Za-z0-9_']+)", s)
        if m:
            kind, name = m.group(1), m.group(2)
            if lines[i].lstrip().startswith("private "):
                i += 1
                continue
            # Grab preceding /-- ... -/ docstring if present
            doc_lines: list[str] = []
            j = i - 1
            while j >= 0 and lines[j].strip() == "":
                j -= 1
            if j >= 0 and "-/" in lines[j]:
                k = j
                while k >= 0:
                    doc_lines.append(lines[k])
                    if "/--" in lines[k]:
                        break
                    if "/-" in lines[k] and "/--" not in lines[k]:
                        doc_lines = []
                        break
                    k -= 1
                doc_lines.reverse()
            doc = "\n".join(doc_lines).strip()
            doc = re.sub(r"^/--\s*|\s*-/$", "", doc).strip()
            doc = re.sub(r"\s+", " ", doc)

            full_name = f"{namespace}.{name}" if namespace else name
            decls.append({
                "kind": kind,
                "name": name,
                "full_name": full_name,
                "line": i + 1,
                "doc": doc,
            })
        i += 1
    return decls


def write_lingmath_root() -> None:
    lines = [
        "/-",
        "Copyright (c) 2026 Peter Pang. All rights reserved.",
        "Released under MIT license as described in the file LICENSE.",
        "Authors: Peter Pang",
        "-/",
    ]
    for mod, _ in MODULES:
        lines.append(f"import LingMath.{mod}")
    lines += [
        "",
        "/-!",
        "# LingMath",
        "",
        "A machine-checked Lean 4.36 mathematical-linguistics library formalizing",
        "quantitative & corpus linguistics measurement theory, cross-convention",
        "calibration identities, and invariant laws across four foundational pillars.",
        "-/",
        "",
    ]
    (CORPUS_LEAN_DIR / "LingMath.lean").write_text("\n".join(lines), encoding="utf-8")


def write_audit_axioms(module_decls: dict[str, list[dict]]) -> Path:
    lines = ["import LingMath", ""]
    for mod, decls in module_decls.items():
        lines.append(f"-- {mod} ({len(decls)} theorems/lemmas)")
        for d in decls:
            lines.append(f"#print axioms {d['full_name']}")
        lines.append("")
    out = CORPUS_LEAN_DIR / "LingMath" / "AuditAxioms.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    return out


def main() -> None:
    env = os.environ.copy()
    env["ELAN_HOME"] = str(ELAN_HOME)
    env["PATH"] = f"{ELAN_BIN};{env.get('PATH', '')}"

    write_lingmath_root()

    module_decls: dict[str, list[dict]] = {}
    total = 0
    for mod, _ in MODULES:
        fp = CORPUS_LEAN_DIR / "LingMath" / f"{mod}.lean"
        if not fp.exists():
            raise FileNotFoundError(f"Missing LingMath module: {fp}")
        txt = fp.read_text(encoding="utf-8")
        for bad in [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b", r"\bnative_decide\b", r"\bimplemented_by\b"]:
            if re.search(bad, txt, flags=re.M):
                raise RuntimeError(f"Forbidden pattern {bad} in {fp}")
        decls = parse_declarations(fp)
        module_decls[mod] = decls
        total += len(decls)
        print(f"Parsed LingMath.{mod}: {len(decls)} public theorems/lemmas", flush=True)

    print(f"Total LingMath public theorems/lemmas: {total}", flush=True)

    audit_path = write_audit_axioms(module_decls)

    print("Running lake build LingMath...", flush=True)
    b = subprocess.run(
        [str(ELAN_BIN / "lake.exe"), "build", "LingMath"],
        cwd=str(CORPUS_LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        stdin=subprocess.DEVNULL,
        timeout=900,
    )
    print(f"lake build LingMath rc={b.returncode}", flush=True)
    if b.stdout:
        print(b.stdout[-3000:], flush=True)
    if b.stderr:
        print(b.stderr[-3000:], flush=True)
    if b.returncode != 0:
        sys.exit(b.returncode)

    print("Running lake env lean LingMath/AuditAxioms.lean...", flush=True)
    a = subprocess.run(
        [str(ELAN_BIN / "lake.exe"), "env", "lean", "LingMath/AuditAxioms.lean"],
        cwd=str(CORPUS_LEAN_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        stdin=subprocess.DEVNULL,
        timeout=600,
    )
    print(f"AuditAxioms rc={a.returncode}", flush=True)
    if a.returncode != 0:
        print(a.stdout[-3000:], flush=True)
        print(a.stderr[-3000:], flush=True)
        sys.exit(a.returncode)

    # Parse axiom output cleanly (supporting Lean multi-line wrapped axiom lists)
    ax_text = (a.stdout or "") + "\n" + (a.stderr or "")
    axiom_map: dict[str, list[str]] = {}
    bad_axioms: list[tuple[str, list[str]]] = []
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]+)\]", ax_text, flags=re.S):
        fn = m.group(1).strip()
        axs = [x.strip() for x in re.split(r"\s*,\s*", m.group(2).strip()) if x.strip()]
        axiom_map[fn] = axs
        if not set(axs).issubset(ALLOWED_AXIOMS):
            bad_axioms.append((fn, axs))
    for m2 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", ax_text):
        axiom_map[m2.group(1).strip()] = []

    if bad_axioms:
        raise RuntimeError(f"Disallowed axioms detected: {bad_axioms}")
    assert len(axiom_map) == total, f"Expected {total} axiom-checked decls, got {len(axiom_map)}"

    # Parse legacy CorpusLean modules as well for complete repository catalog
    legacy_modules = ["CorpusLean/Basic.lean", "CorpusLean/LingVerify.lean"]
    legacy_decls = {}
    for rel in legacy_modules:
        lp = CORPUS_LEAN_DIR / rel
        if lp.exists():
            legacy_decls[rel] = parse_declarations(lp)

    # Emit formalization.yaml (pure YAML formatting without external deps)
    yaml_lines = [
        "library: LingMath",
        "lean_toolchain: leanprover/lean4:v4.36.0",
        "mathlib_rev: v4.36.0",
        f"total_lingmath_theorems: {total}",
        f"verified_axiom_clean_count: {len(axiom_map)}",
        "allowed_axioms: [propext, Classical.choice, Quot.sound]",
        "modules:",
    ]
    for mod, title in MODULES:
        yaml_lines.append(f"  - module: LingMath.{mod}")
        yaml_lines.append(f"    file: LingMath/{mod}.lean")
        yaml_lines.append(f"    title: {json.dumps(title)}")
        yaml_lines.append(f"    count: {len(module_decls[mod])}")
        yaml_lines.append("    theorems:")
        for d in module_decls[mod]:
            axs = axiom_map.get(d["full_name"], ["UNCHECKED"])
            yaml_lines.append(f"      - name: {d['full_name']}")
            yaml_lines.append(f"        kind: {d['kind']}")
            yaml_lines.append(f"        line: {d['line']}")
            yaml_lines.append(f"        axioms: [{', '.join(axs)}]")
            yaml_lines.append(f"        summary: {json.dumps(d['doc'])}")
    (CORPUS_LEAN_DIR / "formalization.yaml").write_text("\n".join(yaml_lines) + "\n", encoding="utf-8")

    # Emit THEOREM_INDEX.md
    idx_lines = [
        "# LingMath Theorem Index",
        "",
        f"Machine-checked in Lean `v4.36.0` against Mathlib `v4.36.0`. Total **`{total}`** public theorems/lemmas in `LingMath` (plus legacy `CorpusLean` specifications), with **`{len(axiom_map)}`/{total}** axiom-audited cleanly using strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and **`0` `sorry` obligations**.",
        "",
    ]
    for mod, title in MODULES:
        idx_lines.append(f"## {title} (`LingMath/{mod}.lean` — {len(module_decls[mod])} theorems)")
        idx_lines.append("")
        idx_lines.append("| # | Theorem | Line | Axioms | Statement Summary |")
        idx_lines.append("|---|---|---|---|---|")
        for k, d in enumerate(module_decls[mod], 1):
            axs = ", ".join(axiom_map.get(d["full_name"], [])) or "none"
            summary = d["doc"].replace("|", "\\|")
            idx_lines.append(f"| {k} | `{d['name']}` | L{d['line']} | `{axs}` | {summary} |")
        idx_lines.append("")

    idx_lines.append("## Legacy Proof Artifacts (`CorpusLean/`)")
    idx_lines.append("")
    for rel, decls in legacy_decls.items():
        idx_lines.append(f"- `{rel}`: {len(decls)} theorems (`types_le_tokens`, `DP_le_one_sub_min`, Maas/Yule/MTLD/MSTTR/`corpus-toolkit`/`textstat` branch theorems).")

    (CORPUS_LEAN_DIR / "THEOREM_INDEX.md").write_text("\n".join(idx_lines) + "\n", encoding="utf-8")

    # Emit companion formalization.json for build_paper_v2.py and programmatic consumers
    cat_json = {
        "library": "LingMath",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "mathlib_rev": "v4.36.0",
        "total_lingmath_theorems": total,
        "verified_axiom_clean_count": len(axiom_map),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "modules": [
            {
                "module": f"LingMath.{mod}",
                "short": mod,
                "file": f"LingMath/{mod}.lean",
                "title": title,
                "count": len(module_decls[mod]),
                "theorems": [
                    {**d, "axioms": axiom_map[d["full_name"]]}
                    for d in module_decls[mod]
                ],
            }
            for mod, title in MODULES
        ],
        "legacy_counts": {rel: len(decls) for rel, decls in legacy_decls.items()},
    }
    (CORPUS_LEAN_DIR / "formalization.json").write_text(json.dumps(cat_json, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Generated formalization.yaml, formalization.json, and THEOREM_INDEX.md cleanly (total={total}, axiom_verified={len(axiom_map)}).", flush=True)


if __name__ == "__main__":
    main()
