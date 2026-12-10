"""Strict prose, typography, citation, and abstract linter (reference-paper-writing + preprint-forensic-audit)."""
from __future__ import annotations

import re
import sys
from pathlib import Path

TARGET = Path(r"F:\MovedFromC\claude\ling_verify\paper\lingverify_preprint_v1.0.md")

BANNED_RE = re.compile(
    r"\b(rather than|therefore|thus|instead|whereas|crucially|most strikingly|worse still|taken together|remarkably|notably)\b",
    re.IGNORECASE,
)
BANNED_BACKTICK_NUM_RE = re.compile(r"^[+\-−<>=\s\d.,/%x]+$")


def main() -> None:
    text = TARGET.read_text(encoding="utf-8")
    lines = text.splitlines()
    issues: list[str] = []

    # 1. Abstract word count <= 250
    in_abs = False
    abs_lines = []
    for l in lines:
        s = l.strip()
        if s == "## Abstract":
            in_abs = True
            continue
        if in_abs:
            if s.startswith("## ") or s.startswith("**Keywords"):
                break
            if s:
                abs_lines.append(s)
    abs_words = len(" ".join(abs_lines).split())
    if abs_words == 0 or abs_words > 250:
        issues.append(f"ABSTRACT_WORDS: {abs_words} (must be <= 250)")

    # 2. Prose checks before References
    in_refs = False
    body_lines = []
    ref_lines = []
    for lineno, l in enumerate(lines, 1):
        s = l.strip()
        if s == "## References":
            in_refs = True
            continue
        if in_refs:
            if s.startswith("- "):
                ref_lines.append(s)
            continue
        body_lines.append(s)

        if re.search(r"\b(NaN|None|null)\b", s):
            issues.append(f"L{lineno} RAW_NULL: {s[:100]}")
        if "$" in s:
            issues.append(f"L{lineno} RAW_LATEX_DOLLAR: {s[:100]}")
        if "—" in s:
            issues.append(f"L{lineno} EMDASH: {s[:100]}")
        if re.search(r"[A-Z]:[/\\]", s):
            issues.append(f"L{lineno} LOCAL_PATH_LEAK: {s[:100]}")

        for m in BANNED_RE.finditer(s):
            issues.append(f"L{lineno} BANNED_WORD '{m.group(0)}': {s[:100]}")

        if (
            not s
            or lineno <= 8
            or s.startswith("#")
            or s.startswith("|")
            or s.startswith("![")
            or s.startswith("**Keywords")
        ):
            continue

        # Backtick hygiene: never wrap bare numbers/percentages
        for m in re.finditer(r"`([^`]+)`", s):
            tok = m.group(1).strip()
            if BANNED_BACKTICK_NUM_RE.match(tok):
                issues.append(f"L{lineno} BACKTICK_NUM `{tok}`: {s[:100]}")

        # Strip code spans, URLs, and APA parenthetical citations before colon/semicolon check
        cleaned = re.sub(r"`[^`]+`", "", s)
        cleaned = re.sub(r"https?://\S+", "", cleaned)
        cleaned = re.sub(
            r"\(([^()]*\b(?:19|20)\d{2}[a-z]?;\s*[^()]*)\)",
            lambda m: "(" + m.group(1).replace(";", ",") + ")",
            cleaned,
        )
        if ":" in cleaned:
            issues.append(f"L{lineno} PROSE_COLON: {cleaned[:110]}")
        if ";" in cleaned:
            issues.append(f"L{lineno} PROSE_SEMICOLON: {cleaned[:110]}")

    # 3. 1-to-1 Reference parity & strict alphabetical order
    body_all = "\n".join(body_lines)
    ref_keys = []
    for r in ref_lines:
        m = re.match(r"^- ([A-Za-zÀ-ÿ\-]+),.*?\((\d{4})\)", r)
        if not m:
            issues.append(f"REF_PARSE: {r[:80]}")
            continue
        surname, yr = m.group(1), m.group(2)
        ref_keys.append((surname.lower(), int(yr), surname))
        if surname not in body_all or yr not in body_all:
            issues.append(f"UNCITED_REF: {surname} ({yr})")

    sorted_keys = sorted(ref_keys, key=lambda x: (x[0], x[1]))
    if ref_keys != sorted_keys:
        issues.append("REF_ORDER: References are not strictly alphabetical/chronological!")

    print(f"File: {TARGET}")
    print(f"Abstract word count: {abs_words} (limit <= 250)")
    print(f"References count: {len(ref_lines)} (all cited & alphabetical: {ref_keys == sorted_keys})")
    print(f"Lint violations: {len(issues)}")
    for iss in issues:
        print(" ", iss)
    if issues:
        sys.exit(1)


if __name__ == "__main__":
    main()
