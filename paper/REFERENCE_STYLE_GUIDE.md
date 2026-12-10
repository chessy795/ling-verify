# Reference Style Guide — LingVerify (*Behavior Research Methods*)

Anchored to open-access *Behavior Research Methods* (BRM) methodological validation and tool-audit exemplars, specifically McCarthy & Jarvis (2010, *BRM* 42, 381–392) and Crossley, Kyle, & McNamara (2017, *BRM* 49, 803–821), plus Peter Pang's house preprint rules (`reference-paper-writing` & `preprint-forensic-audit`).

## 1. Abstract Architecture (<= 250 words, 4 Moves)
1. **Problem & gap:** One sentence stating what empirical spot-checks of text-analysis tools leave unresolved.
2. **Design & scope:** Exact counts of Lean 4 theorems (23), audited Python and R packages (6 live + 1 cited prior link), and multi-register evaluation documents (1,500 across 3 registers).
3. **Ordered findings:** Calm, declarative quantitative findings with exact bounds and correlations.
4. **Implication:** Practical safeguard via machine-checked specifications and invariant-based differential tests.

## 2. Structural & Rhetorical Conventions
- **Section 1 (Introduction):** Opens directly from the methodological reliance on open-source software, cites empirical cross-tool comparison work calmly, motivates formal verification as a permanent counterpart to spot-checking, and closes with three numbered research questions (`1.`–`3.`).
- **Section 2 (Method):** Uses italic inline lead-ins (`*Formal verification environment.*`, `*Audited software packages.*`, `*Evaluation corpora and tokenization controls.*`) and documents exact pinned versions, R/Python environments, and reproducibility guards.
- **Section 3 (Formal Specifications and Machine-Checked Theorems):** Summarizes all 23 Lean 4.36 theorems in a compact taxonomy (`Table 2`) and explains the specification-versus-implementation logic without dense proof notation.
- **Section 4 (Empirical Results):** One subsection per research pillar (Lexical Diversity, Readability, Collocation & Association), citing `Table 1`–`Table 4` and `Figure 1`–`Figure 4` in strict numerical order with bold-takeaway captions.
- **Section 5 (Discussion & Limitations):** Credits open-source maintainers constructively, details four concrete validity boundaries, and closes with a calm Open Practices and AI-Use statement (zero local paths).

## 3. Prose & Typography Rules
- Zero banned transitions (`rather than`, `therefore`, `thus`, `instead`, `whereas`), zero AI throat-clearing (`Crucially`, `Most strikingly`, `Worse still`, `Taken together`, `Remarkably`, `Notably`), zero dramatic em-dashes (`—`).
- Zero colons or semicolons in body prose sentences (headings, tables, DOIs, URLs, and parenthetical multi-author APA citations exempt).
- Monospace backticks strictly for code identifiers, script filenames, and function/parameter names (`msttr`, `range_cutoff`, `LingVerify.lean`), never for plain numbers, percentages, or metric names.
- Clean Unicode/HTML mathematical notation (`*N*`, `*V*`, `ln(10)`, `ρ`, `≤`, `√`) with zero raw LaTeX `$` delimiters so headless Edge HTML-to-PDF rendering is typographically spotless.
