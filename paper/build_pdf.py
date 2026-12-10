"""Build Pang_lingverify_preprint_v1.0.pdf from lingverify_preprint_v1.0.md.

Uses Peter's exact house preprint pipeline: markdown-it-py + Latin Modern Roman OTF fonts
+ booktabs CSS + headless Edge (--print-to-pdf) + PyMuPDF page previews & text assertions.
"""
from __future__ import annotations

import re
import shutil
import site
import subprocess
import sys
from pathlib import Path

sys.path.append(site.getusersitepackages())
from markdown_it import MarkdownIt  # type: ignore

ROOT = Path(__file__).resolve().parent
FONTS_DIR = Path(r"C:\Users\mwp5a\claude\papers\figstyle\lagstyle\fonts")
MD_PATH = ROOT / "lingverify_preprint_v1.0.md"
HTML_PATH = ROOT / "lingverify_preprint_v1.0.html"
PDF_PATH = ROOT / "Pang_lingverify_preprint_v1.0.pdf"
PREVIEW_DIR = ROOT / "pdf_preview"
EDGE_EXE = Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe")


def build_html() -> None:
    md_text = MD_PATH.read_text(encoding="utf-8")
    figs_uri = (ROOT.parent / "figures").as_uri()
    body = MarkdownIt("commonmark", {"html": True}).enable("table").render(md_text)
    body = body.replace('src="../figures/', f'src="{figs_uri}/')

    # Header block: H1 + author + affiliation + date/venue
    m = re.search(
        r"<h1>(.*?)</h1>\s*<p>(.*?)</p>\s*<p>(.*?)</p>\s*<p>(.*?)</p>",
        body,
        flags=re.S,
    )
    if not m:
        raise RuntimeError("Could not parse manuscript header block")
    title_html = m.group(1)
    if ": " in title_html:
        p1, p2 = title_html.split(": ", 1)
        title_html = f'{p1}:<br><span class="subt">{p2}</span>'
    head_html = (
        f"<header>"
        f"<h1>{title_html}</h1>"
        f'<div class="au">{m.group(2)}</div>'
        f'<div class="aff">{m.group(3)}</div>'
        f'<div class="date">{m.group(4)}</div>'
        f"</header>"
    )
    body = body.replace(m.group(0), head_html, 1)

    # Abstract box
    body = body.replace(
        "<h2>Abstract</h2>\n<p>",
        '<div class="abstract"><h2>Abstract</h2>\n<p>',
        1,
    )
    body = body.replace(
        "\n<h2>1. Introduction</h2>",
        "</div>\n<h2>1. Introduction</h2>",
        1,
    )

    # Figures + captions
    body = re.sub(
        r"<p>(<img[^>]+>)</p>\s*<p><strong>(Figure \d+)\.</strong>\s*(.*?)</p>",
        r"<figure>\1<figcaption><b>\2.</b> \3</figcaption></figure>",
        body,
        flags=re.S,
    )

    # Tables + captions
    def _wrap_tbl(m: re.Match) -> str:
        cls = "tblwrap tbl-t2" if m.group(1) == "Table 2" else "tblwrap"
        return f'<div class="{cls}"><div class="tcap"><b>{m.group(1)}.</b> {m.group(2)}</div><table>'

    body = re.sub(
        r"<p><strong>(Table \d+)\.</strong>\s*(.*?)</p>\s*<table>",
        _wrap_tbl,
        body,
        flags=re.S,
    )
    body = body.replace("</table>", "</table></div>")

    # Section numbers + References hanging indent
    body = re.sub(r"<h2>(\d+)\.\s+", r"<h2>\1.&ensp;", body)
    body = re.sub(r"<h3>(\d+\.\d+)\s+", r"<h3>\1&ensp;", body)
    body = re.sub(
        r"(<h2>References</h2>)(.*)$",
        lambda k: k.group(1) + '<div class="refs">' + k.group(2) + "</div>",
        body,
        flags=re.S,
    )
    # Convert markdown bullet list in References into clean hanging-indent paragraphs
    body = re.sub(r'<div class="refs">\s*<ul>(.*?)</ul>\s*</div>',
                  lambda m: '<div class="refs">' + re.sub(r"<li>\s*(.*?)\s*</li>", r"<p>\1</p>", m.group(1), flags=re.S) + "</div>",
                  body, flags=re.S)

    fonts_uri = FONTS_DIR.as_uri()
    css = f"""
@font-face {{
  font-family: 'Latin Modern Roman';
  src: url('{fonts_uri}/lmroman10-regular.otf') format('opentype');
  font-weight: 400; font-style: normal;
}}
@font-face {{
  font-family: 'Latin Modern Roman';
  src: url('{fonts_uri}/lmroman10-bold.otf') format('opentype');
  font-weight: 700; font-style: normal;
}}
@font-face {{
  font-family: 'Latin Modern Roman';
  src: url('{fonts_uri}/lmroman10-italic.otf') format('opentype');
  font-weight: 400; font-style: italic;
}}
@page {{
  size: A4;
  margin: 19mm 20mm 19mm;
  @bottom-center {{
    content: counter(page);
    font-family: 'Latin Modern Roman', 'Times New Roman', serif;
    font-size: 9.5pt; color: #333;
  }}
}}
body {{
  font-family: 'Latin Modern Roman', 'Times New Roman', serif;
  font-size: 10.3pt; line-height: 1.38; color: #111; margin: 0;
}}
header {{ text-align: center; margin: 2mm 0 6mm; }}
h1 {{ font-size: 16.2pt; line-height: 1.26; font-weight: 700; margin: 0 0 4.5mm; }}
h1 .subt {{ font-size: 13.0pt; font-weight: 400; }}
.au {{ font-size: 10.8pt; font-weight: 700; }}
.aff, .date {{ font-size: 9.4pt; color: #333; margin-top: 1.2mm; }}
.abstract {{
  margin: 0 7mm 6mm; padding: 3.5mm 4.5mm; background: #fafafa;
  border-top: 0.7pt solid #bbb; border-bottom: 0.7pt solid #bbb; font-size: 9.6pt;
}}
.abstract h2 {{ text-align: center; font-size: 10.6pt; margin: 0 0 2mm; }}
h2 {{ font-size: 12.0pt; font-weight: 700; margin: 5.5mm 0 2.2mm; page-break-after: avoid; }}
h3 {{ font-size: 10.6pt; font-weight: 700; margin: 4.5mm 0 1.8mm; page-break-after: avoid; }}
p {{ margin: 0 0 2.5mm; text-align: justify; hyphens: auto; orphans: 2; widows: 2; }}
ol, ul {{ margin: 1.5mm 0 3mm; padding-left: 6mm; }}
li {{ margin-bottom: 1.1mm; text-align: justify; }}
code {{ font-family: 'Consolas', 'DejaVu Sans Mono', monospace; font-size: 8.8pt; color: #1a1a1a; }}
figure {{ margin: 4mm 0 4.5mm; page-break-inside: avoid; text-align: center; }}
img {{ width: 97%; display: block; margin: 0 auto; }}
figcaption {{ font-size: 9.1pt; margin: 2mm 3mm 0; text-align: left; color: #222; }}
.tblwrap {{ page-break-inside: avoid; margin: 4.2mm 0 4.8mm; }}
.tcap {{ font-size: 9.1pt; margin: 0 1mm 1.8mm; text-align: left; color: #222; }}
table {{
  border-collapse: collapse; width: 100%;
  font-family: 'DejaVu Sans', Arial, sans-serif; font-size: 7.6pt; line-height: 1.26;
  border-top: 1.2pt solid #111; border-bottom: 1.2pt solid #111;
}}
thead {{ display: table-header-group; }}
tr {{ page-break-inside: avoid; break-inside: avoid; }}
th {{
  border-bottom: 0.7pt solid #444; padding: 1.2mm 1.4mm;
  text-align: left; font-weight: 700; vertical-align: bottom; line-height: 1.20;
}}
td {{ padding: 0.9mm 1.4mm; text-align: left; border-bottom: 0.3pt solid #ececec; vertical-align: top; }}
td code {{ font-size: 7.2pt; word-break: break-word; }}
.tbl-t2 table {{ table-layout: fixed; font-size: 7.2pt; line-height: 1.22; }}
.tbl-t2 td code {{ font-size: 6.7pt; }}
.tbl-t2 th:nth-child(1), .tbl-t2 td:nth-child(1) {{ width: 10%; }}
.tbl-t2 th:nth-child(2), .tbl-t2 td:nth-child(2) {{ width: 34%; }}
.tbl-t2 th:nth-child(3), .tbl-t2 td:nth-child(3) {{ width: 22%; }}
.tbl-t2 th:nth-child(4), .tbl-t2 td:nth-child(4) {{ width: 34%; }}
.refs p {{
  font-size: 8.8pt; line-height: 1.32; padding-left: 6mm;
  text-indent: -6mm; text-align: left; margin-bottom: 1.1mm;
}}
a {{ color: #1f4e8c; text-decoration: none; }}
"""
    html = (
        '<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">'
        '<title>Same Formula, Different Numbers: Formal Verification in Lean 4</title>'
        f"<style>{css}</style></head><body>{body}</body></html>"
    )
    HTML_PATH.write_text(html, encoding="utf-8")
    print(f"Wrote {HTML_PATH} (figures={body.count('<figure>')}, tables={body.count('tblwrap')}, refs={body.count('class=\"refs\"')})")


def render_pdf() -> None:
    if not EDGE_EXE.exists():
        raise FileNotFoundError(f"Edge not found at {EDGE_EXE}")
    if PDF_PATH.exists():
        PDF_PATH.unlink()
    cmd = [
        str(EDGE_EXE),
        "--headless=new",
        "--disable-gpu",
        "--no-pdf-header-footer",
        "--allow-file-access-from-files",
        f"--print-to-pdf={PDF_PATH}",
        HTML_PATH.as_uri(),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not PDF_PATH.exists():
        raise RuntimeError(f"Edge PDF build failed ({res.returncode}): {res.stderr}")
    print(f"Built {PDF_PATH} ({PDF_PATH.stat().st_size:,} bytes)")


def verify_and_preview() -> None:
    import fitz  # PyMuPDF

    if PREVIEW_DIR.exists():
        shutil.rmtree(PREVIEW_DIR)
    PREVIEW_DIR.mkdir(parents=True, exist_ok=True)

    doc = fitz.open(str(PDF_PATH))
    full_text = []
    print(f"PDF page count: {len(doc)}")
    for idx, page in enumerate(doc, 1):
        txt = page.get_text("text").strip()
        assert len(txt) > 0, f"Blank PDF page at page {idx}"
        full_text.append(txt)
        pix = page.get_pixmap(dpi=135)
        pix.save(str(PREVIEW_DIR / f"page_{idx:02d}.png"))
    doc.close()

    joined = "\n".join(full_text)
    # Pass 6 forensic assertions on extracted PDF text
    for must_have in [
        "0009-0006-5503-0604",
        "10 December 2026",
        "Preprint v1.0",
        "23 kernel-checked theorems",
        "2.302585093",
        "1,777.5",
        "6.357",
        "90.1%",
        "62%",
        "481",
        "11.6%",
        "58 of 500",
        "38 to 10",
        "Bansal, S., & Aggarwal, C. (2026)",
        "Figure 1.",
        "Figure 4.",
        "Table 1.",
        "Table 4.",
    ]:
        assert must_have in joined, f"Missing expected string in PDF: {must_have}"
    for must_not in ["hold across every valid input", "permanent guarantee", "F:/", "C:/Users", "NaN"]:
        assert must_not not in joined, f"Forbidden leak in PDF: {must_not}"
    print(f"Pass 6 PDF assertions PASSED! Saved {len(list(PREVIEW_DIR.glob('*.png')))} preview PNGs to {PREVIEW_DIR}")


if __name__ == "__main__":
    build_html()
    render_pdf()
    verify_and_preview()
