#!/usr/bin/env python3
"""
Build publication-grade bilingual academic preprints (.docx with native Word OMML
math + vector-math .pdf via local Microsoft Word Office 16 COM) for:
  - paper/Zhiyou_Unified_Theory_v9.0_Preprint_EN.md  -> .docx & .pdf
  - paper/Zhiyou_Unified_Theory_v9.0_Preprint_CN.md  -> .docx & .pdf

Verifies strictly before PDF conversion:
  - 100% native OMML equations (<m:oMath> / <m:oMathPara>), 0 conversion fallbacks
  - 0 leaked raw LaTeX tokens in <w:t> or <m:t>
  - 7/7 high-DPI figures embedded from figures/
  - Plan 1 binary Word Core Metadata (Author: Wei Xiong (熊巍))
"""
import os
import re
import sys
import zipfile
import subprocess
import pathlib
from xml.etree import ElementTree as ET

from docx import Document
from docx.shared import Inches, Pt, RGBColor
from docx.enum.text import WD_ALIGN_PARAGRAPH
from docx.enum.table import WD_TABLE_ALIGNMENT, WD_ALIGN_VERTICAL
from docx.oxml import OxmlElement, parse_xml
from docx.oxml.ns import qn, nsdecls

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
ROOT_DIR = SCRIPTS_DIR.parent
PAPER_DIR = ROOT_DIR / "paper"
FIG_DIR = ROOT_DIR / "figures"

sys.path.insert(0, str(SCRIPTS_DIR))
import omml_helper  # noqa: E402

NAVY = RGBColor(0x1B, 0x36, 0x5D)
SLATE = RGBColor(0x2B, 0x54, 0x7E)
TEXT_DARK = RGBColor(0x1F, 0x29, 0x37)
MUTED = RGBColor(0x52, 0x60, 0x6D)
CODE_FG = RGBColor(0x88, 0x13, 0x37)

LATEX_LEAK_RE = re.compile(
    r"\\(?:frac|sum|int|alpha|beta|gamma|Delta|theta|lambda|tau|eta|Omega|"
    r"mathcal|mathrm|text|operatorname|xrightarrow|ge\b|le\b|neq|approx|"
    r"times|cdot|forall|exists|neg|land|lor|arg|bigl|bigr|ln\b|log_)"
)


def set_cell_shading(cell, hex_color: str):
    tcPr = cell._tc.get_or_add_tcPr()
    shd = parse_xml(f'<w:shd {nsdecls("w")} w:fill="{hex_color}"/>')
    tcPr.append(shd)


def set_cell_margins(cell, top=80, bottom=80, left=110, right=110):
    tcPr = cell._tc.get_or_add_tcPr()
    tcMar = OxmlElement("w:tcMar")
    for side, val in (("top", top), ("bottom", bottom), ("left", left), ("right", right)):
        node = OxmlElement(f"w:{side}")
        node.set(qn("w:w"), str(val))
        node.set(qn("w:type"), "dxa")
        tcMar.append(node)
    tcPr.append(tcMar)


def set_table_borders(table, color="CBD5E1"):
    tblPr = table._tbl.tblPr
    borders = parse_xml(
        f'<w:tblBorders {nsdecls("w")}>'
        f'  <w:top w:val="single" w:sz="6" w:space="0" w:color="{color}"/>'
        f'  <w:bottom w:val="single" w:sz="8" w:space="0" w:color="1B365D"/>'
        f'  <w:insideH w:val="single" w:sz="4" w:space="0" w:color="{color}"/>'
        f'  <w:left w:val="none"/>'
        f'  <w:right w:val="none"/>'
        f'  <w:insideV w:val="none"/>'
        f"</w:tblBorders>"
    )
    tblPr.append(borders)


def set_paragraph_bottom_border(paragraph, color="D0D7DE", sz="6"):
    pPr = paragraph._p.get_or_add_pPr()
    pBdr = parse_xml(
        f'<w:pBdr {nsdecls("w")}>'
        f'  <w:bottom w:val="single" w:sz="{sz}" w:space="4" w:color="{color}"/>'
        f"</w:pBdr>"
    )
    pPr.append(pBdr)


def set_blockquote_style(paragraph, fill="F0F4F8", border="1B365D"):
    pPr = paragraph._p.get_or_add_pPr()
    pBdr = parse_xml(
        f'<w:pBdr {nsdecls("w")}>'
        f'  <w:left w:val="single" w:sz="20" w:space="10" w:color="{border}"/>'
        f'  <w:top w:val="single" w:sz="4" w:space="6" w:color="{fill}"/>'
        f'  <w:bottom w:val="single" w:sz="4" w:space="6" w:color="{fill}"/>'
        f'  <w:right w:val="single" w:sz="4" w:space="8" w:color="{fill}"/>'
        f"</w:pBdr>"
    )
    shd = parse_xml(f'<w:shd {nsdecls("w")} w:fill="{fill}"/>')
    pPr.append(pBdr)
    pPr.append(shd)


def set_codeblock_style(paragraph, fill="F6F8FA", border="D0D7DE"):
    pPr = paragraph._p.get_or_add_pPr()
    pBdr = parse_xml(
        f'<w:pBdr {nsdecls("w")}>'
        f'  <w:left w:val="single" w:sz="6" w:space="8" w:color="{border}"/>'
        f'  <w:top w:val="single" w:sz="6" w:space="6" w:color="{border}"/>'
        f'  <w:bottom w:val="single" w:sz="6" w:space="6" w:color="{border}"/>'
        f'  <w:right w:val="single" w:sz="6" w:space="8" w:color="{border}"/>'
        f"</w:pBdr>"
    )
    shd = parse_xml(f'<w:shd {nsdecls("w")} w:fill="{fill}"/>')
    pPr.append(pBdr)
    pPr.append(shd)


def style_run(run, is_cn: bool, size_pt: float = 10.0, bold: bool = False,
              italic: bool = False, color: RGBColor = TEXT_DARK, mono: bool = False):
    run.bold = bold
    run.italic = italic
    run.font.size = Pt(size_pt)
    run.font.color.rgb = color
    if mono:
        run.font.name = "Consolas"
        rPr = run._r.get_or_add_rPr()
        rFonts = rPr.find(qn("w:rFonts"))
        if rFonts is None:
            rFonts = OxmlElement("w:rFonts")
            rPr.insert(0, rFonts)
        rFonts.set(qn("w:ascii"), "Consolas")
        rFonts.set(qn("w:hAnsi"), "Consolas")
        rFonts.set(qn("w:eastAsia"), "Microsoft YaHei")
    else:
        ascii_font = "Georgia" if not is_cn else "Times New Roman"
        ea_font = "Microsoft YaHei"
        run.font.name = ascii_font
        rPr = run._r.get_or_add_rPr()
        rFonts = rPr.find(qn("w:rFonts"))
        if rFonts is None:
            rFonts = OxmlElement("w:rFonts")
            rPr.insert(0, rFonts)
        rFonts.set(qn("w:ascii"), ascii_font)
        rFonts.set(qn("w:hAnsi"), ascii_font)
        rFonts.set(qn("w:eastAsia"), ea_font)


def add_page_number_fields(paragraph, is_cn: bool):
    paragraph.alignment = WD_ALIGN_PARAGRAPH.CENTER

    def add_text(txt):
        r = paragraph.add_run(txt)
        style_run(r, is_cn, size_pt=8.5, color=MUTED)

    def add_field(instr):
        r1 = paragraph.add_run()
        style_run(r1, is_cn, size_pt=8.5, color=MUTED)
        fld_begin = OxmlElement("w:fldChar")
        fld_begin.set(qn("w:fldCharType"), "begin")
        r1._r.append(fld_begin)

        r2 = paragraph.add_run()
        style_run(r2, is_cn, size_pt=8.5, color=MUTED)
        instr_el = OxmlElement("w:instrText")
        instr_el.set(qn("xml:space"), "preserve")
        instr_el.text = f" {instr} "
        r2._r.append(instr_el)

        r3 = paragraph.add_run()
        style_run(r3, is_cn, size_pt=8.5, color=MUTED)
        fld_sep = OxmlElement("w:fldChar")
        fld_sep.set(qn("w:fldCharType"), "separate")
        r3._r.append(fld_sep)

        r4 = paragraph.add_run("1")
        style_run(r4, is_cn, size_pt=8.5, color=MUTED)

        r5 = paragraph.add_run()
        style_run(r5, is_cn, size_pt=8.5, color=MUTED)
        fld_end = OxmlElement("w:fldChar")
        fld_end.set(qn("w:fldCharType"), "end")
        r5._r.append(fld_end)

    if is_cn:
        add_text("第 ")
        add_field("PAGE")
        add_text(" 页 / 共 ")
        add_field("NUMPAGES")
        add_text(" 页")
    else:
        add_text("Page ")
        add_field("PAGE")
        add_text(" of ")
        add_field("NUMPAGES")


# Tokenize inline markdown: code (`...`), math ($...$), bold (**...**), italic (*...*)
INLINE_TOKEN_RE = re.compile(
    r"(`[^`]+`)"
    r"|(\$(?!\s)(?:\\.|[^$\\])+(?<!\s)\$)"
    r"|(\*\*(?:(?!\*\*).)+\*\*)"
    r"|(\*(?!\s)(?:(?!\*).)+(?<!\s)\*)"
)


def append_rich_inline(paragraph, text: str, is_cn: bool, stats: dict,
                       size_pt: float = 10.0, base_bold: bool = False,
                       base_italic: bool = False, base_color: RGBColor = TEXT_DARK):
    pos = 0
    for m in INLINE_TOKEN_RE.finditer(text):
        if m.start() > pos:
            plain = text[pos:m.start()]
            if plain:
                r = paragraph.add_run(plain)
                style_run(r, is_cn, size_pt=size_pt, bold=base_bold, italic=base_italic, color=base_color)
        code_tok, math_tok, bold_tok, ital_tok = m.groups()
        if code_tok is not None:
            inner = code_tok[1:-1].replace(r"\|", "|")
            r = paragraph.add_run(inner)
            style_run(r, is_cn, size_pt=max(size_pt - 0.8, 8.0), bold=base_bold,
                      italic=False, color=CODE_FG if base_color == TEXT_DARK else base_color, mono=True)
        elif math_tok is not None:
            tex = math_tok[1:-1]
            ok = omml_helper.append_inline_omml(paragraph, tex, base_pt=size_pt)
            if ok:
                stats["inline_omml"] += 1
            else:
                stats["fallback"] += 1
                r = paragraph.add_run(tex)
                style_run(r, is_cn, size_pt=size_pt, bold=base_bold, italic=True, color=base_color)
        elif bold_tok is not None:
            inner = bold_tok[2:-2]
            append_rich_inline(paragraph, inner, is_cn, stats, size_pt=size_pt,
                               base_bold=True, base_italic=base_italic, base_color=base_color)
        elif ital_tok is not None:
            inner = ital_tok[1:-1]
            append_rich_inline(paragraph, inner, is_cn, stats, size_pt=size_pt,
                               base_bold=base_bold, base_italic=True, base_color=base_color)
        pos = m.end()

    if pos < len(text):
        tail = text[pos:]
        if tail:
            r = paragraph.add_run(tail)
            style_run(r, is_cn, size_pt=size_pt, bold=base_bold, italic=base_italic, color=base_color)


def split_md_table_row(line: str) -> list[str]:
    """Split a Markdown table row on unescaped '|' only (preserving '\\|')."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith(r"\|"):
        s = s[:-1]
    cells = re.split(r"(?<!\\)\|", s)
    return [c.strip() for c in cells]


def build_single_preprint(md_path: pathlib.Path, docx_path: pathlib.Path, is_cn: bool) -> dict:
    raw = md_path.read_text(encoding="utf-8")
    lines = raw.splitlines()

    doc = Document()

    # Core Metadata (Plan 1 Attribution)
    cp = doc.core_properties
    cp.author = "Wei Xiong (熊巍)"
    cp.title = (
        "秩由统一理论（V9.0 标准欧几里得学术定本）"
        if is_cn
        else "Zhiyou Unified Theory (V9.0 Standard Euclidean Edition)"
    )
    cp.subject = "Book 3 of the Wei Xiong Thought System Trilogy — Independent Deductive Core (Lean 4.36.0 Verified)"
    cp.keywords = (
        "Zhiyou Unified Theory, Wei Xiong, 熊巍秩由统一理论, Bounded Agency, "
        "Thermodynamic Dissipation, Ergodicity, Evolutionary Compensation, OSNL, Lean 4"
    )
    cp.comments = "Original framework initiated March 15, 2026 by Wei Xiong (熊巍). CC BY 4.0 (Manuscript) / MIT (Code)."

    # Page Setup: A4, clean 0.85in / 0.85in margins
    sec = doc.sections[0]
    sec.page_width = Inches(8.27)
    sec.page_height = Inches(11.69)
    sec.top_margin = Inches(0.85)
    sec.bottom_margin = Inches(0.85)
    sec.left_margin = Inches(0.85)
    sec.right_margin = Inches(0.85)
    sec.different_first_page_header_footer = True

    # Running Header (pages 2+)
    hdr_p = sec.header.paragraphs[0]
    hdr_p.alignment = WD_ALIGN_PARAGRAPH.RIGHT
    hdr_txt = (
        "秩由统一理论（V9.0 标准欧几里得学术定本） · 熊巍（Wei Xiong）"
        if is_cn
        else "Zhiyou Unified Theory (V9.0 Standard Euclidean Preprint)  |  Wei Xiong"
    )
    hr = hdr_p.add_run(hdr_txt)
    style_run(hr, is_cn, size_pt=8.2, italic=not is_cn, color=MUTED)
    set_paragraph_bottom_border(hdr_p, color="CBD5E1", sz="4")

    # Footers (Page 1 and Pages 2+)
    add_page_number_fields(sec.first_page_footer.paragraphs[0], is_cn)
    add_page_number_fields(sec.footer.paragraphs[0], is_cn)

    # Normal style defaults
    normal = doc.styles["Normal"]
    normal.font.name = "Times New Roman" if is_cn else "Georgia"
    normal.font.size = Pt(10.0)
    normal.paragraph_format.line_spacing = 1.24 if is_cn else 1.18
    normal.paragraph_format.space_after = Pt(4.5)

    stats = {"inline_omml": 0, "display_omml": 0, "fallback": 0, "figures": 0, "tables": 0}
    in_header_meta = True
    i = 0
    n = len(lines)

    while i < n:
        ln = lines[i]
        stripped = ln.strip()

        if not stripped:
            i += 1
            continue

        # Horizontal rule
        if stripped == "---":
            in_header_meta = False
            i += 1
            continue

        # Figure directive: <!-- FIG: filename.png | Caption -->
        fig_m = re.match(r"^<!--\s*FIG:\s*([^|]+?)\s*\|\s*(.+?)\s*-->$", stripped)
        if fig_m:
            fname = fig_m.group(1).strip()
            caption = fig_m.group(2).strip()
            img_path = FIG_DIR / fname
            assert img_path.exists(), f"Missing figure referenced in preprint: {img_path}"

            p_img = doc.add_paragraph()
            p_img.alignment = WD_ALIGN_PARAGRAPH.CENTER
            p_img.paragraph_format.space_before = Pt(8)
            p_img.paragraph_format.space_after = Pt(2)
            p_img.paragraph_format.keep_with_next = True
            p_img.add_run().add_picture(str(img_path), width=Inches(6.45))

            p_cap = doc.add_paragraph()
            p_cap.alignment = WD_ALIGN_PARAGRAPH.CENTER
            p_cap.paragraph_format.space_before = Pt(1)
            p_cap.paragraph_format.space_after = Pt(9)
            p_cap.paragraph_format.line_spacing = 1.12
            append_rich_inline(p_cap, caption, is_cn, stats, size_pt=8.7, base_italic=not is_cn, base_color=MUTED)
            stats["figures"] += 1
            i += 1
            continue

        # Fenced code block
        if stripped.startswith("```"):
            code_lines = []
            i += 1
            while i < n and not lines[i].strip().startswith("```"):
                code_lines.append(lines[i])
                i += 1
            i += 1  # skip closing ```
            p_code = doc.add_paragraph()
            p_code.paragraph_format.space_before = Pt(4)
            p_code.paragraph_format.space_after = Pt(6)
            p_code.paragraph_format.line_spacing = 1.10
            p_code.paragraph_format.left_indent = Inches(0.15)
            p_code.paragraph_format.right_indent = Inches(0.15)
            set_codeblock_style(p_code)
            r = p_code.add_run("\n".join(code_lines))
            style_run(r, is_cn, size_pt=8.5, color=TEXT_DARK, mono=True)
            continue

        # Display math $$...$$ (single line or multi-line, possibly indented inside a list)
        if stripped.startswith("$$"):
            if stripped.endswith("$$") and len(stripped) > 4:
                tex = stripped[2:-2].strip()
                i += 1
            else:
                buf = [stripped[2:]]
                i += 1
                while i < n and not lines[i].strip().endswith("$$"):
                    buf.append(lines[i])
                    i += 1
                if i < n:
                    end_part = lines[i].strip()[:-2]
                    if end_part:
                        buf.append(end_part)
                    i += 1
                tex = "\n".join(buf).strip()
            p_eq = doc.add_paragraph()
            p_eq.alignment = WD_ALIGN_PARAGRAPH.CENTER
            p_eq.paragraph_format.space_before = Pt(4)
            p_eq.paragraph_format.space_after = Pt(5)
            ok = omml_helper.append_display_omml(p_eq, tex, base_pt=10.5)
            if ok:
                stats["display_omml"] += 1
            else:
                stats["fallback"] += 1
                r = p_eq.add_run(tex)
                style_run(r, is_cn, size_pt=10.0, italic=True)
            continue

        # Headings
        if stripped.startswith("# "):
            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(0)
            p.paragraph_format.space_after = Pt(8)
            p.paragraph_format.line_spacing = 1.18
            p.paragraph_format.keep_with_next = True
            append_rich_inline(p, stripped[2:].strip(), is_cn, stats, size_pt=15.0, base_bold=True, base_color=NAVY)
            set_paragraph_bottom_border(p, color="1B365D", sz="12")
            i += 1
            continue

        if stripped.startswith("## "):
            in_header_meta = False
            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(12)
            p.paragraph_format.space_after = Pt(5)
            p.paragraph_format.keep_with_next = True
            append_rich_inline(p, stripped[3:].strip(), is_cn, stats, size_pt=12.0, base_bold=True, base_color=NAVY)
            set_paragraph_bottom_border(p, color="CBD5E1", sz="6")
            i += 1
            continue

        if stripped.startswith("### "):
            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(8)
            p.paragraph_format.space_after = Pt(3.5)
            p.paragraph_format.keep_with_next = True
            append_rich_inline(p, stripped[4:].strip(), is_cn, stats, size_pt=10.6, base_bold=True, base_color=SLATE)
            i += 1
            continue

        # Blockquote (group consecutive '>' lines)
        if stripped.startswith(">"):
            bq_lines = []
            while i < n and lines[i].strip().startswith(">"):
                bq_lines.append(re.sub(r"^>\s?", "", lines[i].strip()))
                i += 1
            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(5)
            p.paragraph_format.space_after = Pt(6)
            p.paragraph_format.left_indent = Inches(0.18)
            p.paragraph_format.right_indent = Inches(0.12)
            p.paragraph_format.line_spacing = 1.18
            set_blockquote_style(p)
            for idx_bq, bq_ln in enumerate(bq_lines):
                if idx_bq > 0:
                    p.add_run("\n")
                append_rich_inline(p, bq_ln, is_cn, stats, size_pt=9.4, base_color=TEXT_DARK)
            continue

        # Markdown Table
        if stripped.startswith("|") and (i + 1 < n) and re.match(r"^\|\s*:?-+:?\s*\|", lines[i + 1].strip()):
            header_cells = split_md_table_row(lines[i])
            i += 2  # skip header + alignment row
            body_rows = []
            while i < n and lines[i].strip().startswith("|"):
                body_rows.append(split_md_table_row(lines[i]))
                i += 1

            ncols = len(header_cells)
            tbl = doc.add_table(rows=1 + len(body_rows), cols=ncols)
            tbl.alignment = WD_TABLE_ALIGNMENT.CENTER
            tbl.autofit = False
            set_table_borders(tbl)

            # Column width presets for 3-col and 4-col tables (total ~6.55 in)
            if ncols == 4:
                col_widths = [Inches(0.55), Inches(1.25), Inches(3.20), Inches(1.55)]
            elif ncols == 3:
                if "Discipline" in header_cells[0] or "元学科" in header_cells[0]:
                    col_widths = [Inches(1.40), Inches(2.40), Inches(2.75)]
                else:
                    col_widths = [Inches(2.55), Inches(0.85), Inches(3.15)]
            else:
                w_each = Inches(6.55 / ncols)
                col_widths = [w_each] * ncols

            # Header row
            hdr_row = tbl.rows[0]
            trPr = hdr_row._tr.get_or_add_trPr()
            trPr.append(parse_xml(f'<w:tblHeader {nsdecls("w")}/>'))
            trPr.append(parse_xml(f'<w:cantSplit {nsdecls("w")}/>'))
            for c_idx, cell_txt in enumerate(header_cells):
                cell = hdr_row.cells[c_idx]
                cell.width = col_widths[c_idx]
                cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
                set_cell_shading(cell, "1B365D")
                set_cell_margins(cell, top=80, bottom=80, left=90, right=90)
                p_c = cell.paragraphs[0]
                p_c.paragraph_format.space_before = Pt(0)
                p_c.paragraph_format.space_after = Pt(0)
                p_c.paragraph_format.line_spacing = 1.12
                if c_idx == 0 or (ncols == 3 and c_idx == 1 and "Discipline" not in header_cells[0] and "元学科" not in header_cells[0]):
                    p_c.alignment = WD_ALIGN_PARAGRAPH.CENTER
                append_rich_inline(p_c, cell_txt, is_cn, stats, size_pt=8.7, base_bold=True,
                                   base_color=RGBColor(0xFF, 0xFF, 0xFF))

            # Body rows
            for r_idx, row_vals in enumerate(body_rows):
                row = tbl.rows[r_idx + 1]
                r_trPr = row._tr.get_or_add_trPr()
                r_trPr.append(parse_xml(f'<w:cantSplit {nsdecls("w")}/>'))
                is_last_total = (r_idx == len(body_rows) - 1) and ("Total" in row_vals[0] or "合计" in row_vals[0])
                bg = "E8EEF5" if is_last_total else ("F8FAFC" if r_idx % 2 == 1 else "FFFFFF")
                for c_idx in range(ncols):
                    val = row_vals[c_idx] if c_idx < len(row_vals) else ""
                    cell = row.cells[c_idx]
                    cell.width = col_widths[c_idx]
                    cell.vertical_alignment = WD_ALIGN_VERTICAL.CENTER
                    set_cell_shading(cell, bg)
                    set_cell_margins(cell, top=60, bottom=60, left=90, right=90)
                    p_c = cell.paragraphs[0]
                    p_c.paragraph_format.space_before = Pt(0)
                    p_c.paragraph_format.space_after = Pt(0)
                    p_c.paragraph_format.line_spacing = 1.12
                    if (ncols == 4 and c_idx == 0) or (ncols == 3 and c_idx == 1 and "Discipline" not in header_cells[0] and "元学科" not in header_cells[0]):
                        p_c.alignment = WD_ALIGN_PARAGRAPH.CENTER
                    append_rich_inline(p_c, val, is_cn, stats, size_pt=8.5, base_bold=is_last_total)

            p_sp = doc.add_paragraph()
            p_sp.paragraph_format.space_before = Pt(0)
            p_sp.paragraph_format.space_after = Pt(4)
            stats["tables"] += 1
            continue

        # Ordered or unordered list items (including nested)
        list_m = re.match(r"^(\s*)(\*|-|\d+\.)\s+(.*)$", ln)
        if list_m:
            indent_spaces = len(list_m.group(1))
            marker = list_m.group(2)
            body = list_m.group(3).strip()
            p = doc.add_paragraph()
            level = 1 if indent_spaces >= 2 else 0
            p.paragraph_format.left_indent = Inches(0.26 + level * 0.24)
            p.paragraph_format.first_line_indent = Inches(-0.18)
            p.paragraph_format.space_before = Pt(1.5)
            p.paragraph_format.space_after = Pt(3.5)
            p.paragraph_format.line_spacing = 1.22 if is_cn else 1.16
            bullet_str = "•  " if marker in ("*", "-") else f"{marker} "
            rb = p.add_run(bullet_str)
            style_run(rb, is_cn, size_pt=9.8, bold=True, color=NAVY)
            append_rich_inline(p, body, is_cn, stats, size_pt=9.8)
            i += 1
            continue

        # Header metadata lines (compact styling before first ---)
        if in_header_meta:
            p = doc.add_paragraph()
            p.paragraph_format.space_before = Pt(0.5)
            p.paragraph_format.space_after = Pt(2.0)
            p.paragraph_format.line_spacing = 1.15
            append_rich_inline(p, stripped, is_cn, stats, size_pt=9.1, base_color=TEXT_DARK)
            i += 1
            continue

        # Normal paragraph (handle indented continuation lines nicely)
        p = doc.add_paragraph()
        p.paragraph_format.space_before = Pt(1.5)
        p.paragraph_format.space_after = Pt(4.5)
        p.paragraph_format.line_spacing = 1.24 if is_cn else 1.18
        if ln.startswith("  ") and not stripped.startswith("*"):
            p.paragraph_format.left_indent = Inches(0.26)
        append_rich_inline(p, stripped, is_cn, stats, size_pt=9.9)
        i += 1

    doc.save(str(docx_path))

    # Strict XML self-audit on generated .docx
    with zipfile.ZipFile(docx_path, "r") as zf:
        xml_bytes = zf.read("word/document.xml")
        media_imgs = [name for name in zf.namelist() if name.startswith("word/media/")]

    root_el = ET.fromstring(xml_bytes)
    omath_nodes = [el for el in root_el.iter() if el.tag.endswith("}oMath")]
    wt_leaks = []
    mt_leaks = []
    for el in root_el.iter():
        txt = el.text or ""
        if el.tag.endswith("}t") and LATEX_LEAK_RE.search(txt):
            if el.tag.startswith("{http://schemas.openxmlformats.org/officeDocument/2006/math}"):
                mt_leaks.append(txt)
            else:
                wt_leaks.append(txt)

    assert stats["fallback"] == 0, f"OMML conversion fallback detected in {docx_path.name}: {stats}"
    assert len(omath_nodes) > 0, f"No native OMML equations found in {docx_path.name}"
    assert len(wt_leaks) == 0, f"Raw LaTeX leaked in <w:t> of {docx_path.name}: {wt_leaks[:5]}"
    assert len(mt_leaks) == 0, f"Raw LaTeX leaked in <m:t> of {docx_path.name}: {mt_leaks[:5]}"
    assert len(media_imgs) == 7, f"Expected 7 embedded figures in {docx_path.name}, got {len(media_imgs)}"

    stats["xml_omath"] = len(omath_nodes)
    stats["xml_media"] = len(media_imgs)
    stats["wt_leaks"] = len(wt_leaks)
    stats["mt_leaks"] = len(mt_leaks)
    return stats


def convert_docx_to_pdf_word_com(pairs: list[tuple[pathlib.Path, pathlib.Path]]) -> dict[str, int]:
    """Convert .docx files to vector-math PDF via local Microsoft Word Office 16 COM."""
    ps_lines = [
        "$ErrorActionPreference = 'Stop'",
        "$word = New-Object -ComObject Word.Application",
        "$word.Visible = $false",
        "$word.DisplayAlerts = 0",
        "try {",
    ]
    for docx_p, pdf_p in pairs:
        d_str = str(docx_p.resolve()).replace("'", "''")
        p_str = str(pdf_p.resolve()).replace("'", "''")
        ps_lines.extend([
            f"  $doc = $word.Documents.Open('{d_str}', $false, $true)",
            "  try {",
            "    $doc.Fields.Update() | Out-Null",
            "    $pages = $doc.ComputeStatistics(2)",
            f"    $doc.SaveAs2('{p_str}', 17)",
            f"    Write-Output ('PDF_OK|' + '{pdf_p.name}' + '|' + $pages)",
            "  } finally {",
            "    $doc.Close(0)",
            "  }",
        ])
    ps_lines.extend([
        "} finally {",
        "  $word.Quit()",
        "}",
    ])
    ps_script = "\n".join(ps_lines)
    res = subprocess.run(
        ["powershell", "-NoProfile", "-Command", ps_script],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180,
    )
    if res.returncode != 0:
        raise RuntimeError(f"Word COM PDF conversion failed:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")

    page_counts = {}
    for ln in res.stdout.splitlines():
        if ln.startswith("PDF_OK|"):
            _, name, pages = ln.split("|")
            page_counts[name] = int(pages)
    return page_counts


def main():
    targets = [
        (
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_EN.md",
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_EN.docx",
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_EN.pdf",
            False,
        ),
        (
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_CN.md",
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_CN.docx",
            PAPER_DIR / "Zhiyou_Unified_Theory_v9.0_Preprint_CN.pdf",
            True,
        ),
    ]

    pdf_pairs = []
    for md_p, docx_p, pdf_p, is_cn in targets:
        st = build_single_preprint(md_p, docx_p, is_cn=is_cn)
        print(
            f"[PASS] Built {docx_p.name}: oMath={st['xml_omath']} "
            f"(inline={st['inline_omml']}, display={st['display_omml']}), "
            f"fallback={st['fallback']}, w:t_leaks={st['wt_leaks']}, m:t_leaks={st['mt_leaks']}, "
            f"figures={st['xml_media']}/7, tables={st['tables']}"
        )
        pdf_pairs.append((docx_p, pdf_p))

    page_counts = convert_docx_to_pdf_word_com(pdf_pairs)
    for _, pdf_p in pdf_pairs:
        assert pdf_p.exists() and pdf_p.stat().st_size > 100_000, f"PDF missing/too small: {pdf_p}"
        kb = pdf_p.stat().st_size // 1024
        pg = page_counts.get(pdf_p.name, -1)
        print(f"[PASS] Exported {pdf_p.name}: {pg} pages, {kb} KB (vector OMML math + 7 figures)")


if __name__ == "__main__":
    main()
