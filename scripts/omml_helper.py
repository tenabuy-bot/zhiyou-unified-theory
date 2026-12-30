#!/usr/bin/env python3
r"""
Convert LaTeX math ($...$ and $$...$$) into native Microsoft Word / WPS Office
OMML (<m:oMath> / <m:oMathPara>) equations using latex2mathml + Microsoft Office MML2OMML.XSL.

Ensures:
  - 0 leaked raw LaTeX backslashes (normalizes \arg -> \operatorname{arg}, etc.)
  - Proper East Asian font fallback (Microsoft YaHei) + Cambria Math inside every <m:r>
    so Chinese subscripts/labels inside equations render crisply in both WPS & Word.
"""
import pathlib
import re
import latex2mathml.converter
from lxml import etree
from docx.oxml import parse_xml

M_NS = "http://schemas.openxmlformats.org/officeDocument/2006/math"
W_NS = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"

XSL_CANDIDATES = [
    pathlib.Path(r"C:\Program Files\Microsoft Office\root\Office16\MML2OMML.XSL"),
    pathlib.Path(r"C:\Program Files (x86)\Microsoft Office\root\Office16\MML2OMML.XSL"),
    pathlib.Path(r"C:\Program Files\Microsoft Office\Office16\MML2OMML.XSL"),
]

_XSL_TRANSFORM = None


def _get_xslt():
    global _XSL_TRANSFORM
    if _XSL_TRANSFORM is None:
        for cand in XSL_CANDIDATES:
            if cand.exists():
                _XSL_TRANSFORM = etree.XSLT(etree.parse(str(cand)))
                break
        if _XSL_TRANSFORM is None:
            raise FileNotFoundError("MML2OMML.XSL not found in standard Office directories.")
    return _XSL_TRANSFORM


def normalize_latex(tex: str) -> str:
    s = tex.strip()
    # Fix known minor latex2mathml quirks so 0 raw backslashes leak
    s = re.sub(r"\\arg\s*\\max", r"\\operatorname{arg\\,max}", s)
    s = re.sub(r"\\arg\s*\\min", r"\\operatorname{arg\\,min}", s)
    s = re.sub(r"(?<!\\)\\arg\b", r"\\operatorname{arg}", s)
    # Strip leading/trailing blockquote artifacts if any
    s = re.sub(r"^\s*>\s*", "", s, flags=re.MULTILINE)
    return s.strip()


def _style_omml_fonts(omml_root, font_size_half_pt: str = "21"):
    """Inject Cambria Math + Microsoft YaHei font properties on every <m:r> for crisp WPS/Word display."""
    for mr in omml_root.xpath(".//*[local-name()='r']"):
        if mr.tag != f"{{{M_NS}}}r":
            continue
        w_rpr = mr.find(f"{{{W_NS}}}rPr")
        if w_rpr is None:
            w_rpr = etree.Element(f"{{{W_NS}}}rPr")
            # Insert after m:rPr if present, else at index 0
            m_rpr = mr.find(f"{{{M_NS}}}rPr")
            if m_rpr is not None:
                idx = list(mr).index(m_rpr) + 1
                mr.insert(idx, w_rpr)
            else:
                mr.insert(0, w_rpr)
        rfonts = w_rpr.find(f"{{{W_NS}}}rFonts")
        if rfonts is None:
            rfonts = etree.SubElement(w_rpr, f"{{{W_NS}}}rFonts")
        rfonts.set(f"{{{W_NS}}}ascii", "Cambria Math")
        rfonts.set(f"{{{W_NS}}}hAnsi", "Cambria Math")
        rfonts.set(f"{{{W_NS}}}cs", "Cambria Math")
        rfonts.set(f"{{{W_NS}}}eastAsia", "Microsoft YaHei")
        if w_rpr.find(f"{{{W_NS}}}sz") is None:
            sz = etree.SubElement(w_rpr, f"{{{W_NS}}}sz")
            sz.set(f"{{{W_NS}}}val", font_size_half_pt)


def _fix_empty_nary_bodies(omml_root):
    """Move following operand siblings into empty <m:e/> inside <m:nary> so Word/WPS
    renders crisp textbook integrals/summations with ZERO dotted placeholder boxes."""
    stop_ops = {"=", "+", "-", "−", ",", ";", "≤", "≥", "<", ">", "≈", "→", "⟹"}
    for nary in list(omml_root.xpath(".//*[local-name()='nary']")):
        if nary.tag != f"{{{M_NS}}}nary":
            continue
        me = nary.find(f"{{{M_NS}}}e")
        if me is None or len(me) > 0:
            continue
        parent = nary.getparent()
        if parent is None:
            continue
        siblings = list(parent)
        idx = siblings.index(nary)
        for sib in siblings[idx + 1:]:
            # Stop if sibling is a top-level binary relation/separator run
            if sib.tag == f"{{{M_NS}}}r":
                mt = sib.find(f"{{{M_NS}}}t")
                if mt is not None and (mt.text or "").strip() in stop_ops:
                    break
            parent.remove(sib)
            me.append(sib)


def latex_to_omml_element(tex: str, display: bool = False, base_pt: float = 10.5):
    """Return a python-docx compatible OXML element (<m:oMath> or <m:oMathPara>)."""
    clean = normalize_latex(tex)
    mml = latex2mathml.converter.convert(clean)
    xsl = _get_xslt()
    omath = xsl(etree.fromstring(mml.encode("utf-8"))).getroot()
    _fix_empty_nary_bodies(omath)
    half_pt = str(int(round(base_pt * 2)))
    _style_omml_fonts(omath, font_size_half_pt=half_pt)

    if display:
        para = etree.Element(f"{{{M_NS}}}oMathPara", nsmap={"m": M_NS, "w": W_NS})
        para.append(omath)
        xml_str = etree.tostring(para, encoding="unicode")
    else:
        xml_str = etree.tostring(omath, encoding="unicode")
    return parse_xml(xml_str)


def append_inline_omml(paragraph, tex: str, base_pt: float = 10.5) -> bool:
    try:
        el = latex_to_omml_element(tex, display=False, base_pt=base_pt)
        paragraph._p.append(el)
        return True
    except Exception:
        return False


def append_display_omml(paragraph, tex: str, base_pt: float = 11.0) -> bool:
    try:
        el = latex_to_omml_element(tex, display=True, base_pt=base_pt)
        paragraph._p.append(el)
        return True
    except Exception:
        return False
