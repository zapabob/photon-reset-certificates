"""Render supplement.md using Python 3.12 and reportlab 4.4.4.

Only the short Markdown subset used in the manuscript is supported.
Use a new output path. No local system font or network request is needed.
"""
import argparse
from html import escape
from pathlib import Path
import re

import reportlab
from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph, Table, TableStyle

ROOT = Path(__file__).resolve().parent
W, H = A4
L = 52
R = W - L
D = R - L
INK = colors.HexColor("#14324B")
BODY = colors.HexColor("#1B2735")
TEAL = colors.HexColor("#00685F")
PALE = colors.HexColor("#E7F4F1")
RULE = colors.HexColor("#B6C9CD")
FAINT = colors.HexColor("#F0F5F7")
TITLE = "When Can an Optimal Placement Plan Be Reused?"


def fonts():
    for font, filename in [("V", "Vera"), ("VB", "VeraBd"),
                           ("VI", "VeraIt"), ("VBI", "VeraBI")]:
        src = Path(reportlab.__file__).parent / "fonts" / f"{filename}.ttf"
        pdfmetrics.registerFont(TTFont(font, str(src)))
    pdfmetrics.registerFontFamily("V", normal="V", bold="VB", italic="VI", boldItalic="VBI")


def para(text, font="Times-Roman", size=11.8, line=16.1, color=BODY, align=0):
    text = escape(text, quote=False)
    text = re.sub(r"\[([^]]+)\]\((https://[^)]+)\)",
                  r'<link href="\2" color="#00685F"><u>\1</u></link>', text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", text)
    text = re.sub(r"\*([^*]+)\*", r"<i>\1</i>", text)
    if font == "Times-Roman":
        text = re.sub(r"([≤≥≠])", r'<font name="V">\1</font>', text)
    style = ParagraphStyle("line", fontName=font, fontSize=size, leading=line,
                           textColor=color, alignment=align, splitLongWords=False)
    return Paragraph(text, style)


def grid(markdown):
    rows = [line.strip("|").split("|") for line in markdown.splitlines()]
    del rows[1]
    cols = len(rows[0])
    widths = {5: [0.222, 0.17, 0.139, 0.139, 0.33],
              4: [0.215, 0.215, 0.192, 0.378],
              3: [0.245, 0.353, 0.402]}[cols]
    content = [[para(c.strip(), "VB" if not i else "V", 8.8, 11.8,
                     colors.white if not i else BODY) for c in row]
               for i, row in enumerate(rows)]
    table = Table(content, [v * D for v in widths])
    table.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), INK),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [FAINT, colors.white]),
        ("LINEBELOW", (0, -1), (-1, -1), 0.55, RULE),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("LEFTPADDING", (0, 0), (-1, -1), 8),
        ("RIGHTPADDING", (0, 0), (-1, -1), 6),
        ("TOPPADDING", (0, 0), (-1, -1), 4.3),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 4.3),
    ]))
    return table


def page(c, source, index, count):
    c.bookmarkPage(f"page{index}")
    c.addOutlineEntry(source.splitlines()[0][2:], f"page{index}")
    c.setFillColor(TEAL)
    c.setFont("VB", 8.4)
    c.drawString(L, H-34, "PLACEMENT CERTIFICATES    /    TECHNICAL SUPPLEMENT")
    c.setFont("V", 8.5)
    c.drawRightString(R, H-34, "Revision 1    ·    13 December 2026")
    c.setStrokeColor(RULE)
    c.setLineWidth(0.6)
    c.line(L, H-44, R, H-44)
    c.line(L, 43, R, 43)
    c.setFont("V", 8.5)
    c.setFillColor(INK)
    c.drawString(L, 27, "Ryo Minegishi    ·    Independent Researcher    ·    CC BY 4.0")
    c.drawRightString(R, 27, f"{index:02d}    /    {count:02d}")
    y = H - 61
    for j, block in enumerate(source.strip().split("\n\n")):
        inset, before, after = 0, 0, 9
        if block.startswith("# "):
            p = para(block[2:], "VB", 23 if index == 1 else 18, 26 if index == 1 else 23, INK)
            after = 12
        elif block.startswith("## "):
            p = para(block[3:], "VB", 12.2, 16.5, TEAL)
            before, after = (0 if j == 1 else 7), 5
        elif index == 1 and j == 1:
            p = para(block, "V", 9.4, 13.4, INK)
            after = 15
        elif block.startswith("|"):
            p = grid(block)
            before, after = 2, 12
        elif block.startswith("> "):
            p = para(block[2:], "V", 10.4, 14, INK, TA_CENTER)
            inset, before, after = 11, 0, 11
        else:
            p = para(block)
        y -= before
        _, height = p.wrap(D - 2*inset, H)
        if inset:
            c.setFillColor(PALE)
            c.rect(L, y-height-16, D, height+16, stroke=0, fill=1)
            c.setFillColor(TEAL)
            c.rect(L, y-height-16, 3, height+16, stroke=0, fill=1)
            y -= 8
        y -= height
        p.drawOn(c, L+inset, y)
        y -= after + (8 if inset else 0)
    print(f"Page {index}   bottom after spacing {y:.1f} pt")
    if y < 44:
        raise ValueError(f"Page {index} exceeds the text area")
    c.showPage()


def build(path):
    fonts()
    pages = (ROOT / "supplement.md").read_text(encoding="utf-8").strip().split("\n---\n")
    with path.open("xb") as out:
        c = Canvas(out, pagesize=A4, invariant=1, pageCompression=1)
        c.setTitle(TITLE)
        c.setAuthor("Ryo Minegishi")
        c.setSubject("Technical supplement, revision 1, 13 December 2026")
        for i, text in enumerate(pages, 1):
            page(c, text.strip(), i, len(pages))
        c.save()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    build(cli.parse_args().output)
