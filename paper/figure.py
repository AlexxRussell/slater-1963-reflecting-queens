"""Vector illustration of the mixed-sign condition. Uses ReportLab 4."""
from pathlib import Path
import reportlab
from reportlab.lib.colors import HexColor as color
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

BASE = Path(__file__).resolve().parent
fonts = Path(reportlab.__file__).parent / "fonts"
pdfmetrics.registerFont(TTFont("Vera", str(fonts / "Vera.ttf")))
pdfmetrics.registerFont(TTFont("Bold", str(fonts / "VeraBd.ttf")))
pdf = Canvas(str(BASE / "mirror.pdf"), pagesize=(460, 140), invariant=True, initialFontName="Vera")
pdf.setAuthor("Alexander J. D. Russell")
pdf.setTitle("A reflected attack on a five by five board")
ink, accent, danger = color("#142E3F"), color("#196659"), color("#AF3C27")
blues = [color("#F6FAFA"), color("#DCE7EB")]
line = color("#8EABB4")


def label(x, y, s, size=8.3, fill=ink, bold=False, center=True):
    pdf.setFont("Bold" if bold else "Vera", size)
    pdf.setFillColor(fill)
    (pdf.drawCentredString if center else pdf.drawString)(x, y, s)


def example(off, word, title):
    bad = word[0] == 1
    left, top, w = off+16, 99, 18
    label(off+5, 130, title, 9.5, danger if bad else accent, True, False)
    for j in range(5):
        label(left+w*(j+.5), top+14, str(j+1))
    for i in range(5):
        label(left-10, top-w*(i+.5)-3, str(i+1))
        for j in range(5):
            pdf.setFillColor(blues[(i+j)%2])
            pdf.rect(left+w*j, top-w*(i+1), w, w, stroke=0, fill=1)
    pdf.setLineWidth(.55)
    pdf.setStrokeColor(line)
    pdf.rect(left, top-5*w, 5*w, 5*w, stroke=1, fill=0)
    pdf.setFillColor(color("#C7DBDE"))
    pdf.rect(left, top+1, 5*w, w/2, stroke=0, fill=1)
    if bad:
        pdf.setLineWidth(1.65)
        pdf.setStrokeColor(danger)
        pdf.line(left+w*.5, top-w*.5, left+w*1.5, top+w*.5)
        pdf.line(left+w*1.5, top+w*.5, left+w*4.5, top-w*2.5)
        pdf.setFillColor(danger)
        pdf.circle(left+w*1.5, top+w*.5, 2.3, stroke=0, fill=1)
    for j, head in enumerate(("a(i)", "a(i)−i", "a(i)+i")):
        label(left+107+32*j, top+6, head, 8.45, ink, True)
    for i, y in enumerate(word, 1):
        mid = top-w*(i-.5)
        pdf.setFillColor(danger if bad and i in (1,3) else ink if bad else accent)
        pdf.circle(left+w*(y-.5), mid, 4.6, stroke=0, fill=1)
        for j, num in enumerate((5+y, 5+y-i, 5+y+i)):
            conflict = j > 0 and bad and num == 7
            if conflict:
                pdf.setFillColor(color("#F8E7E0"))
                pdf.roundRect(left+97+32*j, mid-7, 20, 14, 2, stroke=0, fill=1)
            label(left+107+32*j, mid-3, str(num), 9, danger if conflict else ink, conflict)


example(0, [1,3,5,2,4], "A   A reflected attack")
example(239, [3,5,2,4,1], "B   All ten labels are distinct")
pdf.showPage()
pdf.save()
