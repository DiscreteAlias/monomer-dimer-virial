"""Optional vector illustration. The proof has no plotting dependencies.
Install ReportLab and DejaVu Sans. Run python3 -B figure.py from the
supplement directory. Set FIG_FONT_DIR to override the Linux font path.
"""
from pathlib import Path
from math import atan2, tau
import os
import check

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont


def traces():
    result = {}
    for key, entry in check.DATA.items():
        pieces = check.certify(key)
        target = entry[3]
        result[key] = [[((r[2].x-target.x)/check.Q, (r[2].y-target.y)/check.Q,
                         r[2].r/check.Q, (r[0]+0.5)/r[1]) for r in piece]
                       for piece in pieces[:4]]
    return result


def draw(data):
    fonts = Path(os.environ.get("FIG_FONT_DIR", "/usr/share/fonts/truetype/dejavu"))
    for name, suffix in (("Reg", ""), ("Bold", "-Bold")):
        pdfmetrics.registerFont(TTFont(name, fonts / ("DejaVuSans"+suffix+".ttf")))
    dest = Path(__file__).resolve().parents[1] / "contours.pdf"
    c = Canvas(str(dest), pagesize=(445, 214), invariant=1, pdfVersion=(1, 4),
               initialFontName="Reg")
    c.setTitle("Enclosure centers and accumulated argument")
    c.setAuthor("Lunars Research")
    ink, muted, grid, edge = map(HexColor, ("#162F44", "#435C6C", "#D9E2E6", "#90A6B0"))
    blue, teal, cross = map(HexColor, ("#234D86", "#02796E", "#B93D16"))

    def label(x, y, t, size=7.5, font="Reg", color=muted, right=False):
        c.setFont(font, size)
        c.setFillColor(color)
        (c.drawRightString if right else c.drawCentredString)(x, y, t)

    def line(x, y, u, v, color=grid, width=.38):
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.line(x, y, u, v)

    def plot(points):
        for half, color in enumerate((blue, teal)):
            c.setLineWidth(1.22)
            c.setLineJoin(1)
            c.setLineCap(1)
            c.setStrokeColor(color)
            if half:
                c.setDash([2.5, 1.8], 0)
            path = c.beginPath()
            path.moveTo(*points[half][0])
            for z in points[half][1:]:
                path.lineTo(*z)
            c.drawPath(path)
            c.setDash([])

    for i, (name, header, step, extent) in enumerate(
            [("S3", "S₃   ·   dimension 4", 20, 25),
             ("H", "H   ·   dimension 6", 15, 20),
             ("S4", "S₄   ·   dimension 6", 10, 12)]):
        l = 21+i*149
        w = 117
        cx, cy = l+w/2, 134.5
        h = w/2
        scale = h/extent
        label(cx, 204.5, header, 8.9, "Bold", ink)
        for tick in (-step, 0, step):
            level = tick*scale
            t = str(tick).replace("-", "−")
            col = edge if not tick else grid
            line(cx+level, cy-h, cx+level, cy+h, col)
            line(l, cy+level, l+w, cy+level, col)
            label(cx+level, cy-h-9, t)
            label(l-3, cy+level-2.6, t, right=True)
        c.setStrokeColor(grid)
        c.setLineWidth(.48)
        c.rect(l, cy-h, w, w)
        parts = data[name]
        pts = [(complex(x, y), (j+t)/4) for j, part in enumerate(parts)
               for x, y, _, t in part]
        pts.append((pts[0][0], 1+pts[0][1]))
        ang = [0.]
        for (a, u), (b, v) in zip(pts, pts[1:]):
            d = b/a
            ang.append(ang[-1]+atan2(d.imag, d.real)/tau)
        assert abs(ang[-1]-2) < 1e-8
        cut = sum(map(len, parts[:2]))
        def split(z):
            return (z[:cut+1], z[cut:])
        plot(split([(cx+1000*scale*z.real, cy+1000*scale*z.imag) for z, _ in pts]))
        for s in (1, -1):
            line(cx-2.1, cy+s*2.1, cx+2.1, cy-s*2.1, cross, 1.15)
        c.setFillColor(blue)
        a = pts[0][0]*1000*scale
        c.circle(cx+a.real, cy+a.imag, 1.9, stroke=0, fill=1)
        for q in range(5):
            x = l+q*w/4
            line(x, 12, x, 55, grid)
            if q % 2 == 0:
                label(x, 1.8, ("0", "½", "1")[q//2])
        for q in range(3):
            y = 12+21.5*q
            line(l, y, l+w, y, grid if q == 1 else edge)
            label(l-3, y-2.5, str(q), right=True)
        t0 = pts[0][1]
        plot(split([(l+w*(t-t0), 12+21.5*a) for (z, t), a in zip(pts, ang)]))
    c.save()


if __name__ == "__main__":
    draw(traces())
