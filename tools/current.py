"""Recompute the curve and tangent marks in Figure VI.4 from Construction 5.2."""
from math import acos, cos, pi, sin, sqrt
from pathlib import Path
import re


def probability(t):
    return 64 / 189 * sin(t)**6 * (1 + 4 * cos(t)**2)**2


def rate(t):
    x = cos(t)**2
    return 64 / 189 * (1-x)**2 * (1+4*x) * (5-20*x) * (-2*cos(t)*sin(t))


def check():
    # The drawing uses x = 18 + 126 t / pi and y = 13 + 84 p(t) before scaling the vertical axis.
    text = (Path(__file__).resolve().parents[1] / "figures" / "current.tex").read_text()
    coordinates = text.split("plot coordinates {")[1].split("};")[0]
    samples = re.findall(r"\(([\d.]+),([\d.]+)\)", coordinates)
    expected = [(f"{18+126*k/240:.4f}", f"{13+84*probability(pi*k/240):.5f}") for k in range(241)]
    if samples != expected:
        raise ValueError("Curve samples differ from the plotted solution")
    for theta in (pi/3, 2*pi/3):
        if abs(probability(theta)-4/7) > 1e-13 or abs(rate(theta)) > 1e-13:
            raise ValueError("Incorrect peak value")
    t = acos(sqrt(5/8))
    for theta, sign in [(t, 1), (pi-t, -1)]:
        if abs(probability(theta)-7/32) > 1e-13 or sign*rate(theta) <= 0:
            raise ValueError("Inconsistent crossing")
        if f"{18+126*theta/pi:.5f}/{sign}/" not in text:
            raise ValueError("Incorrect extent mark")
    delta = 4 * 84 * rate(t) * pi / 126
    if text.count(f"*{delta:.4f}") != 2 or "31.375" not in text:
        raise ValueError("Incorrect tangent length or height")
    print("Checked 241 plotted samples, both peaks, the two crossings and opposite tangents to drawing precision")


if __name__ == "__main__":
    check()
