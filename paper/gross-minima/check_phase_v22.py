"""Exact finite checks for the phase in off-diagonal-v22.md.

Run: python -I -B -S paper/gross-minima/check_phase_v22.py
This tests the displayed algebra, not the asymptotic estimates. The parser
accepts only the notation below and fails on an unrecognized rewrite.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def coefficient(text, pattern):
    """Read a signed coefficient of the form +/- q^i/(n q^j s)."""
    matches = re.findall(pattern, text)
    require(len(matches) == 1, f"Expected one displayed term matching {pattern}")
    sign, top, number, bottom = matches[0]

    def value(q, s):
        return F((-1 if sign == "-" else 1) * (q if top else 1),
                 int(number) * (q if bottom else 1) * s)

    return value


def read_formulas():
    text = "".join(Path(__file__).with_name("off-diagonal-v22.md")
                   .read_text(encoding="utf-8").split())
    for snippet in (r"L=(sU^2/q)C^{-1}", "y=Um/(2q)", "L^{-1}y=Cm/(2sU)",
                    "u=u_0+qn"):
        require(snippet in text, f"Check the input notation: {snippet}")
    square = coefficient(text, r"([+-])\\frac\{(q?)m\^tCm\}\{(\d+)(q?)s\}")
    factor = coefficient(text, r"e\(([+-]?)(q?)m\^tCm/\((\d+)(q?)s\)\)")
    linear = coefficient(text, r"e\(([+-]?)(q?)um_1m_2/\((\d+)(q?)s\)\)")
    step = coefficient(text, r"\$([+-]?)(q?)m_1m_2/\((\d+)(q?)s\)\$perstep")
    periods = re.findall(r"\$d=(\d+)\|s\|\$", text)
    require(len(periods) == 2 and len(set(periods)) == 1,
            "Check both occurrences of the common period")
    return square, factor, linear, step, int(periods[0])


def original(a, b, u, q, s, m, U):
    """Evaluate the input phase and solve its stationary equations directly."""
    det = a*b - u*u
    require(det != 0, "Singular test matrix")
    scale = F(s*U*U, q*det)
    h11, h12, h22 = b*scale, -u*scale, a*scale
    y1, y2 = (F(U*k, 2*q) for k in m)
    hdet = h11*h22 - h12*h12
    dx = (h22*y1 - h12*y2) / hdet
    dy = (h11*y2 - h12*y1) / hdet

    def quadratic(x, y):
        return (h11*x*x + 2*h12*x*y + h22*y*y) / 2

    def phase(x, y):
        return quadratic(x, y) - y1*x - y2*y

    return phase, quadratic, dx, dy


def main():
    square, factor, linear, step, period = read_formulas()
    cases = wrong = wrong_mod_one = 0
    indices = product((6, 10, 14), (8, 12), (-3, -1, 1, 3),
                      (1, 2, 3, 8), (-5, -1, 1, 6))
    for a, b, u, q, s in indices:
        U = 3
        context = (a, b, u, q, s)

        def stationary(v, m):
            phase, _, dx, dy = original(a, b, v, q, s, m, U)
            return phase(dx, dy)

        # The formal frequency (1,1) tests the base period even if the
        # finite Gauss sum kills this mode. Other modes can repeat sooner.
        unit = stationary(u+q, (1, 1)) - stationary(u, (1, 1))
        d = period*abs(s)
        require(unit.denominator == d, ("common period", context, unit, d))
        for m in ((0, 0), (0, 3), (2, 0), (1, 2), (-3, 4)):
            i, j = m
            key = context + (m,)
            phase, quadratic, dx, dy = original(a, b, u, q, s, m, U)
            require((dx, dy) == (F(a*i+u*j, 2*s*U), F(u*i+b*j, 2*s*U)),
                    ("stationary point", key))
            norm = a*i*i + 2*u*i*j + b*j*j
            value = phase(dx, dy)
            jump = stationary(u+q, m) - value
            require(value - stationary(0, m) == linear(q, s)*u*i*j,
                    ("linear coefficient", key))
            require(jump == step(q, s)*i*j and (d*jump).denominator == 1,
                    ("step or period", key))
            for x, y in ((0, 0), (-1, 2), (2, -7)):
                delta = phase(x, y) - quadratic(x-dx, y-dy)
                require(delta == value == square(q, s)*norm == factor(q, s)*norm,
                        ("constant", key, (x, y), delta, factor(q, s)*norm))
                # Negative control: keep q in the numerator, as in the
                # earlier erroneous display. Compare before clearing factors.
                error = delta - F(-q*norm, 8*s)
                wrong += error != 0
                wrong_mod_one += error.denominator != 1
                cases += 1

    require(wrong_mod_one > 0, "Negative control missed the q error")
    print(f"PASS: {cases} exact phase checks, including shift and period")
    print(f"Negative control: {wrong} mismatches, {wrong_mod_one} modulo one")


if __name__ == "__main__":
    main()
