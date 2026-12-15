"""Finite checks with exact probabilities and numerical amplitudes."""
from cmath import exp
from fractions import Fraction as Q
from itertools import product
from math import comb, log, pi, sin, sqrt, tan

SIGNS = (-1, 1)
ROOT2 = sqrt(2)
TAU = pi / log(3 + 2 * ROOT2)


def close(a, b, tol=2e-11):
    if abs(a - b) > tol:
        raise AssertionError((a, b))


def phase(bias, extent):
    """Coherence multiplier for the Z family, with the supported convention."""
    if abs(bias) == 1:
        return 1
    return exp(1j * extent * log((1 + bias) / (1 - bias)))


def repeated_word():
    # Theorem 2.4. Keep an unnormalised amplitude for every record. Apply the
    # same recomputed native unitary to them all before the next X write.
    def norm(v):
        return sum(abs(a)**2 for a in v)

    for phi in (0, 0.21, 1.02, pi/2, 2.12, pi, 2*pi-0.21, 2*pi-1.02):
        e = exp(1j*phi)

        def g(v):
            a, b = v
            return ((a + b*e.conjugate())/ROOT2, (a*e - b)/ROOT2)

        branches = {(): (1,0)}
        c = x = e.real
        for j in range(8):
            bias = sum(sum((a.conjugate()*b).real for a,b in zip(v,g(v)))
                       for v in branches.values())
            phase_half = exp(0.5j * TAU * log((1+bias)/(1-bias)))
            if j:
                r = c*x/ROOT2
                flip = (1-c*c/2)*sin(TAU/2*log((1+r)/(1-r)))**2
                close(bias, r)
                x *= 1-2*flip
            nxt = {}
            for w, v in branches.items():
                a,b = (phase_half.real*i + 1j*phase_half.imag*l for i,l in zip(v,g(v)))
                for sign in SIGNS:
                    amp = (a+sign*b)/2
                    nxt[w+(sign,)] = (amp,sign*amp)
                    pr = (flip if sign != w[-1] else 1-flip) if j else (1+sign*c)/2
                    close(2*abs(amp)**2, pr*norm(v))
            branches = nxt
            close(sum(norm(v) for v in branches.values()),1)
            close(sum(w[-1]*norm(v) for w,v in branches.items()),x)
    u = 2*ROOT2*0.05**2
    bound = (TAU/2*log((1+u)/(1-u)))**2
    assert bound < 0.00016
    print(f"Theorem 2.4 · all eight-bit histories for eight phases, flip bound {bound:.9f}")


def run():
    repeated_word()


if __name__ == "__main__":
    run()
