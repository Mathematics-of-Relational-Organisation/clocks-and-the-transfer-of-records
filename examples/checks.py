"""Checks for the clock measurements, counter and post-reply trials.

Run with Python 3.10 or later. All route calculations are modulo three.
The finite route checks exhaust the stated domains. The matrix calculations
sample the parameters indicated below using floating-point arithmetic.
"""
from cmath import exp
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import cos, cosh, exp as real_exp, lcm, log, pi, sin, sqrt, tanh
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TEXT = (ROOT / "clocks-and-the-transfer-of-records.md").read_text(encoding="utf-8")
SECTION = TEXT.split("### 6.2 ", 1)[1].split("## Conclusion", 1)[0]
ROUTES = dict(re.findall(r"([ABCDFG])&=(\d{14})", SECTION))
SHORT = "0123421241"
STATES = tuple(product(range(3), repeat=5))
BASIS = tuple(tuple(int(i == j) for i in range(5)) for j in range(5))
START = (0, 1, 0, 0, 0)


def check(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def edges(code):
    # Move the printed opening 01 to the end of the lap.
    a = tuple(map(int, code))
    return tuple(zip(a[1:] + a[:1], a[2:] + a[:2]))


def contact(x, edge):
    i, j = edge
    return x[:j] + ((-x[i] - x[j]) % 3,) + x[j + 1:]


def lap(x, code):
    for edge in edges(code):
        x = contact(x, edge)
    return x


def held(x, path):
    for name in path:
        x = lap(x, ROUTES[name])
    return x[0]


def change(x):
    return (x[0] - x[1]) % 3


def certificate(pair, x):
    u, v, w, c, d = x
    if pair == "AB":
        rows = (v - w, u - v)
    else:
        rows = (v - d, -u - v + w + d, -u + v - c + d, -u + v + w + c + d)
    return next((r % 3 for r in rows if r % 3), 0)


def tables():
    # A blank line inside a Markdown table can leave complete data rows
    # typeset as unstructured paragraphs. Check each run outside displays.
    math = False
    rows = []
    for number, line in enumerate(TEXT.splitlines() + [""], 1):
        if line.strip() == "$$":
            math = not math
        if not math and line.startswith("|") and line.endswith("|"):
            rows.append(line)
        elif rows:
            check(len(rows) >= 3 and re.fullmatch(r"[|: -]+", rows[1]),
                  f"Missing table header or rule at line {number - len(rows)}")
            rows.clear()
    check(not math, "Unterminated display")


def histories():
    check(set(ROUTES) == set("ABCDFG") and SHORT in SECTION, "Expected printed routes")
    inverse = {i: {lap(x, code): x for x in STATES} for i, code in ROUTES.items()}
    check(all(len(inv) == 243 for inv in inverse.values()), "Non-bijective route")
    for pair, previous, forms in (
        ("AB", {1}, (0, 0)), ("FG", {1}, (2, 1)),
        ("AC", {1, 2}, (0, 0)), ("GD", {1, 2}, (1, 2)),
    ):
        # A silent cycle adds a value only if there is a finite live witness.
        past = {x: set() for x in STATES}
        while True:
            extended = {}
            for x in STATES:
                answers = set()
                for i in pair:
                    y = inverse[i][x]
                    answers.update({change(y)} if change(y) else past[y])
                extended[x] = answers
            if extended == past:
                break
            past = extended
        check(past[START] == previous, f"Earlier changes for {pair}")
        check(tuple(held(START, i) for i in pair) == forms, f"Next forms for {pair}")
        if pair in ("AB", "FG"):
            for x in STATES:
                f = certificate(pair, x)
                check(past[x] == ({f} if f else set()), f"Certificate at {x} for {pair}")
    check({held(START, p) for p in product("AC", repeat=2)} == {2}, "A/C horizon two")
    check([held(START, p) for p in ("AAA", "CCA")] == [1, 2], "A/C horizon three")
    other = (0, 1, 0, 1, 0)
    check([held(other, p) for p in ("AA", "CA")] == [2, 1], "Second launch")
    print("VI · chapter 6 · four pairs on 243 assignments, earlier changes and next forms")


def orders(length):
    # Each of the nine directed links must occur. Only the closure visits 0.
    links = set(edges(SHORT))

    def extend(path, used):
        if len(path) == length:
            last = (path[-1], 0)
            if last in links and used | {last} == links:
                yield "".join(map(str, path))
            return
        for i, j in sorted(links):
            if path[-1] == i and j:
                yield from extend(path + (j,), used | {(i, j)})

    yield from extend((0, 1), {(0, 1)})


@cache
def columns(code):
    return tuple(lap(x, code) for x in BASIS)


@cache
def pull(row, code):
    return tuple(sum(a*b for a, b in zip(row, col)) % 3 for col in columns(code))


def qualifying_pair(a, b):
    if columns(a) == columns(b):
        return False
    # Each repeated row closes the recurrence for every further choice.
    row, seen = BASIS[0], set()
    while row not in seen:
        seen.add(row)
        if pull(row, a) != pull(row, b):
            return False
        row = pull(row, a)
    return any(any(r[2:]) for r in seen)


def short_menus():
    # A row involving an outside coordinate gives variation at fixed (u,v).
    # One extra role suffices exactly when it covers every such coordinate.
    menu = list(orders(10))
    check(menu == sorted(set(menu)) and len(menu) == 8, "Lexicographic short orders")
    check([menu[i-1] for i in (3, 4, 6)] == ["0123412421", SHORT, "0124123421"],
          "One-based short-order numbers in §§6.2 and 6.4")
    passed = []
    for size in range(1, len(menu) + 1):
        for allowed in combinations(menu, size):
            seen, todo = set(), [BASIS[0]]
            while todo:
                row = todo.pop()
                if row not in seen:
                    seen.add(row)
                    todo.extend(pull(row, code) for code in allowed)
            needed = {j for row in seen for j in (2, 3, 4) if row[j]}
            if len(needed) == 1:
                passed.append((allowed, needed))
    check(passed == [((SHORT,), {2})], "Short-order selection")
    print("VI · chapter 6 · 255 nonempty menus of short orders, only order 4 with role 2 passes")


def return_tests(thirteen):
    """Recover the previous live change by undoing actual contacts in §6.3."""
    block = SECTION.split("**Detecting a return.**", 1)[1].split("\n\n", 1)[0]
    check(SHORT in block and all(code in SECTION for code in thirteen), "Printed return orders")
    live = [x for x in STATES if change(x)]
    check(len(live) == 162, "Live domain")
    for code in (ROUTES["A"], ROUTES["B"], SHORT, *thirteen):
        inverse = {lap(x, code): x for x in STATES}
        disagreements = 0
        for x in live:
            u, v, w, c, d = x
            y = inverse[x]
            if not change(y):
                y = inverse[y]
            check(change(y), "Previous live visit within two laps")
            returns = (change(y) + change(x)) % 3 == 0
            if code in thirteen:
                check(returns == ((u-v+w+c+d) % 3 == 0), "Thirteen-contact return invariant")
            else:
                before = x
                for edge in edges(code)[:-2]:
                    before = contact(before, edge)
                check(edges(code)[-2] == (1, 0) and before[:2] == (u, w), "Forms before delivery")
                check(returns == (u == w), "Return for A, B and order 4")
            disagreements += returns != (u == w)
        check(disagreements == (72 if code in thirteen else 0), "Scope of the equality test")
    print("VI · §6.3 · return tests for five contact orders on all 162 live inputs")


def catalogues():
    counts, successes = [], []
    for length in range(10, 15):
        groups = defaultdict(list)
        for code in orders(length):
            groups[tuple(sorted(edges(code)))].append(code)
        counts.append(sum(map(len, groups.values())))
        for group in groups.values():
            successes.extend((a, b) for a, b in combinations(group, 2) if qualifying_pair(a, b))
    check(counts == [8, 0, 36, 45, 145], "Rooted walk counts")
    check(successes == [("0123424123421", "0124234123421"), (ROUTES["A"], ROUTES["B"])],
          "Qualifying pairs by contact counts")
    return_tests(successes[0])
    fixed = groups[tuple(sorted(edges(ROUTES["A"])))]
    check(len(fixed) == 54 and set(ROUTES.values()) <= set(fixed), "Fixed catalogue")
    records = defaultdict(list)
    for code in fixed:
        bits = []
        for x in (START, (0, 1, 1, 2, 2), (0, 1, 2, 2, 0)):
            for _ in range(3):
                x = lap(x, code)
                bits.append(str(int(x[0] == 1)))
        records["".join(bits)].append(code)
    check(Counter(map(len, records.values())) == {1: 35, 2: 5, 4: 1, 5: 1}, "Nine-bit groups")
    check(records["001000110"] == [ROUTES["A"], ROUTES["B"]], "A/B trials")
    print("VI · chapter 6 · orders of lengths 10–14, both selected pairs and all 54 fixed-count orders")


def renewal():
    initial = [(u, v, w, w, (v + w - u) % 3)
               for u, v, w in product(range(3), repeat=3) if len({u, v, w}) > 1]
    check(len(initial) == 24, "Reset support")
    check(all(lap(x, SHORT) == lap(x, ROUTES["B"]) for x in STATES), "Completed map")
    retained = [sum(lap(x, ROUTES[i]) in initial for x in initial) for i in "AB"]
    check(retained == [6, 24], "Preservation of reset support")
    stages = [initial]
    for edge in edges(SHORT):
        before = stages[-1]
        after = [contact(x, edge) for x in before]
        check(sum(x == y for x, y in zip(before, after)) == 6, f"Fixed inputs at {edge}")
        check(len(set(before) ^ set(after)) == 36, f"Support change at {edge}")
        stages.append(after)
    check(set(stages[-1]) == set(initial), "End of lap")
    for trajectory in zip(*stages):
        u, v, w, _, minus = trajectory[0]
        plus, middle = (v + u - w) % 3, (u + w - v) % 3
        expected = ([(v, w, minus)] * 2 + [(v, v, minus)] + [(v, v, plus)] * 2
                    + [(middle, v, plus)] * 2 + [(middle, v, minus)]
                    + [(w, v, minus)] * 2 + [(u, v, minus)])
        actual = [(x[1], x[3], x[4]) for x in trajectory]
        check(actual == expected, f"Three-role record for {trajectory[0]}")
        for x in trajectory[2:]:
            check((x[3] == x[4]) == (u == w), "Equality test from bc onward")
        e, a, b, _, d = trajectory[-1]
        check((a == d) == (e == b), "New comparison after reply")
    sizes = []
    for i, stage in enumerate(stages):
        pairs = Counter(x[3:] for x in stage)
        check(all(pairs[a, b] == (2 if a == b else 3) for a, b in product(range(3), repeat=2)),
              f"Pair levels at step {i}")
        triples = Counter((x[1], x[3], x[4]) for x in stage)
        levels = {2: 3, 3: 6} if i in (2, 3, 4) else {1: 24}
        check(Counter(triples.values()) == levels, f"Triple levels at step {i}")
        sizes.append(len(triples))
    # The printed table combines successive contacts with identical triples.
    block = SECTION.split("| After | Forms at ", 1)[1].split("\n\n", 1)[0]
    printed = [int(row.split("|")[-2]) for row in block.splitlines()[2:]]
    check(printed == [sizes[i] for i in (0, 2, 3, 5, 7, 8, 10)], "Printed reset counts")
    print("VI · chapter 6 · numbers of occupied triples at the initial reply and after each contact", sizes)


def counters():
    # The squared Fourier coefficients of either value in the worked example.
    weights = [Fraction(i, 7) for i in (4, 2, 1)]
    squares = [Fraction(1, 6), Fraction(1, 2), Fraction(1, 3)]
    p = sum(x*w for x, w in zip(squares, weights))
    r = sum(x*w*w for x, w in zip(squares, weights)) / p
    check(squares[0]*weights[0] + squares[2]*weights[2] == squares[1]*weights[1],
          "Off-diagonal compression")
    check([2*p, 2*r, 2*(r-p), p/r] == [Fraction(4, 7), Fraction(5, 7),
                                         Fraction(1, 7), Fraction(4, 5)], "Counter probabilities")
    # The listed table looks deterministic in either direction. Complete it
    # with a final row and column for unlisted source and report events.
    joint = ((p, 0, 0), (0, p, 0), (r-p, r-p, 1-2*r))
    check(sum(map(sum, joint)) == 1 and min(map(min, joint)) >= 0, "Complete counter law")
    for row, col in zip(joint[:2], zip(*joint)):
        check(sum(row[:2]) == sum(row) == p, "Listed source has full report coverage")
        check(sum(col) == r and sum(col[:2])/sum(col) == Fraction(4, 5)
              and col[2] == Fraction(1, 14), "Reverse coverage fails on each report")
    # For both Fourier orders compare integer exponents modulo the order
    # of the root of unity. The difference must be independent of the row.
    for k in range(1, 8):
        m = 2**k
        for l in range(m):
            for j in range(m):
                n = m - 1 - j
                check((j*l + n*l + l) % m == 0, "Change of index")
                for b in (0, 1):
                    row = 2*j + b
                    check(row == 2*m - 1 - (2*n + 1 - b), "Binary labels")
                    check((row*l - 2*(j*l % m) - b*l) % (2*m) == 0, "Factorisation")
                    check((row*m) % (2*m) == b*m, "Orthogonal complement")
    vector = (1, 1, 1, -1)
    masses = [sum(Fraction((vector[b] + sign*vector[2+b])**2, 8) for b in (0, 1))
              for sign in (1, -1)]
    check(masses == [Fraction(1, 2)] * 2, "Rephased vector")
    print("VI · chapter 1 · two-value registration, seven dyadic refinements and the rephased vector")


def legibility():
    """Compare the geometric sums with the single-sample probability in §1.5."""
    for delta in (0.25, 1.0, 3.0):
        limit = 2*tanh(delta/2)/delta
        last = 1.0
        for k in range(1, 10):
            n = 2**k
            roots = [real_exp(delta*j/n) for j in range(n)]
            direct = sum(roots)**2 / (n * sum(x*x for x in roots))
            closed = tanh(delta/2) / (n*tanh(delta/(2*n)))
            check(abs(direct-closed) < 1e-13 and limit < direct < last, "Dyadic legibility")
            last = direct
    # One elapsed time exchanges both binary counters, at different odd multiples.
    elapsed = pi/log(3)
    errors = []
    for b, multiple in ((1/2, 1), (13/14, 3)):
        gap = log((1+b)/(1-b))
        shortest = pi/gap
        check(abs(multiple*shortest-elapsed) < 1e-13 and abs(exp(1j*gap*elapsed)+1) < 1e-13,
              "Odd multiple of the shortest exchange tick")
        error = (sqrt(1+b)-sqrt(1-b))**2/4  # Wrong X outcome on either receiving vector.
        check(abs(error-(1-1/cosh(pi/(2*shortest)))/2) < 1e-13, "Binary registration error")
        errors.append(error)
    check(errors[0] < errors[1], "An exchange time can give different optimal errors")
    print("VI · §1.5 · 27 dyadic label probabilities and two binary errors at one exchange time")


def recovery_archives():
    """Trace out the recorded signs in Construction 3.3 with and without the sector flag."""
    signs = tuple(product((-1, 1), repeat=2))
    # A coherent input on v,w tests the complex phase of the residual matrix entry.
    active, outside = sqrt(6/7), 1j/sqrt(7)
    z = active * outside.conjugate()
    for theta in (pi/6, pi/2, pi, 2*pi):
        moved = (sqrt(2/3)*exp(2j*theta), exp(1j*theta)/sqrt(3))
        # The matched components of s_be are (1, be)/2. Recovery sends s_be to v.
        pair = {(b, e): (moved[0]+b*e*moved[1])/2 for b, e in signs}
        alpha = (sqrt(2)*exp(2j*theta)+exp(1j*theta))/(2*sqrt(3))
        amplitudes = {(): active}
        for n in range(1, 4):
            amplitudes = {h+(s,): a*pair[s] for h, a in amplitudes.items() for s in signs}
            outside_record = ((-1, -1),)*n
            check(abs(sum(abs(a)**2 for a in amplitudes.values())-6/7) < 1e-13,
                  "Active work population")
            check(len(amplitudes) == 4**n and all(abs(a) > 0 for a in amplitudes.values())
                  and outside_record in amplitudes, "The outside record is also an active history")
            for flag in (True, False):
                v = {(0, h): a for h, a in amplitudes.items()}
                w = {(int(flag), outside_record): outside}
                coherence = sum(a*w.get(key, 0).conjugate() for key, a in v.items())
                expected = 0 if flag else z*alpha**n
                check(abs(coherence-expected) < 1e-13 and (coherence == 0) == flag,
                      "Work coherence after tracing the archive")
    print("VI · §3.3 · both sector encodings at four phases through three rounds")


def charge_sector():
    # Joint values of N1 + N2 and N1 + N3 on the three binary factors.
    states = {(a,b,c) for a,b,c in product(range(2), repeat=3) if a+b == a+c == 1}
    check(states == {(1,0,0), (0,1,1)}, "Joint charge sector")
    print("VI · §2.2 · both source values in the common charge sector")


def clock_reports():
    """Reconstruct the two calibration rows and the withheld reading of Theorem 5.5."""
    F = Fraction
    u = [F(1,10), F(1,2), F(9,10)]
    sine = [F(3,5), F(1), F(3,5)]  # 2 sqrt(u(1-u)) on the first sweep
    rows = []
    for probs in ([(1-t)**2 for t in u], [2*t*(1-t) for t in u], [t*t for t in u]):
        def mean(values):
            return sum(p*x for p,x in zip(probs, values)) / sum(probs)
        a = mean(u)
        b = 1 - a
        d = F(3,10)*mean(sine)
        y = a + (b-a)*F(1,4) + d*F(5,6)
        rows.append((a, b, d, y))
    outer = F(3,10)*F(371,535)
    check(rows == [(F(43,214), F(171,214), outer, F(1121,2140)),
                   (F(1,2), F(1,2), F(3,10)*F(179,215), F(609,860)),
                   (F(171,214), F(43,214), outer, F(1761,2140))], "Overlapping reports")
    print("VI · Theorem 5.5 · all three calibration rows and withheld 1761/2140")


def binary_profiles():
    """Iterate the ternary update independently of the expanded forms in §6.3."""
    profiles = {}
    for start in product(range(3), repeat=3):
        u,v,w = start
        t = start
        first = []
        for _ in range(8):
            first.append(t[0])
            a,b,c = t
            t = ((-a-c) % 3, a, b)
        check(t == start, "Eight-step return")
        check(first[2:6] == [(u+w-v) % 3, (u+v-w) % 3, (-v-w) % 3, (-u-v) % 3],
              "First-coordinate forms")
        check((first[4]-first[2]) % 3 == (first[5]-first[4]) % 3 == (w-u) % 3,
              "Forward differences")
        bits = ''.join('1' if x == 1 else '0' for x in first)
        check((bits[2] == bits[4] == bits[5]) == (u == w), "Three-horizon test")
        profiles[start] = bits
    check(r"e_4-e_2=e_5-e_4=w-u" in SECTION, "Direction of printed differences")
    check(r"(e_2,e_4,e_5)=(u+w-v,-v-w,-u-v)" in SECTION, "Printed return horizons")
    words = set(profiles.values())
    check(len(words) == 14 and words == set(re.findall(r"(?<!\d)[01]{8}(?!\d)", SECTION)),
          "Printed binary profiles")
    check(len({w[:6] for w in words}) == len(words), "Six fixed readings")
    for times in combinations(range(8), 5):
        check(len({tuple(w[i] for i in times) for w in words}) < 14, "Five fixed readings")
    check(all(sum(w[i] == '0' for w in words) == 9 for i in range(8)), "First split")
    check(len({w[:4]+w[6 if w[0] == '0' else 4] for w in words}) == 14, "Adaptive code")
    for starts, expected in (("212 202 121", [{3,7}, {2,4,5}, {0,1,6}]),
                             ("211 200 122", [{4,6,7}, {1,5}, {0,2,3}])):
        observed = [{i for i,x in enumerate(profiles[tuple(map(int,t))]) if x == '1'}
                    for t in starts.split()]
        check(observed == expected, "Live return and nonreturn witnesses")
    print("VI · §6.3 · all 27 triples, forward differences, 14 profiles and both query codes")


def report_error(weights):
    """Check the false-silence probability as a quadratic form on the intervened role."""
    # The remaining ab, bd, da rotations have angles pi/4, pi/2, 3pi/4.
    # Omit the two factors 1/sqrt(2) to keep Gaussian integer amplitudes.
    def continuation(w, m):
        state = {(0, m, w, 0, w): 1}  # e,c do not participate before delivery.
        for edge, stay in zip(edges(SHORT)[5:8], (1, 0, -1)):
            out = defaultdict(complex)
            for x, amp in state.items():
                out[x] += stay*amp
                out[contact(x, edge)] += 1j*amp
            state = out
        return state

    for w in range(3):
        choices = [u for u in range(3) if u != w]
        for u in choices:
            inputs = [(u, w, w, c, c) for c in range(3)]
            check(sorted(weights[x] for x in inputs) == [51, 54, 54], "Marked weights over c")
            for x in inputs:
                for edge in edges(SHORT)[:3]:
                    x = contact(x, edge)
                # The db and ab rotations on this input contribute only scalar phases.
                check((x[1], x[2], x[4]) == (w, w, w) and
                      all(contact(x, edge) == x for edge in edges(SHORT)[3:6]),
                      "Midpoint input on a,b,d")
        cols = [continuation(w, m) for m in range(3)]
        for m, col in enumerate(cols):
            probs = [sum((a.conjugate()*a).real for x, a in col.items() if x[1] == i)/4
                     for i in range(3)]
            check(probs[m] == (1 if m == w else 3/4) and probs[w] == int(m == w),
                  "Final form after a midpoint displacement")
            # Delivery is silent iff the final a equals u. Average over both possible u.
            for k, other in enumerate(cols):
                entry = sum(a.conjugate()*other.get(x, 0) for x, a in col.items()
                            if x[1] in choices)/8
                check(entry == (1/2 if k == m and m != w else 0), "False-silence effect")
    print("VI · §6.4 · 18 marked inputs and all matrix entries of the false-silence test")


def marked_law():
    """Derive the midpoint contrast from all lap orbits of the short order."""
    periods = {}
    changes = {}
    for x in STATES:
        y = x
        steps = score = 0
        while True:
            for edge in edges(SHORT):
                z = contact(y, edge)
                score += (z != y)
                y = z
            steps += 1
            if y == x:
                break
        periods[x] = steps
        changes[x] = score
    period = lcm(*periods.values())
    weights = {x: changes[x] * (period // periods[x]) for x in STATES}
    live = [x for x in STATES if change(x)]
    returns = [x for x in live if x[0] == x[2]]
    others = [x for x in live if x[0] != x[2]]
    def mass(group):
        return sum(weights[x] for x in group)
    def midpoint(group):
        score = 0
        for x in group:
            u,v,w,c,d = x
            score += weights[x] * ((v == w) - (v == (w-d+c) % 3))
        return Fraction(1,3) - Fraction(score, 6*mass(group))
    report_error(weights)
    check([mass(returns), mass(others)] == [2988,5976], "Marked return masses")
    check([midpoint(group) for group in (STATES,live,returns,others)] ==
          [Fraction(241,720), Fraction(55,166), Fraction(385,996), Fraction(605,1992)],
          "Slot-six midpoint readings")
    check(midpoint(returns) - midpoint(others) == Fraction(55,664), "Midpoint difference")
    odds = (1+(sqrt(5)-2))/(1-(sqrt(5)-2))
    check(abs(odds**3 - (2*odds+1)) < 1e-13, "Pooling calibration")
    for sign in (-1,1):
        for u,v,w in product((sign,5*sign), repeat=3):
            check((u*v*w+(u+v+w)**3) % 8 == 4, "Symmetric-chain obstruction")
    print("VI · §§6.4–6.6 · marked masses, 55/664 contrast, pooling bias and residue obstruction")


def auxiliary_means():
    # Evaluate the cyclic shifts of (J+, J-, I) on the two columns in §4.2.
    base, delta = Fraction(1, 6), Fraction(1, 12)
    shifts = (delta, 0, -delta)
    enabled, idle = (0, 0, 1), (1, -1, 1)
    means = [sum((base+d)*enabled[(i+k) % 3] + (base-d)*idle[(i+k) % 3]
                 for i, d in enumerate(shifts)) for k in range(3)]
    third = Fraction(1, 3)
    check(sorted(means) == [third-delta, third-delta, third+2*delta], "Two cyclic means coincide")
    print("VI · §4.2 · cyclic means of the correlated preparation", *means)


def pointer_levels():
    # Trace out the orthogonal data branches of the writer in Proposition 5.7.
    def pointer(theta, weights):
        c, s = cos(theta), 1j*sin(theta)
        branches = ((c, s, 0), (c, 0, s))
        return [[sum(p*v[i]*v[j].conjugate() for p, v in zip(weights, branches))
                 for j in range(3)] for i in range(3)]

    full = pointer(pi/2, (0.5, 0.5))
    check(all(abs(full[i][j] - (0.5 if i == j and i else 0)) < 1e-14
              for i, j in product(range(3), repeat=2)), "Two labels at one spectral level")
    half = pointer(pi/4, (1, 0))
    check(abs(half[0][1]+0.5j) < 1e-14, "Blank projection fails to commute at a partial write")
    for step in range(1, 17):
        rho = pointer(step*pi/32, (0.25, 0.75))
        success = rho[1][1]+rho[2][2]
        check(abs(success-sin(step*pi/32)**2) < 1e-14
              and abs(rho[1][1]/success-0.25) < 1e-14, "Conditional pointer law")
    print("VI · §5.5 · pointer levels, blank coherence and conditional reports")


def clock_events():
    """Evaluate both experiments in Constructions 3.2 and 3.3 on the matched coordinates |ii>."""
    indices = range(3)
    def projector(v):
        return [[v[i]*v[j].conjugate() for j in indices] for i in indices]

    identity = [[int(i == j) for j in indices] for i in indices]
    y = [[0, -1j, 0], [1j, 0, 0], [0, 0, 0]]
    plus = projector((1/sqrt(2), 1/sqrt(2), 0))
    v, w = (sqrt(2/3), 1/sqrt(3), 0), (0, 0, 1)
    count = 0
    for z in (0, 0.1+0.2j, sqrt(6)/7, 1j*sqrt(6)/7):
        rho = [[6*v[i]*v[j]/7 + w[i]*w[j]/7 + z*v[i]*w[j] + z.conjugate()*w[i]*v[j]
                for j in indices] for i in indices]
        for step in range(65):
            theta = step*pi/32
            u = [exp(1j*(2-i)*theta) for i in indices]
            moved = [[u[i]*rho[i][j]*u[j].conjugate() for j in indices] for i in indices]

            def joint(clock, receiver, state=rho):
                return sum(state[i][j]*clock[j][i]*receiver[j][i]
                           for i, j in product(indices, repeat=2))

            pair = [abs((sqrt(2)*u[0] + b*e*u[1])/(2*sqrt(3)))**2
                    for b, e in product((-1, 1), repeat=2)]
            peak = (3 + 2*sqrt(2)*abs(cos(theta)))/12
            check(abs(sum(pair)-1) < 1e-13 and abs(max(pair)-peak) < 1e-13
                  and peak <= (3 + 2*sqrt(2))/12, "Phase-dependent maximum of an active pair")

            for sign in (1, -1):
                event = projector((u[0]/sqrt(2), sign*u[1]/sqrt(2), 0))
                weight = joint(event, identity)
                check(abs(weight-3/7) < 1e-13, "Two-level clock weight")
                reading = joint(event, plus)/weight
                check(abs(reading-(1/2+sign*sqrt(2)*cos(theta)/3)) < 1e-13, "Aligned cosine")
                if sign == 1:
                    fourier = projector([x/sqrt(3) for x in u])
                    full = joint(fourier, identity)
                    check(abs(full-1/3) < 1e-13, "Fourier weight")
                    check(abs(joint(fourier, plus)/full-6*reading/7) < 1e-13, "Event conversion")
                    phase = 2*sqrt(2)*sin(theta)/3
                    check(abs(joint(event, y)/weight-phase) < 1e-13, "Moving event")
                    check(abs(joint(plus, y, moved)/joint(plus, identity, moved)+phase) < 1e-13,
                          "Moving state")
            count += 1
    print(f"Constructions 3.2 and 3.3 · clock events, opposite phase readings and pair maxima in {count} cases")

from comparisons import run as compare


if __name__ == "__main__":
    tables()
    counters()
    legibility()
    charge_sector()
    recovery_archives()
    clock_reports()
    auxiliary_means()
    pointer_levels()
    binary_profiles()
    marked_law()
    histories()
    short_menus()
    catalogues()
    renewal()
    clock_events()
    compare()
