"""Exact sufficient Maxwell gap certificates for real Fourier polynomials a=1/eps.

Use python3 scalar_certificate.py demo, or pass a JSON request file.
The cell is [0,2*pi]^3, the permeability is one, and input intervals are
positive angular frequencies. Exit code 0 means the requested scope was
certified, or the demos passed. Exit code 2 denotes an inconclusive request.
For a complete-gap request use mode "grid" and an integer grid_size.
The demo prints JSON request examples for both the fiber and grid interfaces.
Optional sines has the same [integer frequency vector, amplitude] format as
cosines. Optional material_grid refines bounds on the scalar coefficient.
"""

import argparse
import json
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path


ZERO = (0, 0, 0)
AXES = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))


def rational(x):
    if type(x) not in (int, str, F):
        raise ValueError("rational inputs must be integers or quoted fractions")
    return F(x)


def vector(x, convert):
    if not isinstance(x, (list, tuple)) or len(x) != 3:
        raise ValueError("vectors must have three entries")
    return tuple(convert(t) for t in x)


def integer(x):
    if type(x) is not int:
        raise ValueError("expected an integer")
    return x


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    return (x[1]*y[2] - x[2]*y[1], x[2]*y[0] - x[0]*y[2],
            x[0]*y[1] - x[1]*y[0])


def transverse(q):
    if q == ZERO:
        return AXES
    pivot = next(i for i, qi in enumerate(q) if qi)
    return [tuple(-q[j] / q[pivot] if i == pivot else int(i == j)
                  for i in range(3)) for j in range(3) if j != pivot]


def cmul(z, w):
    return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])


def circle_power(z, power):
    """Integer power of a rational point on the unit circle."""
    if power < 0:
        z = (z[0], -z[1])
        power = -power
    result = (1, 0)
    while power:
        if power % 2:
            result = cmul(result, z)
        z = cmul(z, z)
        power //= 2
    return result


def circle_bounds(coefficients, count):
    """Sample rational points and enclose values using a derivative bound."""
    if integer(count) < 1:
        raise ValueError("material_grid must be a positive integer")
    points = []
    for i in range(count):
        den = count**2 + i**2
        x, y = F(count**2-i**2, den), F(2*count*i, den)
        points.extend(((x, y), (-y, x), (-x, -y), (y, -x)))
    tables = []
    for axis in range(3):
        exponents = {r[axis] for r in coefficients}
        nodes = points if exponents != {0} else [(1, 0)]
        tables.append([{p: circle_power(z, p) for p in exponents}
                       for z in nodes])
    smallest = largest = None
    for x, y, z in product(*tables):
        value = 0
        for r, coeff in coefficients.items():
            phase = cmul(cmul(x[r[0]], y[r[1]]), z[r[2]])
            value += coeff[0]*phase[0] - coeff[1]*phase[1]
        smallest = value if smallest is None else min(smallest, value)
        largest = value if largest is None else max(largest, value)
    # On each quarter circle theta=2*atan(t) plus a multiple of pi/2.
    # Its derivative is <=2 and every t is within 1/(2*count) of a grid
    # endpoint, including t=1 through the adjacent quarter's t=0 node.
    margin = sum(sum(map(abs, r)) * (abs(re)+abs(im))
                 for r, (re, im) in coefficients.items()) / F(count)
    return smallest-margin, largest+margin


def medium(constant, cosines, sines=(), material_grid=None):
    """Real trig polynomial encoded by conjugate Gaussian-rational pairs."""
    coefficients = {ZERO: (rational(constant), F(0))}
    for terms, sine in ((cosines, False), (sines, True)):
        for index, amplitude in terms:
            index = vector(index, integer)
            half = rational(amplitude) / 2
            for sign in (1, -1):
                n = tuple(sign*x for x in index)
                re, im = coefficients.get(n, (0, 0))
                coefficients[n] = (re, im-sign*half) if sine else (re+half, im)
    mean = coefficients[ZERO][0]
    coefficients = {n: c for n, c in coefficients.items() if any(c)}
    variation = sum(abs(re)+abs(im) for n, (re, im) in coefficients.items()
                    if n != ZERO)
    lo, hi = mean-variation, mean+variation
    if material_grid is not None:
        if not coefficients:
            raise ValueError("a is identically zero")
        sampled_lo, sampled_hi = circle_bounds(coefficients, material_grid)
        lo, hi = max(lo, sampled_lo), min(hi, sampled_hi)
    if lo <= 0:
        raise ValueError("material bounds do not certify positivity; refine material_grid")
    return coefficients, lo, hi


def inertia(matrix):
    """Negative and zero counts for a real rational symmetric matrix."""
    a = [list(map(F, row)) for row in matrix]
    n = len(a)
    neg = 0
    s = 0

    def exchange(i, j):
        a[i], a[j] = a[j], a[i]
        for row in a:
            row[i], row[j] = row[j], row[i]

    while s < n:
        pivot = next((i for i in range(s, n) if a[i][i]), None)
        if pivot is not None:
            exchange(s, pivot)
            val = a[s][s]
            neg += int(val < 0)
            active = [i for i in range(s+1, n) if a[i][s]]
            for pos, i in enumerate(active):
                scale = a[i][s] / val
                for j in active[pos:]:
                    a[i][j] -= scale * a[s][j]
                    a[j][i] = a[i][j]
            s += 1
            continue
        # Every remaining diagonal vanishes. A nonzero off-diagonal entry
        # gives a two-by-two pivot with signs +,-, including isotropic cases.
        pair = next(((i, j) for i in range(s, n) for j in range(i+1, n)
                     if a[i][j]), None)
        if pair is None:
            return neg, n-s
        i, j = pair
        exchange(s, i)
        exchange(s+1, j)
        val = a[s][s+1]
        active = [i for i in range(s+2, n) if a[i][s] or a[i][s+1]]
        for pos, i in enumerate(active):
            for j in active[pos:]:
                a[i][j] -= (a[i][s]*a[s+1][j] + a[i][s+1]*a[s][j]) / val
                a[j][i] = a[i][j]
        neg += 1
        s += 2
    return neg, 0


def _compare_fiber(material, k, window, cutoff):
    coefficients, amin, _ = material
    k = vector(k, rational)
    if any(abs(q) > F(1, 2) for q in k):
        raise ValueError("fiber k must be in [-1/2,1/2]^3")
    low, high = (w*w for w in window)
    # Every discarded mode has at least one coordinate of this magnitude.
    radius = cutoff + 1 - max(map(abs, k))
    record = {"k": list(map(str, k)), "frequency": list(map(str, window))}
    if amin * radius**2 <= high:
        return dict(record, certified=False, reason="cutoff cannot exclude high block")

    cells = {}
    waves = []
    for n in product(range(-cutoff, cutoff+1), repeat=3):
        q = tuple(u+v for u, v in zip(n, k))
        cells[n] = []
        for basis in transverse(q):
            cells[n].append(len(waves))
            waves.append((basis, cross(q, basis)))
    size = len(waves)
    copies = 2 if any(im for re, im in coefficients.values()) else 1
    dim = copies*size
    upper = [[F(0)]*dim for _ in range(dim)]
    lower = [[F(0)]*dim for _ in range(dim)]

    def add_entry(matrix, i, j, re, im=0):
        matrix[i][j] += re
        if copies == 2:
            matrix[size+i][size+j] += re
            matrix[i][size+j] -= im
            matrix[size+i][j] += im

    # Cross-block rows use ambient Cartesian vectors, already perpendicular
    # to q_high. The diagonal high comparator is scalar on this plane.
    exterior = {}
    for n, indices in cells.items():
        for i in indices:
            basis, curl = waves[i]
            for j in indices:
                gram = dot(basis, waves[j][0])
                add_entry(upper, i, j, -low * gram)
                add_entry(lower, i, j, -high * gram)
            for r, (re, im) in coefficients.items():
                p = tuple(u+v for u, v in zip(n, r))
                if p in cells:
                    for j in cells[p]:
                        factor = dot(curl, waves[j][1])
                        # Row n, column p uses a_hat(n-p) = conj(a_hat(r)).
                        add_entry(upper, i, j, re*factor, -im*factor)
                        add_entry(lower, i, j, re*factor, -im*factor)
                else:
                    qh = tuple(u+v for u, v in zip(p, k))
                    g = cross(curl, qh)
                    if any(g):
                        exterior.setdefault(p, []).append((i, (re, im), g))

    for p, items in exterior.items():
        qh = tuple(u+v for u, v in zip(p, k))
        den = amin * dot(qh, qh) - high
        for index, (i, ci, v) in enumerate(items):
            for j, cj, w in items[index:]:
                # Subtract the high-mode outer product, conj(ci)*cj <v,w>/den.
                re, im = cmul((ci[0], -ci[1]), cj)
                factor = -dot(v, w) / den
                add_entry(lower, i, j, re*factor, im*factor)
                if i != j:
                    add_entry(lower, j, i, re*factor, -im*factor)
    # A-Elo is an upper form comparator. The lower comparator at Ehi uses
    # D-Ehi >= diag(amin*|q|^2-Ehi) > 0 in the exact infinite Schur complement.
    below, _ = inertia(upper)
    neg, null = inertia(lower)
    if any(n % copies for n in (below, neg, null)):
        raise ArithmeticError("realification has inconsistent multiplicities")
    below, neg, null = below//copies, neg//copies, null//copies
    through = neg + null
    if below > through:
        raise ArithmeticError("inconsistent inertia bounds")
    return dict(record, certified=below == through, low_dimension=size,
                below_lower_bound=below, through_upper_bound=through)


def root_ceiling(x):
    """An exact rational upper bound for sqrt(x) with error <= 2^-24."""
    scale = 2**24
    n, d = x.numerator*scale**2, x.denominator
    floor = isqrt(n//d)
    return F(floor + int(floor*floor*d < n), scale)


def certify(request):
    """Check a fiber or full reciprocal grid from an untrusted JSON request."""
    mode = request.get("mode")
    if mode not in ("fiber", "grid"):
        raise ValueError("mode must be fiber or grid")
    keys = {"mode", "constant", "cosines", "frequency", "cutoff",
            "k" if mode == "fiber" else "grid_size"}
    optional = {"sines", "material_grid"}
    if not keys <= set(request) <= keys | optional:
        raise ValueError("required fields: " + ", ".join(sorted(keys)) +
                         "; optional fields: material_grid, sines")
    if "material_grid" in request:
        integer(request["material_grid"])
    material = medium(request["constant"], request["cosines"],
                      request.get("sines", ()), request.get("material_grid"))
    bounds = list(map(str, material[1:]))
    values = request["frequency"]
    if not isinstance(values, (list, tuple)) or len(values) != 2:
        raise ValueError("frequency must contain two rational endpoints")
    window = tuple(map(rational, values))
    if not 0 < window[0] < window[1]:
        raise ValueError("frequency must be a strictly ordered positive interval")
    cutoff = integer(request["cutoff"])
    if cutoff < 0:
        raise ValueError("cutoff must be nonnegative")
    if mode == "fiber":
        return dict(scope="one specified Bloch fiber", material_bounds=bounds,
                    **_compare_fiber(material, request["k"], window, cutoff))
    count = integer(request["grid_size"])
    if count < 1:
        raise ValueError("grid_size must be positive")
    # Cubic grid on the reciprocal torus. The ambient signed first-order
    # Maxwell operator is sqrt(max a)-Lipschitz in k in its energy norm.
    pad = root_ceiling(3*material[2]) / (2*count)
    padded = (window[0]-pad, window[1]+pad)
    summary = dict(scope="whole Brillouin zone", frequency=list(map(str, window)),
                   material_bounds=bounds,
                   grid_size=count, padding=str(pad), total_fibers=count**3)
    if padded[0] <= 0:
        return dict(summary, certified=False, fibers_checked=0,
                    reason="padded interval reaches static spectrum")
    nodes = [F(i, count)-F(1, 2) for i in range(count)]
    for checked, k in enumerate(product(nodes, repeat=3), 1):
        result = _compare_fiber(material, k, padded, cutoff)
        if not result["certified"]:
            return dict(summary, certified=False, fibers_checked=checked,
                        first_inconclusive=result)
    return dict(summary, certified=True, fibers_checked=count**3)


def demo():
    sample = {"mode": "fiber", "constant": 1,
              "cosines": [([1, 0, 0], "1/10"), ([0, 1, 0], "1/15"),
                          ([0, 0, 1], "1/20")],
              "k": ["1/4", 0, 0], "frequency": ["1/2", "3/5"], "cutoff": 1}
    free_lower = dict(sample, cosines=[], frequency=["1/4", "3/8"])
    free_upper = dict(sample, cosines=[], frequency=["1/8", "1/4"])
    # The same material has a mode inside the interval here: the magnetic
    # first eigenvalue lies between (47/60)*|k|^2 and mean(a)*|k|^2, with
    # the upper bound supplied by a transverse constant trial wave.
    competing = dict(sample, k=["1/3", "1/3", "1/3"])
    translated = dict(sample, cosines=[], sines=sample["cosines"])
    circle_sample = dict(sample, k=[0, 0, 0], cutoff=0,
                         frequency=["1/32", "1/16"], material_grid=12,
                         cosines=[([1, 0, 0], "3/5")], sines=[([1, 0, 0], "3/5")])
    free_grid = {"mode": "grid", "constant": 1, "cosines": [],
                 "frequency": ["9/10", 1], "cutoff": 1, "grid_size": 2}
    for name, req, expected in [
        ("nonconstant single fiber", sample, True),
        ("quarter-period sine translation", translated, True),
        ("positive bound from a rational circle grid", circle_sample, True),
        ("same nonconstant material at a competing fiber", competing, False),
        ("free mode at closed lower endpoint", free_lower, False),
        ("free mode at closed upper endpoint", free_upper, False),
        ("free whole-zone control", free_grid, False),
    ]:
        result = certify(req)
        if result["certified"] != expected:
            raise AssertionError(name)
        print(json.dumps({"example": name, "request": req, "result": result}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", help="JSON file, or 'demo' to run the controls")
    src = parser.parse_args().request
    if src == "demo":
        demo()
    else:
        result = certify(json.loads(Path(src).read_text(encoding="utf-8")))
        print(json.dumps(result, indent=2))
        raise SystemExit(0 if result["certified"] else 2)
