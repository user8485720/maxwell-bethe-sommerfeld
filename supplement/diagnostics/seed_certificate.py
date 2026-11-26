"""Certify exclusion of all separated Maxwell tuples for rational step profiles.

Run `python3 seed_certificate.py --demo` for exact arithmetic checks.
Alternatively supply a JSON file of the form

    {"reference_energy":"3/2", "physical_energy":["3/2","3/2"],
     "profiles":[[[1,0]], [[1,0]], [[1,0]]]}

Each axial profile lists [duration,value] pairs around one common period.
Numbers must be rational strings or integers. physical_energy is squared
frequency for the single tensor frozen at reference_energy. Exit status 0
means exclusion was proved (or the demo passed). Status 2 means inconclusive.
A strict step-profile certificate transfers to small smooth mollifications by
the L1 monodromy estimate. The separation proof assumes smooth coefficients.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial


def rational(value):
    if type(value) not in (str, int):
        raise ValueError("numbers must be rational strings or integers")
    return F(value)


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("inverted interval")

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        ends = (self.lo * other.lo, self.lo * other.hi,
                self.hi * other.lo, self.hi * other.hi)
        return I(min(ends), max(ends))

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise ValueError("interval contains zero")
        return I(1 / self.hi, 1 / self.lo)

    def width(self):
        return self.hi - self.lo

    def modulus(self):
        return max(abs(self.lo), abs(self.hi))

    def rounded(self, scale):
        lo = (self.lo * scale).__floor__()
        hi = (self.hi * scale).__ceil__()
        return I(F(lo, scale), F(hi, scale))

    def endpoints(self):
        return [str(self.lo), str(self.hi)]


def point(x):
    return I(F(x), F(x))


ZERO, ONE, TWO = point(0), point(1), point(2)
IDENTITY = ((ONE, ZERO), (ZERO, ONE))


def matmul(a, b, scale):
    return tuple(tuple((a[i][0]*b[0][j] + a[i][1]*b[1][j]).rounded(scale)
                       for j in range(2)) for i in range(2))


def layer(q, duration, scale):
    """Enclose exp(d [[0,1],[-q,0]]) by Taylor and scaling/squaring."""
    d = duration
    halvings = 0
    while q.modulus() * d**2 > 1:
        d /= 2
        halvings += 1
    s = -q * point(d**2)
    n = 0
    while F(2, factorial(2*n + 2)) > F(1, 8*scale):
        n += 1
    # For |s|<=1, the tail after index n is <= double the first
    # omitted absolute term for both the cosine and sinc series.
    c = point(F(1, factorial(2*n)))
    h = point(F(1, factorial(2*n + 1)))
    for j in reversed(range(n)):
        c = point(F(1, factorial(2*j))) + s*c
        h = point(F(1, factorial(2*j + 1))) + s*h
    err = F(2, factorial(2*n + 2))
    tail = I(-err, err)
    c = (c + tail).rounded(scale)
    ds = (point(d) * (h + tail)).rounded(scale)
    m = ((c, ds), ((-q * ds).rounded(scale), c))
    for _ in range(halvings):
        m = matmul(m, m, scale)
    return m


def discriminant(profile, energy, coupling, scale):
    m = IDENTITY
    for duration, value in profile:
        q = energy + coupling * point(value)
        m = matmul(layer(q, duration, scale), m, scale)
    return m[0][0] + m[1][1]


def margin(trace):
    return max(trace.lo - 2, -2 - trace.hi)


def coordinates(branch, energy, t, x):
    if branch == 1:
        b = energy*t - TWO*t*x*(ONE + t).reciprocal()
        return x, b, energy - x - b
    b = -energy*t + TWO*t*x*(ONE - t).reciprocal()
    return energy - x - b, b, x


def parse_model(data):
    profiles = [[(rational(d), rational(v)) for d, v in axis]
                for axis in data["profiles"]]
    if len(profiles) != 3 or any(not p for p in profiles):
        raise ValueError("supply three nonempty axial profiles")
    if any(d <= 0 for p in profiles for d, _ in p):
        raise ValueError("durations must be positive")
    if len({sum(d for d, _ in p) for p in profiles}) != 1:
        raise ValueError("all three profiles must have the same period")
    ref = rational(data["reference_energy"])
    energy = I(*(rational(x) for x in data["physical_energy"]))
    v = max(abs(val) for p in profiles for _, val in p)
    if energy.lo <= 0 or ref <= 4*v:
        raise ValueError("require positive physical energy and reference energy > 4 max|V|")
    return profiles, ref, v, energy


def certify(data, bits, max_depth, node_budget):
    profiles, ref, v, energy = parse_model(data)
    scale = 2**bits
    # Each one-dimensional energy is >= -2v E/ref. Their sum equals E.
    w = v*energy.hi/ref
    bounds = I(-2*w, energy.hi + 4*w)
    stack = [(b, (energy, I(F(min(b, 0)), F(max(b, 0))), bounds), 0)
             for b in (-1, 1)]
    min_margin = None
    nodes = 0
    leaves = 0
    while stack:
        branch, box, depth = stack.pop()
        e, t, x = box
        nodes += 1
        lambdas = coordinates(branch, e, t, x)
        if any(z.hi < bounds.lo or z.lo > bounds.hi for z in lambdas):
            leaves += 1
            continue
        for axis, (ell, z) in enumerate(zip((-1, 0, 1), lambdas)):
            # Intersecting is safe for any simultaneous tuple, whose three
            # energies must all lie in bounds, including after mollification.
            z = I(max(z.lo, bounds.lo), min(z.hi, bounds.hi))
            coupling = (t - point(ell)) * e * point(1/ref)
            gap = margin(discriminant(profiles[axis], z, coupling, scale))
            if gap > 0:
                min_margin = gap if min_margin is None else min(min_margin, gap)
                leaves += 1
                break
        else:
            if depth >= max_depth or nodes >= node_budget:
                return {"status": "inconclusive", "visited": nodes,
                        "depth": depth, "first_unresolved_box":
                        {"E": e.endpoints(), "t": t.endpoints(), "x": x.endpoints()}}
            j = max(range(3), key=lambda i: box[i].width())
            z = box[j]
            mid = (z.lo + z.hi)/2
            for half in (I(z.lo, mid), I(mid, z.hi)):
                stack.append((branch, box[:j] + (half,) + box[j+1:], depth+1))
        if nodes >= node_budget and stack:
            return {"status": "inconclusive", "visited": nodes,
                    "reason":"node budget exhausted"}
    result = {"status":"excluded", "visited":nodes, "leaves":leaves,
              "minimum_certified_trace_margin":str(min_margin)}
    # Duhamel bounds each trace shift by 2 exp(C T) * 2(E_hi/ref) * h TV.
    # The outward exponential bound stays compact even for a very long period.
    tv = max(sum(abs(p[i][1] - p[i-1][1]) for i in range(len(p)))
             for p in profiles)
    if tv and min_margin is not None:
        period = sum(d for d, _ in profiles[0])
        c = max(F(1), bounds.modulus() + 2*w)
        result["sufficient_smoothing_radius"] = {
            "meaning":"any nonnegative normalized mollifier supported within radius h <= prefactor * 2^(-power)",
            "prefactor":str(min_margin * ref / (8*energy.hi*tv)),
            "power":2*(c*period).__ceil__()}
    return result


def propagating_polarization_demo():
    # In the t=0 pole the E-field is e_2 u_1 u_3. The second phase is
    # zero; the two other phases lie strictly between their band edges.
    data = {"reference_energy":1, "physical_energy":[1,2],
            "profiles":[[["1/3","1/500"],["2/3","-1/500"]],
                        [["1/4","-1/400"],["3/4","1/600"]],
                        [["1/2","1/300"],["1/2","-1/250"]]]}
    profiles, ref, v, e = parse_model(data)
    z = e * point(F(1,2))
    c = max(F(1), z.modulus() + e.hi*v/ref)
    period = sum(d for d, _ in profiles[0])
    exp_bound = 2**(2*(c*period).__ceil__())
    radius = F(1,100)
    result = {}
    for axis, sign in ((0, 1), (2, -1)):
        coupling = e * point(sign/ref)
        p = profiles[axis]
        trace = discriminant(p, z, coupling, 2**80)
        tv = sum(abs(p[i][1] - p[i-1][1]) for i in range(len(p)))
        # Determinant-one real monodromy has unimodular Floquet multipliers
        # if its trace lies in (-2,2). Duhamel controls the smoothed case.
        shift = 2*exp_bound*coupling.modulus()*tv*radius
        smooth = trace + I(-shift, shift)
        if smooth.lo <= -2 or smooth.hi >= 2:
            raise ArithmeticError("propagating polarization was not certified")
        result[str(axis+1)] = {"step_trace":trace.endpoints(),
                               "mollified_trace":smooth.endpoints(),
                               "trace_shift_at_most":str(shift)}
    return {"model":data, "t":0, "lambda":["E/2",0,"E/2"],
            "mollifier_support_radius_at_most":str(radius), "axes":result}


def long_period_polarization_demo():
    """Two axial stop bands and a different propagating split at the same t."""
    width = F(2221441, 10**6)
    index_ratio = F(201, 200)
    height = (index_ratio**2 - 1) / 2
    pairs = 40
    profile = [(width, F(0)), (width/index_ratio, height)] * pairs
    # One distinct layer makes the whole forty-pair period primitive.
    profile[1] = (width/index_ratio, height + F(1, 10**6))
    period = sum(d for d, _ in profile)
    negative_profile = [(d, -v) for d, v in profile]
    middle_profile = [(period/2, F(1, 1000)), (period/2, F(-1, 1000))]
    profiles = [profile, middle_profile, negative_profile]
    tv = max(sum(abs(axis[i][1] - axis[i-1][1]) for i in range(len(axis)))
             for axis in profiles)
    energy = I(1-F(1, 10**6), 1+F(1, 10**6))
    half, left, right = F(1, 2), F(47, 100), F(53, 100)
    # At reference energy 1, t=0 gives couplings +E,0,-E. The two
    # active scalar equations share the same piecewise wave number squared.
    max_height = max(abs(v) for axis in profiles for _, v in axis)
    c = max(F(1), energy.hi*(right+max_height))
    radius = F(1, 2**600)
    shift = 2 * 2**(2*(c*period).__ceil__()) * energy.hi * radius * tv
    traces = {}
    for split in (half, left, right):
        trace = discriminant(profile, energy*point(split), energy, 2**100)
        traces[str(split)] = trace + I(-shift, shift)
    if not (traces[str(half)].lo > F("2.0397")
            and F("-1.581") < traces[str(left)].lo <= traces[str(left)].hi < F("-1.575")
            and F("-1.707") < traces[str(right)].lo <= traces[str(right)].hi < F("-1.702")):
        raise ArithmeticError("long-period stop/pass comparison failed")
    return {"reference_energy": 1, "physical_energy": energy.endpoints(),
            "period": str(period), "pairs": pairs, "first_layer_width": str(width),
            "index_ratio": str(index_ratio), "ordinary_second_height": str(height),
            "first_pair_height_increment": "1/1000000",
            "second_axis": "two half periods, heights 1/1000 and -1/1000",
            "third_axis": "negative of first axis", "max_potential": str(max_height),
            "mollifier_radius": "2^(-600)", "t": 0,
            "blocked_axial_energy_fractions": ["1/2", "1/2"],
            "propagating_axial_energy_fractions": ["47/100", "53/100"],
            "mollified_trace_bounds": {key: z.endpoints() for key, z in traces.items()}}


def demo():
    # An arbitrarily weak 1D Bragg-gap family. Phase length 355/226 is
    # close to pi/2; the enclosure itself makes no assumption about pi.
    r, d = F(201, 200), F(355, 226)
    profile = [(d, F(0)), (d/r, (r*r - 1)/2)]
    eps = F(1, 10**7)
    z, coupling = I(1-eps, 1+eps), I(2-eps, F(2))
    trace = discriminant(profile, z, coupling, 2**80)
    if margin(trace) <= F(1, 41000):
        raise ArithmeticError("quarter wave trace was not excluded")
    free = {"reference_energy":1, "physical_energy":[1,1],
            "profiles":[[[1,0]],[[1,0]],[[1,0]]]}
    result = certify(free, bits=48, max_depth=3, node_budget=100)
    if result["status"] != "inconclusive":
        raise ArithmeticError("homogeneous medium was falsely excluded")
    for b in (-1, 1):
        for t0 in (F(min(b,0)), F(b,2), F(max(b,0))):
            a,c,h = coordinates(b, point(1), point(t0), point(F(1,3)))
            if a.lo+c.lo+h.lo != 1 or t0*t0+(h.lo-a.lo)*t0-c.lo:
                raise ArithmeticError("parameterization check failed")
    return {"one_dimensional_example":{"index_ratio": str(r),
             "lambda_box":z.endpoints(), "coupling_box":coupling.endpoints(),
             "trace": trace.endpoints(), "distance_below_minus_two_gt": "1/41000"},
            "three_dimensional_propagating_polarization":propagating_polarization_demo(),
            "long_period_axial_gaps_and_3D_mode":long_period_polarization_demo(),
            "homogeneous_3D_control":result,
            "homogeneous_exact_witness":{"t":0,"lambda":[0,0,1]}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?")
    parser.add_argument("--demo", action="store_true")
    parser.add_argument("--bits", type=int, default=80)
    parser.add_argument("--max-depth", type=int, default=20)
    parser.add_argument("--node-budget", type=int, default=10000)
    args = parser.parse_args()
    if args.demo:
        print(json.dumps(demo(), indent=2))
    elif args.input:
        if args.bits < 8 or args.max_depth < 0 or args.node_budget < 1:
            parser.error("require bits >= 8, max-depth >= 0 and node-budget >= 1")
        with open(args.input, encoding="utf-8") as f:
            result = certify(json.load(f), args.bits, args.max_depth, args.node_budget)
        print(json.dumps(result, indent=2))
        raise SystemExit(0 if result["status"] == "excluded" else 2)
    else:
        parser.error("supply an input JSON file or use --demo")
