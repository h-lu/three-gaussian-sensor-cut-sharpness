"""Realize passing rational rate budgets by local single-trajectory words.

The input format is that of criterion.py, with rates required and
optional exact input samples in common underlying coordinates. All linear
identities and coding operations use exact arithmetic. The search for a
small matrix is an optimization. The last search is finite but can be
extremely large. No stochastic choices are made by the working policy.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
import json
from math import floor, gcd, lcm
from pathlib import Path
from random import Random

from sympy import Matrix, Rational, diag, eye, zeros

from criterion import (Program, TYPES, encode_mask, exact_triple, gamma_model,
                       rational, representation)
from linear import basis, intersection, null, rank, require


def signed_prefix(n):
    value = 1+2*n if n >= 0 else -2*n
    binary = format(value, "b")
    return "0"*(len(binary)-1)+binary


def read_prefix(bits):
    leading = len(bits)-len(bits.lstrip("0"))
    last = 2*leading+1
    require(last <= len(bits), "unterminated prefix")
    value = int(bits[leading:last], 2)
    return ((value-1)//2 if value % 2 else -(value//2)), bits[last:]


def fixed(n, bound):
    require(0 <= n < bound, "index range")
    return format(n, f"0{(bound-1).bit_length()}b")


def take_fixed(bits, bound):
    length = (bound-1).bit_length()
    require(len(bits) >= length, "truncated symbol")
    value = int(bits[:length], 2)
    require(value < bound, "unused symbol")
    return value, bits[length:]


class NoCertificate(ValueError):
    """Failure of this construction need not rule out operational coding."""


def repeated(a, count):
    return diag(*([a]*count))


def inverse_on_image(a):
    """A rational matrix R with A R A = A, including rank zero."""
    columns = list(a.rref()[1])
    rows = list(a[:, columns].T.rref()[1])
    if not columns:
        return zeros(a.cols, a.rows)
    right = eye(a.cols)[:, columns]*a.extract(rows, columns).inv()*eye(a.rows)[rows, :]
    require(a*right*a == a, "image right inverse")
    return right


def common_denominator(a):
    return lcm(*(int(x.q) for x in a))


def primitive_rows(a):
    """Replace each rational row by a primitive integer multiple."""
    result = zeros(a.rows, a.cols)
    for i in range(a.rows):
        row = a[i, :]
        row *= common_denominator(row)
        divisor = gcd(*(int(v) for v in row))
        if divisor:
            result[i, :] = row/divisor
    return result


def integer_rows(a):
    require(all(v.is_Integer for v in a), "noninteger matrix")
    return [list(map(int, row)) for row in a.tolist()]


def height(a):
    return max((sum(map(abs, row)) for row in integer_rows(a)), default=0)


def generators(blocks):
    """Map each ordinary type and the special type 0 to its parameter matrix."""
    subspaces = {}
    for s in TYPES:
        selected = [a for i, a in enumerate(blocks) if s >> i & 1]
        subspaces[s] = basis(intersection(selected))
    a, b, c = blocks
    rel = null(Matrix.hstack(a, b, -c))
    subspaces[0] = basis(Matrix.vstack(a*rel[:a.cols, :],
                                      b*rel[a.cols:a.cols+b.cols, :]))
    return subspaces


def one_choice(spaces, kinds, copies, dimension, values):
    """One column for an ordinary generator, two for a special generator."""
    result = []
    values = iter(values)
    for kind in kinds:
        matrix = spaces[kind]
        require(matrix.cols > 0, "positive weight on a zero space")
        blocks = [matrix*Matrix([next(values) for _ in range(matrix.cols)])
                  for _ in range(copies)]
        if kind:
            result.append([Matrix.vstack(*blocks)])
        else:
            result.append([Matrix.vstack(*(v[:dimension, :] for v in blocks)),
                           Matrix.vstack(*(v[dimension:, :] for v in blocks))])
    return result


def injective_choice(blocks, projection, certificate):
    weights = {s: Rational(certificate["ordinary"][encode_mask(s)]) for s in TYPES}
    weights[0] = Rational(certificate["special"])
    initial = lcm(*(int(w.q) for w in weights.values()))
    choices = [s for s in weights for _ in range(int(initial*weights[s]))]
    n = len(choices)+choices.count(0)
    if not n:
        return 1, [], []
    spaces = generators(blocks)
    # Apply the matrix enlargement lemma at the initial denominator.
    # At the last multiplier the generic column rank is full. Every
    # maximal minor then has degree <= the number of columns.
    last = n*n+1
    rng = Random(41072)
    for multiplier in range(1, last+1):
        copies = initial*multiplier
        kinds = choices*multiplier
        d = n*multiplier
        project = repeated(projection, copies)
        parameters = copies*sum(spaces[s].cols for s in kinds)

        def try_values(values):
            columns = one_choice(spaces, kinds, copies, projection.cols, values)
            image = project*Matrix.hstack(*(v for block in columns for v in block))
            return columns if rank(image) == d else None

        for _ in range(6):
            finite = try_values(rng.randrange(-7, 8) for _ in range(parameters))
            if finite is not None:
                return copies, kinds, finite
        if multiplier == last:
            for values in product(range(d+1), repeat=parameters):
                finite = try_values(values)
                if finite is not None:
                    return copies, kinds, finite
    raise ArithmeticError("The passing rank certificate gave no injective enlargement")


def formal_code(blocks, target, rates):
    test = Program(blocks, target).test(rates, audit=True)
    if not test["passes"]:
        raise NoCertificate("Eight-weight test failed")
    projection = null(target.T).T
    copies, kinds, columns = injective_choice(blocks, projection, test)
    reports = []
    for i, a in enumerate(blocks):
        lifts = repeated(inverse_on_image(a), copies)
        local = [repeated(null(a), copies)]
        for s, family in zip(kinds, columns):
            if not s:
                x, y = family
                v = (x, y, x+y)[i]
            elif s >> i & 1:
                v = family[0]
            else:
                continue
            lifted = lifts*v
            require(repeated(a, copies)*lifted == v, "invalid lift")
            local.append(lifted)
        ker = Matrix.hstack(*local)
        require(rank(ker) == ker.cols, "dependent local generators")
        report = primitive_rows(null(ker.T).T)
        require(report.rows <= rates[i]*copies, "excess rational coordinates")
        reports.append(report)
    return copies, reports, test


def read_rows(rows, width):
    if not rows:
        return zeros(0, width)
    if any(len(r) != width for r in rows):
        raise ValueError("Inconsistent common-coordinate dimension")
    return Matrix([[rational(x) for x in row] for row in rows])


def write_rows(a):
    return [[str(v) for v in row] for row in a.tolist()]


def local_code(readings, target, rates):
    """Keep independent raw rows, even for a zero or full budget."""
    keep = [list(a.T.rref()[1]) for a in readings]
    selected = [a[rows, :] for a, rows in zip(readings, keep)]
    data = {"readings": list(map(write_rows, selected)), "target": write_rows(target)}
    copies, codes, certificate = formal_code(*representation(data), rates)
    require(all(e.cols == copies*a.rows and e.rows <= copies*r
                for e, a, r in zip(codes, selected, rates)), "rate or local width")
    return keep, selected, copies, codes, certificate


def joint_matrices(readings, target, copies, codes):
    """Exact combined decoder on reports and bounded relation errors."""
    reading = Matrix.vstack(*readings)
    j = target*inverse_on_image(reading)
    require(j*reading == target, "global target rows")
    h = primitive_rows(null(reading.T).T)
    require(h*reading == zeros(h.rows, reading.cols), "relation basis")
    start = 0
    rows = []
    for a, code in zip(readings, codes):
        select = eye(reading.rows)[start:start+a.rows, :]
        rows.append(code*repeated(select, copies))
        start += a.rows
    # Order the inputs by precision first, then by sensor within each layer.
    e = Matrix.vstack(*rows)
    combined = e.col_join(repeated(h, copies))
    factor = common_denominator(j)
    j *= factor
    decode = repeated(j, copies)*inverse_on_image(combined)
    divisor = common_denominator(decode)
    decode *= divisor
    require(decode*combined == divisor*repeated(j, copies), "integer decoder identity")
    require(j*reading == factor*target, "scaled target decoder")
    return factor, j, h, divisor, decode


def apply_int(rows, vector):
    return [sum(a*b for a, b in zip(row, vector, strict=True)) for row in rows]


def centered(value, modulus):
    return (value+modulus//2) % modulus-modulus//2


class Plan:
    def __init__(self, data):
        tables = data["readings"]
        width = next((len(r) for block in tables+[data["target"]] for r in block), 1)
        if width < 1 or len(tables) != 3:
            raise ValueError("Use exactly three sensors and [] for an empty table")
        self.raw = [read_rows(block, width) for block in tables]
        self.target = read_rows(data["target"], width)
        self.rates = exact_triple(data["rates"], "rate coefficients")
        if rank(Matrix.vstack(*self.raw)) != rank(Matrix.vstack(*self.raw, self.target)):
            raise ValueError("Original readings do not determine the target")
        info = local_code(self.raw, self.target, self.rates)
        self.keep, selected, self.copies, codes, self.certificate = info
        self.codes = [integer_rows(a) for a in codes]
        factor, j, h, divisor, decoder = joint_matrices(selected, self.target, self.copies, codes)
        self.divisor = divisor
        self.factor = factor
        self.target_rows = integer_rows(j)
        self.decoder = integer_rows(decoder)
        self.relations = integer_rows(h)
        self.small = 2*height(h)+1
        self.norm = height(j)
        # Carry recovery uses the maximum row norm. Accuracy must cover
        # the Euclidean norm in the original target coordinates, including
        # duplicate or dependent rows.
        self.squared_scale = sum(sum(map(abs, row))**2 for row in self.target_rows)
        self.guard = 0
        while (self.factor << self.guard)**2 < self.squared_scale:
            self.guard += 1

    def at(self, bits):
        if type(bits) is not int or bits < 0:
            raise ValueError("Use a nonnegative integer precision")
        power = max(1, (bits+self.guard+self.copies-1)//self.copies)
        radix = 1 << power
        # Invert the decoder denominator modulo an odd integer. Within
        # divisor successive odd integers one of them is 1 modulo divisor.
        modulus = 2*max(1, self.norm)*radix+1
        while gcd(modulus, self.divisor) != 1:
            modulus += 2
        return radix, modulus

    def encode(self, sensor, local, bits):
        """Only the sensor's own raw entries and the fixed design are used."""
        if len(local) != self.raw[sensor].rows:
            raise ValueError("Wrong number of local readings")
        values = [Fraction(local[j]) for j in self.keep[sensor]]
        radix, modulus = self.at(bits)
        words = [signed_prefix(floor(x)) for x in values]
        fine = [floor(radix**j*x) for j in range(1, self.copies+1) for x in values]
        if self.small > 1:
            words.extend(fixed(v % self.small, self.small) for v in fine)
        symbols = apply_int(self.codes[sensor], fine)
        words.extend(fixed(v % modulus, modulus) for v in symbols)
        return "".join(words) or "0"

    def decode(self, messages, bits):
        """Return exact fractions from the words alone, without reading samples."""
        radix, modulus = self.at(bits)
        coarse, reports = [], []
        residues = [[] for _ in range(self.copies)]
        for word, keep, code in zip(messages, self.keep, self.codes, strict=True):
            if not keep:
                require(word == "0", "unused sensor word")
                continue
            for _ in keep:
                x, word = read_prefix(word)
                coarse.append(x)
            if self.small > 1:
                for layer in residues:
                    for _ in keep:
                        x, word = take_fixed(word, self.small)
                        layer.append(x)
            for _ in code:
                x, word = take_fixed(word, modulus)
                reports.append(x)
            require(not word, "unparsed suffix")
        for layer in residues:
            reports.extend(centered(x, self.small)
                           for x in apply_int(self.relations, layer))
        inverse = pow(self.divisor, -1, modulus)
        reduced = [(v*inverse) % modulus for v in apply_int(self.decoder, reports)]
        current = apply_int(self.target_rows, coarse)
        size = len(current)
        for level in range(self.copies):
            part = reduced[level*size:(level+1)*size]
            delta = [centered(a-radix*x, modulus)
                     for a, x in zip(part, current, strict=True)]
            require(all(abs(v) <= self.norm*(radix-1) for v in delta), "carry range")
            current = [radix*x+v for x, v in zip(current, delta)]
        return [Fraction(x, self.factor*radix**self.copies) for x in current]

    def test_path(self, sample, bits):
        """This harness forms readings from the latent point outside the encoders."""
        if len(sample) != self.target.cols:
            raise ValueError("Wrong number of sample coordinates")
        point = Matrix([rational(x) for x in sample])
        words = [self.encode(i, list(a*point), bits) for i, a in enumerate(self.raw)]
        require(all(w and set(w) <= {"0", "1"} for w in words), "nonbinary word")
        output = self.decode(words, bits)
        actual = [Fraction(v) for v in self.target*point]
        errors = [abs(z-y) for z, y in zip(output, actual, strict=True)]
        error = max(errors, default=Fraction())
        squared_error = sum((v*v for v in errors), Fraction())
        radix, _ = self.at(bits)
        scale = self.factor*radix**self.copies
        bound_sq = Fraction(self.squared_scale, scale**2)
        require(error <= Fraction(self.norm, scale), "coordinate target")
        require(squared_error <= bound_sq <= Fraction(1, 1 << (2*bits)), "Euclidean target")
        return {"words": words, "lengths": list(map(len, words)),
                "output": list(map(str, output)), "max_error": str(error),
                "squared_error": str(squared_error), "squared_bound": str(bound_sq)}

    def describe(self, bits):
        radix, modulus = self.at(bits)
        return {"copies": self.copies, "retained_local_rows_zero_based": self.keep,
                "weight_certificate": self.certificate, "sensor_matrices": self.codes,
                "target_matrix": self.target_rows, "denominator": self.factor,
                "relation_matrix": self.relations, "decoder_matrix": self.decoder,
                "decoder_divisor": self.divisor,
                "coefficients": [str(Fraction(len(code), self.copies)) for code in self.codes],
                "bits": bits, "guard_bits": self.guard, "radix": radix,
                "report_modulus": modulus,
                "relation_modulus": self.small}


def regression():
    gamma = gamma_model((2, 3, 4))
    gamma["rates"] = ["3/2"]*3
    cases = [
        ("three", gamma),
        ("repeated", {"readings": [[[1]], [[1]], [[-1]]], "target": [[1]],
                      "rates": ["1/3"]*3}),
        ("two", {"readings": [[[2, 0], [0, 1], [0, 2]], [[1, 1]], []],
                 "target": [[1, 1]], "rates": ["1/2", "1/2", 0]}),
        ("one", {"readings": [[[1, 2], [3, 1], [0, 0]], [], []],
                 "target": [[3, 3]], "rates": [1, 0, 0]}),
        ("endpoint", {"readings": [[[1, 0]], [[0, 1]], [[1, 1]]],
                      "target": [[1, -1]], "rates": [1, 1, 0]}),
        ("conditional", {"readings": [[[1, 0]], [[2, 0], [0, 1]], []],
                         "target": [[3, 0]], "rates": [1, "1/3", 0]}),
        ("duplicate target", {"readings": [[[1]], [], []], "target": [[1]]*5,
                              "rates": [1, 0, 0]}),
        ("empty", {"readings": [[], [], []], "target": [], "rates": [0, 0, 0]}),
        ("zero", {"readings": [[[1], [-1]], [], [[2]]],
                  "target": [[0], [0]], "rates": [0, 0, 0]}),
    ]
    precisions = (0, 1, 7, 16, 63, 150)
    rng = Random(31013)
    tested = modifications = 0
    for label, data in cases:
        plan = Plan(data)
        rates = [str(Fraction(len(c), plan.copies)) for c in plan.codes]
        if label == "three":
            require(plan.copies == 2 and rates[:3] == ["3/2"]*3, "three budgets")
        if label == "duplicate target":
            require(plan.guard == 2, "Euclidean guard not exercised")
        width = plan.target.cols
        samples = [[0]*width, [-1]*width, list(range(width))]
        for _ in range(24):
            samples.append([str(Fraction(rng.randrange(-500, 501), rng.randrange(1, 127)))
                            for _ in range(width)])
        for bits in precisions:
            radix, modulus = plan.at(bits)
            modifications += int(modulus > 2*max(1, plan.norm)*radix+1)
            extras = [[str(Fraction(u*radix**plan.copies+(-1)**u,
                                    radix**plan.copies+1)) for u in range(width)]]
            alphabets = [set() for _ in plan.codes]
            for point in samples+extras:
                record = plan.test_path(point, bits)
                for words, word in zip(alphabets, record["words"]):
                    words.add(word)
                tested += 1
            for words in alphabets:
                ordered = sorted(words)
                require(all(not nxt.startswith(first) for first, nxt
                            in zip(ordered, ordered[1:])), "finite prefix test")
            if bits == 63 and label == "three":
                print(f"{label}, b=63, zero input: {plan.test_path(samples[0], bits)['lengths']}")
        print(f"{label}: {plan.copies} layers, coefficients {', '.join(rates)}, "
              f"relation modulus {plan.small}, decoder divisor {plan.divisor}.")
    print(f"{tested} exact paths at {precisions}, {modifications} modulus adjustments.")
    require(modifications > 0, "coprime guard not exercised")
    negative = gamma_model((2, 2, 3))
    negative["rates"] = ["3/2"]*3
    excluded = [negative,
                {"readings": [[[1, 0]], [[0, 1]], [[1, 1]]],
                 "target": [[1, 3]], "rates": ["15/32", "47/64", "47/64"]},
                {"readings": [[[1]], [], []], "target": [[1]], "rates": [0]*3}]
    for data in excluded:
        try:
            Plan(data)
        except NoCertificate:
            continue
        raise ArithmeticError("Unexpected certificate")
    print("Three negative construction checks passed. Failure alone need not exclude a rate.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON of rational rows, rates, optional samples")
    parser.add_argument("--bits", type=int, default=16, help="target accuracy 2^(-bits)")
    options = parser.parse_args()
    if options.input is None:
        regression()
        return
    data = json.loads(options.input.read_text())
    try:
        plan = Plan(data)
    except NoCertificate as exc:
        print(json.dumps({"constructed": False, "reason": str(exc),
                          "scope": "This routine only tests the rational code construction."},
                         indent=2))
        return
    result = plan.describe(options.bits)
    result["constructed"] = True
    result["paths"] = [plan.test_path(sample, options.bits) for sample in data.get("samples", [])]
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
