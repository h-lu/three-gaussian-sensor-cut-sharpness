"""Exact rational input for the three-sensor program of Definition 2.3.

Use --input path.json for three lists of reading rows and a target row list
in the same underlying coordinates.  Entries must be integers or rational
strings. With no input this runs local regressions. The output distinguishes
an excluded budget from a failure of the sufficient condition alone.
Prices are optional.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path

from sympy import Matrix, Poly, QQ, Rational, Symbol, eye, zeros

from linear import basis, intersection, null, rank, require
from spectral import spectral_bounds, vertices as lower_vertices


TYPES = tuple(range(1, 8))
PRICES = sorted({v for p in [(1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 1)]
                 for v in permutations(p)})


def rational(x):
    if type(x) not in (int, str):
        raise ValueError("Use integers or fraction strings, e.g. 3 or \"5/7\"")
    f = Fraction(x)
    return Rational(f.numerator, f.denominator)


def exact_triple(values, name):
    """Keep all divisions exact even for direct calls with Python integers."""
    if isinstance(values, (str, bytes, dict)) or not hasattr(values, "__iter__"):
        raise ValueError(f"Supply a list of three nonnegative {name}")
    result = tuple(x if isinstance(x, Rational) else
                   Rational(x.numerator, x.denominator) if isinstance(x, Fraction) else
                   rational(x) for x in values)
    if len(result) != 3 or min(result) < 0:
        raise ValueError(f"Supply three nonnegative {name}")
    return result


def encode_mask(mask):
    return "".join(str(i+1) for i in range(3) if mask >> i & 1)


def clean_rows(rows, width):
    if not rows:
        return zeros(0, width)
    if any(len(r) != width for r in rows):
        raise ValueError("All rows must have the same length")
    raw = Matrix([[rational(x) for x in r] for r in rows])
    return basis(raw.T).T


def representation(data):
    if len(data["readings"]) != 3:
        raise ValueError("Exactly three sensors are required")
    tables = data["readings"]+[data["target"]]
    width = next((len(row) for rows in tables for row in rows), 1)
    if width < 1:
        raise ValueError("Use [] for an empty sensor or target")
    a, b, c, target = [clean_rows(rows, width) for rows in tables]
    readings = Matrix.vstack(a, b, c)
    if rank(readings) != rank(readings.col_join(target)):
        raise ValueError("Target is not determined by the three readings")
    # Relations of the readings and the target, with A x = B y.
    relations = null(readings.col_join(-target).T).T
    offsets = (0, a.rows, a.rows+b.rows, readings.rows)
    blocks = [relations[:, i:j] for i, j in zip(offsets, offsets[1:])]
    return blocks, relations[:, readings.rows:]


def partitions(mask):
    """Yield partitions of a sensor mask once each."""
    if not mask:
        yield ()
        return
    pivot = mask & -mask
    for subset in TYPES:
        if subset & pivot and subset & mask == subset:
            for rest in partitions(mask ^ subset):
                yield (subset, *rest)


def crossing_ranks(blocks, target):
    """Solve A_i u_i + A_k z = B t and A_j w_j + A_k z = -B t."""
    ranks = []
    for k, common in enumerate(blocks):
        a, b = [v for i, v in enumerate(blocks) if i != k]
        first = Matrix.hstack(a, zeros(b.rows, b.cols), common, -target)
        second = Matrix.hstack(zeros(a.rows, a.cols), b, common, target)
        pairs = null(first.col_join(second))
        ranks.append(rank(pairs[pairs.rows-target.cols:, :]))
    return tuple(ranks)


def least_line_rank(fixed, x, y):
    """The minimum over rational projective lines, by one maximal minor."""
    def finite_matrix(value):
        return fixed.row_join(x+value*y)

    # Degree of any minor is at most the number of varying columns
    # and at most the row count. A nonzero polynomial of that degree
    # cannot vanish at all these values.
    count = min(x.cols, x.rows)+1
    generic, sample = max((rank(finite_matrix(t)), t) for t in range(count))
    if generic == 0:
        return 0
    trial = finite_matrix(sample)
    cols = list(trial.rref()[1])
    rows = list(trial[:, cols].T.rref()[1])
    t = Symbol("t")
    minor = Poly(finite_matrix(t).extract(rows, cols).det(method="domain-ge"), t, domain=QQ)
    require(minor.eval(sample) != 0 and len(rows) == generic, "missing maximal minor")
    return min([rank(fixed.row_join(y)), generic]
               + [rank(finite_matrix(root)) for root in minor.ground_roots()])


def sum_price(mask, p):
    return sum(v for i, v in enumerate(p) if mask >> i & 1)


def chain(p):
    return [tuple(s for s in TYPES if sum_price(s, p) >= m)
            for m in range(1, sum(p)+1)]


class Program:
    def __init__(self, blocks, target):
        self.dimensions = tuple(a.cols for a in blocks)
        self.sizes = tuple(rank(a) for a in blocks)
        self.cuts = {}
        self.ordinary = {}
        self.ranks = {}
        d = null(target.T).T
        variations = {}
        for mask in TYPES:
            selected = [a for i, a in enumerate(blocks) if mask >> i & 1]
            all_rows = basis(*selected)
            self.cuts[mask] = all_rows.cols+rank(target)-rank(all_rows.row_join(target))
            variations[mask] = basis(intersection([all_rows, target]))
            require(variations[mask].cols == self.cuts[mask], "cut image")
            self.ordinary[mask] = basis(d*intersection(selected))
        self.partition_gain = {}
        for mask in TYPES:
            self.partition_gain[mask] = max(
                sum(self.cuts[s] for s in parts)-basis(*(variations[s] for s in parts)).cols
                for parts in partitions(mask))
        self.crossing = crossing_ranks(blocks, target)
        self.outer = {s: self.cuts[s]+self.partition_gain[s] for s in TYPES}
        self.outer[7] = max(self.outer[7], self.cuts[7]+min(2, max(self.crossing)))
        self.spectral, self.extra = spectral_bounds(blocks, d, target.cols)
        self._vertices = {}
        a, b, c = blocks
        equations = null(Matrix.hstack(a, b, -c))
        # Use the whole relation space, including redundant and zero columns.
        pair = Matrix.vstack(d*a*equations[:a.cols, :],
                             d*b*equations[a.cols:a.cols+b.cols, :])
        pair = basis(pair)
        self.x, self.y = pair[:d.rows, :], pair[d.rows:, :]

    def bound(self, selected):
        key = tuple(sorted(selected))
        if key not in self.ranks:
            fixed = basis(zeros(self.x.rows, 0), *(self.ordinary[s] for s in key))
            self.ranks[key] = (fixed.cols, least_line_rank(fixed, self.x, self.y),
                               rank(Matrix.hstack(fixed, self.x, self.y)))
        return self.ranks[key]

    def vertices(self, strengthened=False):
        if strengthened in self._vertices:
            return self._vertices[strengthened]
        caps = self.outer if strengthened else self.cuts
        result = set()
        for masks in combinations(TYPES, 3):
            lhs = Matrix([[int(s >> i & 1) for i in range(3)] for s in masks])
            if lhs.det() == 0:
                continue
            vertex = tuple(lhs.inv()*Matrix([caps[s] for s in masks]))
            if all(sum_price(s, vertex) >= caps[s] for s in TYPES):
                result.add(vertex)
        self._vertices[strengthened] = tuple(sorted(result))
        return self._vertices[strengthened]

    def lower_price(self, price):
        """Minimize on the strengthened bounds and applicable spectral rows."""
        if not self.extra:
            points = self.vertices(True)
        else:
            if "quantitative" not in self._vertices:
                rows = [(tuple((s >> i) & 1 for i in range(3)), self.outer[s])
                        for s in TYPES]
                self._vertices["quantitative"] = lower_vertices(rows+list(self.extra))
            points = self._vertices["quantitative"]
        return min(sum(v*p for v, p in zip(a, price)) for a in points)

    def interval(self, rates):
        rates = exact_triple(rates, "rate coefficients")
        _, one, two = self.bound(())
        lower, upper = Rational(0), min(Rational(one), Rational(two, 2))
        reasons = ["nonnegativity", "empty collection"]
        for p in PRICES:
            rhs = [self.bound(selected) for selected in chain(p)]
            demand = sum(p[i]*(self.sizes[i]-rates[i]) for i in range(3))
            for js in product(range(3), repeat=len(rhs)):
                # (sum j - sum p) u <= sum r_j - demand.
                coefficient = sum(js)-sum(p)
                value = sum(row[j] for row, j in zip(rhs, js))-demand
                witness = {"price": p, "ranks_used": js,
                           "coefficient": coefficient, "rhs": str(value)}
                if not coefficient and value < 0:
                    return None, [witness]
                if coefficient > 0 and value/coefficient < upper:
                    upper, reasons[1] = value/coefficient, witness
                if coefficient < 0 and value/coefficient > lower:
                    lower, reasons[0] = value/coefficient, witness
                if lower > upper:
                    return None, reasons
        return (lower, upper), []

    def realize_weights(self, rates, u):
        """Use the greedy maxima in the twelve open ordering cones."""
        def cap(selected):
            return min(v-j*u for j, v in enumerate(self.bound(selected)))

        greedy = {}
        for sorted_price in [(6, 3, 2), (4, 3, 2)]:
            for price in permutations(sorted_price):
                prefix, weights = [], {}
                for s in sorted(TYPES, key=lambda mask: -sum_price(mask, price)):
                    before = cap(prefix)
                    prefix.append(s)
                    weights[s] = cap(prefix)-before
                v = tuple(sum(weights[s] for s in TYPES if s >> i & 1) for i in range(3))
                greedy[v] = weights
        needed = [self.sizes[i]-rates[i]-u for i in range(3)]
        # A vertex of the mixture polytope has <=4 positive coefficients.
        for size in range(1, min(4, len(greedy))+1):
            for support in combinations(greedy, size):
                for tight in combinations(range(3), size-1):
                    lhs = Matrix([[1]*size]+[[v[i] for v in support] for i in tight])
                    if not lhs.det():
                        continue
                    alpha = lhs.inv()*Matrix([1]+[needed[i] for i in tight])
                    if min(alpha) < 0:
                        continue
                    if any(sum(a*v[i] for a, v in zip(alpha, support)) < needed[i]
                           for i in range(3)):
                        continue
                    weights = {s: sum(a*greedy[v][s] for a, v in zip(alpha, support))
                               for s in TYPES}
                    require(min(weights.values()) >= 0, "negative ordinary weight")
                    return weights
        raise ArithmeticError("Interval test passed but no mixture was found")

    def test(self, rates, audit=False):
        rates = exact_triple(rates, "rate coefficients")
        bounds, reasons = self.interval(rates)
        violated = [s for s in TYPES if sum_price(s, rates) < self.cuts[s]]
        outside = [s for s in TYPES if sum_price(s, rates) < self.outer[s]]
        extra = [index for index, (row, cap) in enumerate(self.extra)
                 if sum(v*x for v, x in zip(row, rates)) < cap]
        tight = [s for s in TYPES if sum_price(s, rates) == self.cuts[s]]
        covered = all(any(s >> i & 1 for s in tight) for i in range(3))
        endpoint = any(v == 0 or v >= d for v, d in zip(rates, self.dimensions))
        result = {"rates": list(map(str, rates)), "passes": bounds is not None,
                  "violated_cuts": list(map(encode_mask, violated)),
                  "violated_outer_bounds": list(map(encode_mask, outside)),
                  "violated_extra_rows_zero_based": extra,
                  "tight_cuts": list(map(encode_mask, tight)),
                  "minimal_cut_point": bool(covered and not violated),
                  "zero_or_full_budget": bool(endpoint)}
        if bounds:
            require(not outside and not extra, "inner program violates a strengthened bound")
            result["operational"] = "attainable"
        elif outside or extra or covered or endpoint:
            result["operational"] = "excluded"
        else:
            result["operational"] = "undecided"
        if bounds is None:
            result["incompatible_conditions"] = reasons
            return result
        u = bounds[0]
        weights = self.realize_weights(rates, u)
        if audit:
            for flags in product((False, True), repeat=7):
                selected = [s for s, bit in zip(TYPES, flags) if bit]
                for j, value in enumerate(self.bound(selected)):
                    require(sum(weights[s] for s in selected)+j*u <= value,
                            "full rank check")
            for i, r in enumerate(rates):
                total = sum(weights[s] for s in TYPES if s >> i & 1)
                require(total+u >= self.sizes[i]-r, "local witness")
        result["interval"] = list(map(str, bounds))
        result["ordinary"] = {encode_mask(s): str(weights[s]) for s in TYPES}
        result["special"] = str(u)
        return result

    def information(self, price):
        """Exact coefficients in (2.5) and the nested combination in Section 2.2."""
        price = exact_triple(price, "prices")
        value, vertex = min((sum(a*b for a, b in zip(v, price)), v)
                            for v in self.vertices())
        active = [s for s in TYPES if sum_price(s, vertex) == self.cuts[s]]
        # At this vertex the price is a nonnegative combination of its tight
        # rows. At most three independent rows suffice. Complete to a basis
        # of active rows if fewer have positive multipliers.
        for selected in combinations(active, 3):
            rows = Matrix([[(s >> i) & 1 for i in range(3)] for s in selected])
            if not rows.det():
                continue
            coefficients = rows.T.inv()*Matrix(price)
            if min(coefficients) >= 0:
                multipliers = {s: c for s, c in zip(selected, coefficients) if c}
                break
        else:
            raise ArithmeticError("No optimal cut multipliers at a minimizing vertex")

        previous, nested = 0, {}
        for level in sorted(set(price)):
            if level > previous:
                support = sum(1 << i for i, v in enumerate(price) if v >= level)
                nested[support] = level-previous
            previous = level

        def information_value(weights):
            for i, cost in enumerate(price):
                total = sum(x for s, x in weights.items() if s >> i & 1)
                require(total == cost, "cut prices do not add up")
            return sum(x*self.cuts[s] for s, x in weights.items())

        lower = information_value(nested)
        require(lower <= value == information_value(multipliers), "cut duality")
        return {"cut_minimum": str(value), "cut_minimizer": list(map(str, vertex)),
                "cut_multipliers": {encode_mask(s): str(x) for s, x in multipliers.items()},
                "nested_information_minimum": str(lower),
                "nested_multipliers": {encode_mask(s): str(x) for s, x in nested.items()}}

    def price(self, price, audit=False):
        """Optimize over the program and compare against the exposed cut face."""
        price = exact_triple(price, "prices")
        _, one, two = self.bound(())
        top = min(Rational(one), Rational(two, 2))
        points = {Rational(0), top}
        # Only the seven initial segments of this order affect the optimum.
        ordered = sorted(TYPES, key=lambda s: -sum_price(s, price))
        prefix, rows = [], []
        for s in ordered:
            prefix.append(s)
            ranks = self.bound(prefix)
            rows.append(ranks)
            for j, k in combinations(range(3), 2):
                u = Rational(ranks[k]-ranks[j], k-j)
                if 0 <= u <= top:
                    points.add(u)

        def evaluate(u):
            value, weights = 0, {}
            for t, ranks in zip(ordered, rows):
                after = min(r-j*u for j, r in enumerate(ranks))
                weights[t] = after-value
                value = after
            rates = tuple(self.sizes[i]-u-sum(weights[s] for s in TYPES if s >> i & 1)
                          for i in range(3))
            require(min(rates) >= 0 and min(weights.values()) >= 0, "greedy coordinates")
            return sum(v*p for v, p in zip(rates, price)), rates, u, weights

        cost, rates, star, weights = min(evaluate(u) for u in points)
        information = self.information(price)
        cut = Rational(information["cut_minimum"])
        outer = min(sum(v*p for v, p in zip(r, price)) for r in self.vertices(True))
        lower = self.lower_price(price)
        require(cost >= lower >= outer >= cut, "program violated a lower bound")
        if audit:
            for flags in product((False, True), repeat=7):
                selected = [s for s, bit in zip(TYPES, flags) if bit]
                for j, value in enumerate(self.bound(selected)):
                    require(sum(weights[s] for s in selected)+j*star <= value,
                            "price weight witness failed")
            require(self.test(rates, True)["passes"], "greedy witness rejected")
        known = str(cost) if cost == lower or 0 in price else None
        return {"prices": list(map(str, price)), **information,
                "outer_minimum": str(outer), "all_lower_bounds_minimum": str(lower),
                "program_minimum": str(cost),
                "cuts_sharp": bool(cost == cut),
                "program_rates": list(map(str, rates)), "special": str(star),
                "ordinary": {encode_mask(s): str(weights[s]) for s in TYPES},
                "known_operational_leading_value": known}


def analyze(data, audit=False):
    program = Program(*representation(data))
    tests = [program.test(a, audit) for a in program.vertices()]
    extra = [program.test(a, audit) for a in program.vertices(True)
             if a not in program.vertices()]
    passed = {tuple(t["rates"]) for t in tests+extra if t["passes"]}
    exact = all(tuple(map(str, a)) in passed for a in program.vertices(True))
    result = {"cuts": {encode_mask(s): v for s, v in program.cuts.items()},
              "cut_region_attainable": all(t["passes"] for t in tests),
              "vertices": tests,
              "partition_gain": {encode_mask(s): v for s, v in program.partition_gain.items()},
              "crossing_ranks": list(program.crossing),
              "spectral_model": program.spectral,
              "outer_bounds": {encode_mask(s): v for s, v in program.outer.items()},
              "outer_vertices": [list(map(str, a)) for a in program.vertices(True)],
              "additional_vertex_tests": extra,
              "outer_equals_program": exact}
    if "rates" in data:
        result["supplied_rates"] = program.test(data["rates"], audit)
    if "prices" in data:
        result["price_test"] = program.price(data["prices"], audit)
    return result


def gamma_model(eigenvalues):
    m = len(eigenvalues)
    x, y = eye(2*m)[:m, :], eye(2*m)[m:, :]
    target = x+Matrix.diag(*eigenvalues)*y
    return {"readings": [[[str(t) for t in row] for row in a.tolist()] for a in (x, y, x+y)],
            "target": [[str(t) for t in row] for row in target.tolist()]}


def regression():
    require(len(PRICES) == 10, "number of price rays")
    for eigenvalues in ((2, 3, 4), (2, 2, 3)):
        data = gamma_model(eigenvalues)
        data.update(prices=[1, 1, 1], rates=["3/2"]*3)
        result = analyze(data, True)
        good = len(set(eigenvalues)) == 3
        require(result["cut_region_attainable"] == good, "whole region")
        require(result["price_test"]["cuts_sharp"] == good, "sum price")
        require(result["supplied_rates"]["operational"] ==
                ("attainable" if good else "excluded"), "spectral classification")
        price = result["price_test"]
        print(f"Diagonal {eigenvalues}, cuts sharp {good}, sum minima "
              f"{price['cut_minimum']} (cuts), {price['program_minimum']} (program).")
    reference = Program(*representation(gamma_model((2, 2, 3))))
    info = reference.price([1, 1, 1], True)
    require(info["nested_information_minimum"] == "3" and info["nested_multipliers"] == {"123": "1"}
            and info["cut_multipliers"] == {"12": "1/2", "13": "1/2", "23": "1/2"}
            and info["cut_minimum"] == "9/2" and info["known_operational_leading_value"] == "5",
            "information and operational values")
    free = reference.price([0, 0, 0], True)
    require(free["cut_minimum"] == free["nested_information_minimum"] ==
            free["known_operational_leading_value"] == "0", "all prices zero")
    print("Diagonal (2, 2, 3): nested information 3, optimized cuts 9/2, actual sum 5.")
    model = gamma_model((3,))
    for triple, result in [(["1/2"]*3, "excluded"),
                           (["1/4", "3/4", "3/4"], "excluded"),
                           (["15/32", "47/64", "47/64"], "undecided"),
                           ([0, 1, 1], "attainable")]:
        model.update(rates=triple)
        out = analyze(model, True)["supplied_rates"]
        require(out["operational"] == result, "scope of converse")
        if result == "undecided":
            require(not out["violated_cuts"] and not out["tight_cuts"], "not interior")
        print(f"Gamma=3 at {triple}, criterion returns {result}.")
    for p, sharp in [([1, 1, 1], False), ([2, 1, 1], True), ([0, 1, 1], True)]:
        model.update(prices=p)
        result = analyze(model, True)["price_test"]
        require(result["cuts_sharp"] == sharp, "weighted sharpness")
        print("Gamma=3, prices", p, "cuts sharp", sharp)
    cases = [
        {"readings": [[], [], []], "target": []},
        {"readings": [[[1]], [[2]], [[-1]]], "target": [[1]]},
        {"readings": [[[1, 0], [1, 0]], [[0, 1]], []], "target": [[1, 1]]},
        {"readings": [[[1, 0]], [[0, 1]], [[1, 1]]], "target": [[1, 0], [0, 1]]},
    ]
    for case in cases:
        case.update(prices=["2/3", "4/5", 0])
        require(analyze(case, True)["cut_region_attainable"], "simple plant")
    print("Empty blocks, dependent readings, duplicates, and full targets passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON file of rational input rows")
    parser.add_argument("--audit", action="store_true", help="also verify all original rank rows")
    options = parser.parse_args()
    if options.input:
        print(json.dumps(analyze(json.loads(options.input.read_text()), options.audit),
                         indent=2, ensure_ascii=False))
    else:
        regression()
