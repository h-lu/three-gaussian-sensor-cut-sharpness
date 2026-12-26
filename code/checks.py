"""Exact comparisons with the full LP and with the realized codes."""
from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path
from random import Random

from sympy import Matrix, Rational, eye, zeros

from criterion import Program, TYPES, analyze, gamma_model, representation
from exact_lp import FullProgram
from prefix import NoCertificate, Plan, read_rows, write_rows
from linear import null, rank, require


def raw_bounds(model, program, width):
    """Compute the partition and exchange dimensions before graph reduction."""
    x = [read_rows(rows, width) for rows in model["readings"]]
    f = read_rows(model["target"], width)
    p = {}
    for s in TYPES:
        other = [a for i, a in enumerate(x) if not s >> i & 1]
        p[s] = f*null(Matrix.vstack(zeros(0, width), *other))
        require(rank(p[s]) == program.cuts[s], "raw cut image")
    for s in TYPES:
        singleton = [v for v in (1, 2, 4) if v & s]
        images = [p[v] for v in singleton]
        best = sum(rank(y) for y in images)-rank(Matrix.hstack(*images))
        for v in singleton:
            if v != s:
                c = p[s ^ v]
                best = max(best, rank(p[v])+rank(c)-rank(p[v].row_join(c)))
        require(best == program.partition_gain[s], "raw partition gap")
    for k in range(3):
        i, j = (h for h in range(3) if h != k)
        pairs = Matrix.vstack(x[j].row_join(zeros(x[j].rows, width)),
                              zeros(x[i].rows, width).row_join(x[i]),
                              x[k].row_join(-x[k]), f.row_join(f))
        t = f*null(pairs)[:width, :]
        require(rank(t) == program.crossing[k], "raw crossing rank")


def problem(rng):
    width = rng.randrange(1, 7)
    readings = [[[rng.randrange(-2, 3) for _ in range(width)]
                 for _ in range(rng.randrange(1, width+2))] for _ in range(3)]
    full = sum(readings, [])
    targets = [[int(v) for v in Matrix([[rng.randrange(-2, 3) for _ in full]])*Matrix(full)]
               for _ in range(rng.randrange(0, width+1))]
    model = {"readings": readings, "target": targets}
    program = Program(*representation(model))
    for mask in TYPES:
        other = sum([x for i, x in enumerate(readings) if not (mask >> i & 1)], [])
        expected = rank(Matrix(other+targets))-rank(Matrix(other))
        require(expected == program.cuts[mask], "complementary cut rank")
    raw_bounds(model, program, width)
    return model, program, width


def compare_programs():
    rng = Random(261226)
    vertices = cases = prices = passed = paths = 0
    counts = {"attainable": 0, "excluded": 0, "undecided": 0}
    for _ in range(40):
        model, program, width = problem(rng)
        full = FullProgram(program)
        extreme = program.vertices()
        vertices += len(extreme)
        choices = list(extreme)
        choices.extend(tuple(Rational(rng.randrange(4*width+2), 4) for _ in range(3))
                       for _ in range(4))
        for a in choices:
            result = program.test(a, True)
            require(result["passes"] == full.accepts(a), "direct LP feasibility")
            counts[result["operational"]] += 1
            cases += 1
        for p in [(1, 1, 1), (0, 2, 3),
                  tuple(Rational(rng.randrange(20), rng.randrange(1, 8)) for _ in range(3))]:
            result = program.price(p, True)
            require(Fraction(result["program_minimum"]) == full.price(p), "direct LP price")
            prices += 1
        for a in extreme:
            test = program.test(a, True)
            try:
                code = Plan(dict(model, rates=list(map(str, a))))
            except NoCertificate:
                require(not test["passes"], "unexpected failure")
                continue
            require(test["passes"], "unexpected construction")
            passed += 1
            for bits in (3, 26, 120):
                sample = [str(Fraction(rng.randrange(-1500, 1500), rng.randrange(1, 514)))
                          for _ in range(width)]
                code.test_path(sample, bits)
                paths += 1
    print(f"40 rational systems, {vertices} cut vertices, {passed} constructed, {paths} paths.")
    print(f"Full exact LP vs interval: {cases} budgets, {prices} price vectors, "
          f"{cases+prices} primal and dual equalities.")
    print(f"Test results: {counts}.")


def singleton_model(change):
    """The raw singleton system whose projected paths appear in examples_check.py."""
    a, b, c, d, e, f, x, y = (eye(8)[j, :] for j in range(8))
    blocks = [Matrix.vstack(*rows) for rows in ((a, b, y), (c, d, x), (e, f, x-y))]
    target = Matrix.vstack(a+e-x-y+change*x, c+e-4*x+y, b+d+f)
    return {"readings": list(map(write_rows, blocks)),
            "target": write_rows(target), "rates": [2, 2, 2]}


def check_path_inputs():
    for change in (0, 1):
        model = singleton_model(change)
        program = Program(*representation(model))
        require([program.cuts[s] for s in TYPES] == [2, 2, 3, 2, 3, 3, 3],
                "wrong singleton cuts")
        require(program.test((Rational(2),)*3, True)["passes"] == (change == 0),
                "path and interval comparison")
        try:
            code = Plan(model)
        except NoCertificate:
            require(change == 1, "positive instance rejected")
            continue
        require(change == 0, "negative instance accepted")
        for x, y in product(range(-4, 5), repeat=2):
            sample = [str(Fraction(x+3*j*y, 5)) for j in range(6)]+[x, y]
            code.test_path(sample, 32)
    print("Singleton example: path and interval tests agree, 81 exact binary paths.")


def check_permutations():
    """Relabel all examples, also changing the distinguished third block."""
    count = 0
    folder = Path(__file__).resolve().parents[1]/"examples"
    for file in sorted(folder.glob("*.json")):
        data = json.loads(file.read_text())
        reference = analyze(data, True)
        width = len(data["target"][0])
        raw_bounds(data, Program(*representation(data)), width)
        for order in permutations(range(3)):
            model = dict(data)
            for key in ("rates", "prices", "readings"):
                model[key] = [data[key][i] for i in order]
            changed = analyze(model, True)
            require(reference["cut_region_attainable"] == changed["cut_region_attainable"],
                    "permuted vertices")
            for key in ("operational", "minimal_cut_point", "passes", "zero_or_full_budget"):
                require(reference["supplied_rates"][key] == changed["supplied_rates"][key],
                        "permuted budget")
            require(changed["crossing_ranks"] == [reference["crossing_ranks"][i] for i in order],
                    "permuted crossing ranks")
            for key in ("cut_minimum", "nested_information_minimum", "outer_minimum",
                        "all_lower_bounds_minimum",
                        "program_minimum", "known_operational_leading_value"):
                require(reference["price_test"][key] == changed["price_test"][key],
                        "permuted prices")
            count += 1
    require(count == 36, "permutation inventory")
    print(f"All {count} permutations of the six rate and price examples agreed.")
    print("Raw and graph ranks agreed for 40 generated and six supplied models.")


def check_interfaces():
    model = gamma_model([3])
    invalid = [dict(model, rates=[1, 2]), dict(model, prices=[0, -1, 3]),
               dict(model, rates=[0.5]*3), dict(model, prices=[True, 1, 1]),
               dict(model, readings=[[], [], []]), dict(model, readings=[[], []]),
               dict(model, target=[[1]]), dict(model, target=[[]]),
               dict(model, rates="100"), dict(model, prices={"0": 0, "1": 1, "2": 2})]
    for data in invalid:
        try:
            analyze(data)
        except ValueError:
            continue
        raise ArithmeticError("accepted invalid criterion input")
    pgm = Program(*representation(model))
    require(pgm.test((1, 1, 0)) == pgm.test((Fraction(1), "1", Rational(0))),
            "exact numeric coercion")
    code = Plan(dict(model, rates=[1, 1, 0]))
    words = code.test_path(["-8/9", "17/19"], 17)["words"]
    for i, suffix in product(range(3), (False, True)):
        malformed = words.copy()
        malformed[i] = words[i]+"1" if suffix else words[i][:-1]
        try:
            code.decode(malformed, 17)
        except ArithmeticError:
            continue
        raise ArithmeticError("accepted altered word length")
    print(f"{len(invalid)} invalid models and six altered word lengths rejected.")


if __name__ == "__main__":
    compare_programs()
    check_path_inputs()
    check_permutations()
    check_interfaces()
