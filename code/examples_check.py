"""Finite certificates for the examples, projection ranks and path identities."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from sympy import Matrix, Rational, diag, eye, zeros

from criterion import Program, TYPES, analyze, gamma_model, representation
from exact_lp import FullProgram
from linear import basis, null, rank, require
from prefix import Plan, signed_prefix, write_rows


def path_certificate():
    # At sensors 1, 2 and 3 the independent private coordinates enter
    # along the indicated planes.  Each sensor sees one extra scalar.
    identity = eye(3)
    planes = (identity[:, [0, 2]], identity[:, [1, 2]],
              (identity[:, 0]+identity[:, 1]).row_join(identity[:, 2]))
    visible = (Matrix([[0, 1]]), Matrix([[1, 0]]), Matrix([[1, -1]]))
    target = Matrix([[-1, -1], [-4, 1], [0, 0]])
    altered = target.copy()
    altered[0, 0] += 1
    columns = Matrix.hstack(*[(b[:, k]*q).reshape(6, 1)
                              for b, q in zip(planes, visible) for k in range(2)])
    require(rank(columns) == rank(columns.row_join(target.reshape(6, 1))) == 5,
            "linear decomposition")
    require(rank(columns.row_join(altered.reshape(6, 1))) == 6, "failed test")
    for i in range(3):
        require(rank(planes[i]) == 2, "wrong private rank")
        for j in range(i):
            require(rank(planes[i].row_join(planes[j])) == 3, "wrong pair rank")
            require(rank(visible[i].col_join(visible[j])) == 2, "common hidden input")

    # A nonlinear choice on a dense partial grid.  The quotient is
    # (x,y); equality of the third visible value means matching x-y.
    functions = (lambda v: (2*v, -(v//3)),
                 lambda v: (3*v, v//3), lambda v: (v, -(v//3)))
    points = [(x, y) for x, y in product(range(-4, 5), repeat=2) if x % 3 >= y % 3]
    tables = {p: tuple(f(v) for f, v in zip(functions, (p[1], p[0], p[0]-p[1])))
              for p in points}
    for point, values in tables.items():
        image = sum((b*Matrix(v) for b, v in zip(planes, values)), zeros(3, 1))
        require(image+target*Matrix(point) == zeros(3, 1), "constant target")

    by_y, by_x, by_difference = (defaultdict(list) for _ in range(3))
    for p in points:
        by_x[p[0]].append(p)
        by_y[p[1]].append(p)
        by_difference[p[0]-p[1]].append(p)
    groups = defaultdict(list)
    for start in points:
        for first in by_y[start[1]]:
            for second in by_difference[first[0]-first[1]]:
                for end in by_x[second[0]]:
                    key = (start[0]-start[1], end[0]-end[1])
                    groups[key].append((start, first, second, end))

    tested = 0
    for paths in groups.values():
        left = paths[0]
        for right in paths[1:]:
            step = left[1][0]-left[0][0]-right[1][0]+right[0][0]
            require(step == left[3][1]-left[2][1]-right[3][1]+right[2][1],
                    "step mismatch")
            if not step:
                continue
            # Work with the integer numerator of each candidate R_i.
            matrix_rows = []
            for sensor in range(3):
                derivatives = []
                for offset in (0, 2):
                    derivatives.append(tuple(
                        tables[left[offset]][sensor][j]-tables[left[offset+1]][sensor][j]
                        - tables[right[offset]][sensor][j]+tables[right[offset+1]][sensor][j]
                        for j in (0, 1)))
                matrix_rows.append(derivatives)
            require(matrix_rows[0][0] == matrix_rows[1][1] == (0, 0), "hidden axes")
            require(all(a+b == 0 for a, b in zip(*matrix_rows[2])), "hidden sum")
            for col in range(2):
                a, b, c = (row[col] for row in matrix_rows)
                result = (a[0]+c[0], b[0]+c[0], a[1]+b[1]+c[1])
                require(all(result[j] == step*target[j, col] for j in range(3)),
                        "path lift")
            tested += 1
    require(tested > 100, "too few nondegenerate path comparisons")
    print("Singleton cuts 2, pair and full cuts 3. Decomposition ranks 5 and 6.")
    print(f"{len(points)} points, {sum(map(len, groups.values()))} paths, "
          f"{tested} nonzero comparisons to first paths.")


def digit_check():
    """Exhaust all digit differences through three places, then verify local covers."""
    differences = list(product(range(-3, 4), range(-1, 2), range(-1, 2)))
    require(13**17 < 2**64, "strict rational budget inequality")
    require(Fraction(15, 32)+2*Fraction(47, 64) == Fraction(31, 16), "total budget")
    for n in (1, 2, 3):
        zero = tested = 0
        for digits in product(differences, repeat=n):
            relation = target = 0
            for a, b, c in digits:
                require(abs(3*a+b-2*c) <= 12, "no carry")
                relation = 13*relation+3*a+b-2*c
                target = 13*target+3*a+3*b
            if not relation:
                zero += 1
                require(not target and all(a == c == -b for a, b, c in digits), "digit identity")
            tested += 1
        require(zero == 3**n, "zero relation count")
        print(f"Base 13, {n} digits, {tested} differences, {zero} with zero relation.")
    # Actual local covering by greedy translates. This finite construction
    # tests coverage and the encoder map, independently of asymptotic lengths.
    bound = 5*13**2
    lengths, local, hit_words = [], [], []
    for scale, count in [(3, 4), (1, 2), (2, 2)]:
        errors = sorted(5*scale*(13*x+y) for x, y in product(range(count), repeat=2))
        require(max(errors) < bound, "box size")
        covers = {}
        for shift in range(-bound, bound+1):
            covers[shift] = sum(1 << (e+shift) for e in errors if 0 <= e+shift < bound)
        pending = (1 << bound)-1
        chosen = []
        while pending:
            shift = max(covers, key=lambda a: (covers[a] & pending).bit_count())
            require(covers[shift] & pending, "greedy cover stalled")
            chosen.append(shift)
            pending &= ~covers[shift]
        hits = [next(j for j, s in enumerate(chosen) if x-s in errors) for x in range(bound)]
        require(sum(hits)*len(errors) <= bound*(4*bound+1), "uniform first-hit estimate")
        width = ((4*bound)//len(errors)).bit_length()
        divisor = 1 << width

        def hit_word(index):
            quotient, remainder = divmod(index, divisor)
            return "1"*quotient+"0"+format(remainder, f"0{width}b")

        dictionary = [hit_word(j) for j in range(len(chosen))]
        alphabet = sorted(dictionary)
        require(all(not b.startswith(a) for a, b in zip(alphabet, alphabet[1:])),
                "prefix-free translate words")
        require(all(int(word[-width:], 2)+word.index("0")*divisor == i
                    for i, word in enumerate(dictionary)), "index reverse map")
        lengths.append(len(chosen))
        local.append(hits)
        hit_words.append(dictionary)
    print(f"Local translate counts {lengths} for every index 0 through {bound-1}.")

    # Normalize the first two coarse parts to zero. The actual words include
    # the possible coarse carry of the third reading. The two possible
    # fractional carries cover every real input at this finite scale.
    first_groups = defaultdict(list)
    for i, hit in enumerate(local[0]):
        first_groups[signed_prefix(0)+hit_words[0][hit]].append(i)
    second = [signed_prefix(0)+hit_words[1][hit] for hit in local[1]]
    third = [signed_prefix(t//bound)+hit_words[2][local[2][t % bound]]
             for t in range(2*bound)]
    total = triples = 0
    for first, indices in first_groups.items():
        decoder = {}
        for i in indices:
            for j in range(bound):
                for carry in (0, 1):
                    words = (first, second[j], third[i+j+carry])
                    value = i+3*j
                    require(decoder.setdefault(words, value) == value, "same-word target collision")
                    total += 1
        triples += len(decoder)
    require(total == 2*bound*bound and triples < total, "digit words failed to group inputs")
    print(f"Base 13, two places: {total} index and carry cases, {triples} distinct word triples.")


def spectral_check():
    """Cross-check the eigenspace criterion, including nonsemisimple cases."""
    cases = [
        (diag(2, 3, 4), 1),
        (diag(2, 2, 3), 2),
        (diag(-1, -1), 2),
        (Matrix([[2, 1], [0, 2]]), 1),
        (Matrix([[0, 2], [1, 0]]), 0),
        (diag(Rational(-7, 3), Rational(5, 2), Rational(5, 2)), 2),
        (Matrix([[0, -1], [1, 0]]), 0),
    ]
    budgets = 0
    for gamma, d in cases:
        m = gamma.rows
        data = gamma_model([2]*m)
        data["target"] = write_rows(eye(m).row_join(gamma))
        pgm = Program(*representation(data))
        require([pgm.cuts[s] for s in TYPES] == [0, 0, m, 0, m, m, m], "spectral cuts")
        require(pgm.bound(())[1] == m-d, "least rational line rank")
        require(pgm.price((1, 1, 1), True)["program_minimum"] ==
                str(max(m+d, Rational(3*m, 2))), "sum formula")
        for k, i in product(range(2*m+1), range(3)):
            u = Rational(k, 4)
            a = [m-u]*3
            a[i] = u
            trial = pgm.test(a, True)
            require(trial["minimal_cut_point"], "not a minimal point")
            require(trial["operational"] == ("attainable" if u <= m-d else "excluded"),
                    "segment classification")
            budgets += 1
    print(f"Seven spectral matrices, exact classifications at {budgets} edge budgets.")


def quantitative_check():
    """Test the nonharmonic inequality, a negative ratio, and the second-moment cap."""
    models = [
        (Matrix([[3, 0, 1], [0, 3, 0], [0, 0, 4]]), "60/13", 0),
        (diag(Rational(-3, 5), Rational(-3, 5), 3), "95/21", 0),
        (diag(2, 2, 2), "36/7", 3),
        (diag(Rational(1, 2), Rational(1, 2), 3), "5", 2),
        (diag(-1, -1, 4), "5", 2),
        (diag(Rational(1, 4)), "30/19", 0),
    ]
    for gamma, predicted, crossing in models:
        m = gamma.rows
        r = eye(2*m)
        r[0, -1] = 2
        x, y = r[:m, :], r[m:, :]
        u = eye(m)
        u[0, -1] += 1
        # Different local bases at the three sensors and at the target.
        data = {"readings": list(map(write_rows, (u*x, u.T*y, x+y))),
                "target": write_rows(u.T*(x+gamma*y))}
        pgm = Program(*representation(data))
        require(pgm.spectral is not None and max(pgm.crossing) == crossing,
                "harmonic rank")
        require(pgm.outer[7] == m+min(2, crossing), "second-moment cap")
        price = pgm.price((1, 1, 1), True)
        require(price["all_lower_bounds_minimum"] == predicted, "quantitative price")
        if crossing == 3:
            require(price["known_operational_leading_value"] is None,
                    "uniform and mean square constraints confused")
    print("Six quantitative sum checks after local changes of basis, including rank three.")


def shared_check(data):
    """Check the rank identities corresponding to both uses of a shared lift.

    Coordinates in the latent vector are (p0,p,q,f,g,h,t). The t shift
    is separately visible only at sensors 2 and 3. Its first block mixes
    p+t and h+2t. The joint zero-target variation in h occurs in blocks 1,2.
    """
    blocks, target = representation(data)
    a = Matrix.hstack(*blocks)
    d = null(target.T).T
    support = Matrix.vstack(*(Matrix(m).applyfunc(Rational) for m in data["readings"]))
    goal = Matrix(data["target"]).applyfunc(Rational)
    require(a*support == target*goal and d*a*support == zeros(d.rows, 7), "support")
    require(rank(support) == 7 == a.cols-rank(d*a), "support rank")
    cuts = Program(blocks, target)
    require([cuts.cuts[s] for s in TYPES] == [1, 1, 3, 1, 3, 2, 4], "hidden cuts")
    require(cuts.test((1, 2, 2), True)["tight_cuts"] == ["1", "12", "13"], "tight rows")
    require(cuts.test((Rational(3, 2),)*3, True)["operational"] == "excluded",
            "shared interior of minimal segment")
    # Supported motions on the three tight cuts span exactly t=0.
    offsets = [0, 4, 8, 11]

    def outside(s):
        return [k for i in range(3) if not s >> i & 1 for k in range(offsets[i], offsets[i+1])]

    coeffs = basis(*(null(support[outside(s), :]) for s in (1, 3, 5)))
    require(rank(coeffs) == 6 and coeffs[6, :] == zeros(1, 6), "active space")
    active = support[:, :6]
    kernel = basis(active*null(goal[:, :6]))
    h_motion, w = support[:, 5], support[:, 6]
    lifted = w-2*h_motion
    require(rank(kernel) == 2 and a*lifted == zeros(a.rows, 1), "target kernel")
    require(rank(kernel[:4, :].row_join(w[:4, :])) == rank(kernel[:4, :])+1,
            "nonzero hidden quotient")
    require(lifted[:4, :] == Matrix([0, 1, 0, 0]), "lift at hidden sensor")
    rows = [list(range(offsets[i], offsets[i+1])) for i in range(3)]

    def place(i, m):
        return eye(11)[:, rows[i]]*m

    v = [place(i, basis(active[sel, :])) for i, sel in enumerate(rows)]
    require([rank(x) for x in v] == [4, 3, 2], "active dimensions")
    joint = h_motion.row_join(lifted)
    require(rank(joint) == 2 and a*joint == zeros(a.rows, 2), "joint null directions")
    tests = 0
    for lost in (0, 1):
        # Test both the full local uncertainty and a positive singleton deficit.
        local = [eye(11)[:, [1, 3] if lost else [1, 2, 3]], eye(11)[:, [6]], zeros(11, 0)]
        enlarged = list(local)
        for i in (1, 2):
            enlarged[i] = local[i].row_join(place(i, lifted[rows[i], :]))
        base = Matrix.hstack(*local)
        z = Matrix.hstack(*enlarged)
        require(rank(z) == rank(base)+2, "two separate occurrences")
        require(rank(z.row_join(joint)) == rank(z), "joint containment")
        require(rank(a*z) == rank(d*a*z) == rank(z)-2, "no projection loss")
        for mask in range(8):
            fill = Matrix.hstack(zeros(11, 0), *(v[i] for i in range(3) if mask >> i & 1))
            before = rank(d*a*base.row_join(fill))
            after = rank(d*a*z.row_join(fill))
            require(before >= rank(base)-1+lost*(mask & 1), "active bound")
            require(after == before+1 >= rank(a*z)+lost*(mask & 1), "lifted projection")
            tests += 1
    print(f"Shared coordinate: {tests} simultaneous subset rank checks, both deficits.")


def examples():
    base = Path(__file__).resolve().parents[1]/"examples"
    summary = {}
    for path in sorted(base.glob("*.json")):
        data = json.loads(path.read_text())
        pgm = Program(*representation(data))
        full = FullProgram(pgm)
        record = analyze(data, True)
        test, price = record["supplied_rates"], record["price_test"]
        require(full.accepts(data["rates"]) == test["passes"], "example LP budget")
        require(full.price(data["prices"]) == Fraction(price["program_minimum"]),
                "example LP price")
        if path.stem == "shared":
            shared_check(data)
        if path.stem == "diagonal223":
            require(record["crossing_ranks"] == [2, 0, 0] and record["outer_equals_program"],
                    "sharp augmented region")
            require(price["known_operational_leading_value"] == "5", "exact sum five")
        if path.stem == "digits":
            require(price["all_lower_bounds_minimum"] == "21/13" and
                    price["known_operational_leading_value"] is None, "scalar gap status")
        if path.stem == "free":
            require(price["cut_minimum"] == "2" and
                    price["known_operational_leading_value"] == "3", "zero price gap")
        if path.stem == "edge":
            require(test["minimal_cut_point"] and test["operational"] == "excluded" and
                    price["cuts_sharp"], "different points of the same exposed face")
        if test["passes"]:
            plan = Plan(data)
            record["design"] = plan.describe(24)
            record["paths"] = [plan.test_path(point, 24) for point in data["samples"]]
        # Realize the price upper bound even when the supplied budget fails.
        upper_plan = Plan(dict(data, rates=price["program_rates"]))
        record["price_design"] = upper_plan.describe(24)
        width = upper_plan.target.cols
        points = [[0]*width, [str(Fraction((-1)**j*(2*j+1), j+2)) for j in range(width)]]
        record["price_paths"] = [upper_plan.test_path(x, 24) for x in points]
        record["price_samples"] = points
        summary[path.stem] = record
        print(path.name, "rate test", test["operational"], "cuts sharp at prices",
              price["cuts_sharp"], "LP lower and program upper",
              price["all_lower_bounds_minimum"], price["program_minimum"])
    require(len(summary) == 6, "example inventory")
    output_dir = Path(__file__).resolve().parents[1]/"build"
    output_dir.mkdir(exist_ok=True)
    (output_dir/"certificates.json").write_text(json.dumps(summary, indent=2, sort_keys=True)+"\n")


if __name__ == "__main__":
    path_certificate()
    digit_check()
    spectral_check()
    quantitative_check()
    examples()
