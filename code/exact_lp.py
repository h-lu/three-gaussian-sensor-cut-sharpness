"""Cross-check the interval and price algorithms without a floating-point LP.

Maximize c x subject to A x <= b, x >= 0 and b >= 0. The small dictionary
keeps one column per original variable regardless of slack count. Each
reported optimum is checked against primal and dual witnesses in the
original inequalities. This routine is for the finite test suite only.
"""
from fractions import Fraction as F
from itertools import product

from criterion import TYPES
from linear import require


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True) if x and y)


def simplex(matrix, bounds, objective):
    matrix = [[F(v) for v in row] for row in matrix]
    bounds = list(map(F, bounds))
    objective = list(map(F, objective))
    n = len(objective)
    m = len(bounds)
    require(len(matrix) == m and all(len(row) == n for row in matrix), "LP shape")
    require(min(bounds) >= 0, "LP needs a feasible origin")
    # Dictionary equations are x_B = r - T x_N, with objective const + q x_N.
    t = [row.copy() for row in matrix]
    r, q = bounds.copy(), objective.copy()
    basic, free = list(range(n, n+m)), list(range(n))
    while True:
        available = [j for j in range(n) if q[j] > 0]
        if not available:
            break
        j = min(available, key=free.__getitem__)
        ratios = [(r[i]/t[i][j], basic[i], i) for i in range(m) if t[i][j] > 0]
        require(ratios, "unexpected unbounded objective")
        minimum, _, i = min(ratios)
        pivot = t[i][j]
        t[i][j] = F(1)
        new = [v/pivot for v in t[i]]
        t[i], r[i] = new, minimum
        for k in range(m):
            if k == i or not t[k][j]:
                continue
            scale, t[k][j] = t[k][j], F(0)
            r[k] -= scale*minimum
            t[k] = [a-scale*b if b else a for a, b in zip(t[k], new)]
        scale, q[j] = q[j], F(0)
        q = [a-scale*b if b else a for a, b in zip(q, new)]
        basic[i], free[j] = free[j], basic[i]

    x, dual = [F(0)]*n, [F(0)]*m
    for column, v in zip(basic, r):
        if column < n:
            x[column] = v
    for column, v in zip(free, q):
        if column >= n:
            dual[column-n] = -v
    require(min(x) >= 0 and min(dual) >= 0, "nonnegative primal and dual")
    require(all(dot(row, x) <= b for row, b in zip(matrix, bounds)), "primal feasibility")
    require(all(dot(col, dual) >= c for col, c in zip(zip(*matrix), objective)),
            "dual feasibility")
    require(dot(x, objective) == dot(dual, bounds), "primal and dual objective")
    return dot(x, objective)


class FullProgram:
    """Uses all 384 rows, sharing only the rank table with criterion.py."""
    def __init__(self, program):
        self.rows, self.limits = [], []
        for flags in product((0, 1), repeat=7):
            selected = [s for s, bit in zip(TYPES, flags) if bit]
            for j, cap in enumerate(program.bound(selected)):
                self.rows.append([*flags, j])
                self.limits.append(cap)
        self.cover = [[(s >> i) & 1 for s in TYPES]+[1] for i in range(3)]
        self.sizes = program.sizes

    def accepts(self, budget):
        # Maximize a common t. The demands hold iff t can reach shift.
        shift = max(self.sizes)+1
        matrix = [row+[0] for row in self.rows]
        rhs = self.limits.copy()
        for incidence, d, a in zip(self.cover, self.sizes, budget):
            matrix.append([-x for x in incidence]+[1])
            rhs.append(shift-d+F(a))
        return simplex(matrix, rhs, [0]*8+[1]) >= shift

    def price(self, prices):
        p = list(map(F, prices))
        objective = [dot(col, p) for col in zip(*self.cover)]
        return dot(self.sizes, p)-simplex(self.rows, self.limits, objective)
