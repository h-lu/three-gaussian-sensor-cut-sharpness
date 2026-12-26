"""Recognize the vector model of Corollary 3.1 and form Proposition 3.2's rows."""
from itertools import combinations

from sympy import Matrix, eye

from linear import rank, require


def normal_form(blocks, quotient, m):
    """Recover Gamma up to a basis change and allow arbitrary latent coordinates."""
    if not m or quotient.rows != m or any(a.cols != m for a in blocks):
        return None
    projected = [quotient*a for a in blocks]
    if any(rank(p) != m for p in projected):
        return None
    a, b, c = (a*p.inv() for a, p in zip(blocks, projected))
    x, y = a-c, b-c
    if any(rank(v) != m for v in (x, y, x-y)):
        return None
    rows = list(x.T.rref()[1])
    gamma = x[rows, :].inv()*y[rows, :]
    require(x*gamma == y, "incompatible target images")
    return gamma


def cost(n):
    return min(2*n-1, 5*(n.bit_length()-1))


def negative_parameters(t):
    require(t not in (0, 1), "spectral hypothesis violated")
    value = t if t < 0 else (1-t if t > 1 else 1-1/t)
    require(value < 0, "negative representative")
    return -int(value.p), int(value.q)


def spectral_bounds(blocks, quotient, dimension):
    """Only an eigenspace larger than half the dimension can add constraints."""
    gamma = normal_form(blocks, quotient, dimension)
    if gamma is None:
        return None, ()
    m = gamma.rows
    dimensions = {t: m-rank(gamma-t*eye(m)) for t in sorted(gamma.charpoly().ground_roots())}
    rows = []
    for t, d in dimensions.items():
        if 2*d <= m:
            continue
        p, q = negative_parameters(t)
        h = cost(p)+cost(q)
        # For each i, the corresponding pair of slacks sums to a([3])+a_i-2m.
        for i in range(3):
            rows.append((tuple(2*p*q+int(i == j) for j in range(3)), 3*p*q*m+d))
            rows.append((tuple(2+h+(1+h)*int(i == j) for j in range(3)), (3+2*h)*m+d))
    require(len(rows) <= 6, "two disjoint eigenspaces larger than half the space")
    rows = tuple(dict.fromkeys(rows))
    details = {"gamma": [[str(v) for v in row] for row in gamma.tolist()],
               "rational_eigenspace_dimensions": {str(t): d for t, d in dimensions.items()},
               "extra_inequalities": [{"lhs": list(a), "rhs": b} for a, b in rows]}
    return details, rows


def vertices(rows):
    """List all vertices of a pointed three-dimensional region (linear lower bounds)."""
    result = set()
    for active in combinations(rows, 3):
        lhs, rhs = zip(*active)
        a = Matrix(lhs)
        if not a.det():
            continue
        v = tuple(a.inv()*Matrix(rhs))
        if all(sum(x*y for x, y in zip(w, v)) >= r for w, r in rows):
            result.add(v)
    return tuple(sorted(result))
