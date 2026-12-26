"""A local one-sample code for X, Y, X+Y with target X+sqrt(2)Y.

All arithmetic below is exact in the ordered field Q(sqrt(2)).  See
code/README.md for the estimates that hold for arbitrary real readings.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from random import Random
from typing import NamedTuple

from linear import require
from prefix import centered, fixed, read_prefix, signed_prefix, take_fixed


class Number(NamedTuple):
    """The physical value is a + b sqrt(2)."""
    a: int | F
    b: int | F = 0

    def __add__(self, other):
        return Number(self.a+other.a, self.b+other.b)

    def __sub__(self, other):
        return Number(self.a-other.a, self.b-other.b)

    def __mul__(self, other):
        if isinstance(other, Number):
            return Number(self.a*other.a+2*self.b*other.b, self.a*other.b+self.b*other.a)
        return Number(self.a*other, self.b*other)

    def conjugate(self):
        return Number(self.a, -self.b)

    def nonnegative(self):
        # Compare by squaring only when the two summands have opposite signs.
        if self.b >= 0:
            return self.a >= 0 or 2*self.b**2 >= self.a**2
        return self.a >= 0 and self.a**2 >= 2*self.b**2

    def bounded_by(self, limit):
        return (Number(limit)-self).nonnegative() and (Number(limit)+self).nonnegative()

    def floor(self):
        den = lcm(self.a.denominator, self.b.denominator)
        a, b = int(den*self.a), int(den*self.b)
        root = isqrt(2*b*b)
        value = (a+(root if b >= 0 else -root-1))//den
        require((self-Number(value)).nonnegative() and
                not (self-Number(value+1)).nonnegative(), "algebraic floor")
        return value


ROOT = Number(0, 1)
UNIT, INVERSE = Number(1, 1), Number(-1, 1)
SMALL = 61


def lattice_point(t):
    """Round embedding coordinates (t,0) down in the power basis."""
    return Number((t*F(1, 2)).floor(), (t*ROOT*F(1, 4)).floor())


class QuadraticPlan:
    def __init__(self, bits):
        if type(bits) is not int or bits < 0:
            raise ValueError("Use an integer precision >= 0")
        self.k = (bits+5)//2
        self.q = 1 << self.k
        self.modulus = 16*self.q+1
        u, inv = Number(1), Number(1)
        while (Number(self.q)-u*UNIT).nonnegative():
            u, inv = u*UNIT, inv*INVERSE
        require(u*inv == Number(1), "unit inverse")
        self.u, self.inv = u, inv

    def round_local(self, reading):
        q = self.q
        w = self.inv*lattice_point(self.u*reading*q)
        require((w-reading*q).bounded_by(F(6, q)), "physical lattice error")
        require(w.conjugate().bounded_by(3*q), "second embedding")
        return w

    def encode(self, i, reading):
        """The given local reading is the only sample information used."""
        w = self.round_local(reading)
        symbol = (w.a, w.b, w.a+w.b)[i]
        word = signed_prefix(reading.floor())
        word += "".join(fixed(v % SMALL, SMALL) for v in w)
        return word+fixed(symbol % self.modulus, self.modulus)

    def decode(self, words):
        require(len(words) == 3, "word count")
        coarse, residues, reports = [], [], []
        for word in words:
            m, word = read_prefix(word)
            a, word = take_fixed(word, SMALL)
            b, word = take_fixed(word, SMALL)
            s, word = take_fixed(word, self.modulus)
            require(not word, "word suffix")
            coarse.append(m)
            residues.append(Number(a, b))
            reports.append(s)

        # The two coordinates of u(w1+w2-w3) are each bounded by 27.
        relation = self.u*(residues[0]+residues[1]-residues[2])
        short = Number(*(centered(t, SMALL) for t in relation))
        require(max(map(abs, short)) <= 27, "relation range")
        error = self.inv*short
        a, d, ef = reports
        target = Number(a+2*d, ef+error.a+error.b-a-d)
        guess = lattice_point(Number(*coarse[:2])*self.q)
        delta = Number(*(centered(t, self.modulus) for t in target-guess))
        require(max(map(abs, delta)) <= 6*self.q+1, "prediction range")
        return (guess+delta)*F(1, self.q), error


def check():
    rng = Random(271828)
    tests = corrections = 0
    fixed_inputs = [Number(i, j) for i, j in product((-1, 0, 1), repeat=2)]
    for bits in (0, 1, 7, 16, 63, 150, 500):
        plan = QuadraticPlan(bits)
        q = plan.q
        points = list(product(fixed_inputs, repeat=2))
        # Include large signs, near integers on both sides, and unit powers.
        points.extend([(Number(1 << 100, -3), Number(-(1 << 177), 5)),
                       (Number(F(q*q-1, q*q)), Number(F(-1, q*q))),
                       (plan.inv, plan.u), (plan.u, plan.inv)])
        for _ in range(60):
            a, b, c, d = [F(rng.randrange(-10000, 10001), rng.randrange(1, 701))
                          for _ in range(4)]
            points.append((Number(a, b), Number(c, d)))

        alphabets = [set() for _ in range(3)]
        for x, y in points:
            readings = (x, y, x+y)
            words = [plan.encode(i, t) for i, t in enumerate(readings)]
            for i, word in enumerate(words):
                require(set(word) <= {"0", "1"}, "binary")
                require(len(word) == len(signed_prefix(readings[i].floor()))+plan.k+17,
                        "charged local width")
                alphabets[i].add(word)
            estimate, recovered = plan.decode(words)
            w1, w2, w3 = map(plan.round_local, readings)
            require(recovered == w1+w2-w3, "relation recovery")
            require(estimate*q == w1+ROOT*w2, "report recovery")
            require((estimate-x-ROOT*y).bounded_by(F(1, 1 << bits)), "physical error")
            corrections += int(recovered != Number(0))
            tests += 1
        for words in alphabets:
            ordered = sorted(words)
            require(all(not w.startswith(v) for v, w in zip(ordered, ordered[1:])),
                    "finite prefix test")
        print(f"b={bits}, {len(points)} paths, {plan.k+17} bits per suffix.")
    require(0 < corrections < tests, "both cases of the relation")
    print(f"Q(sqrt(2)): {tests} exact paths, {corrections} nonzero relation corrections.")


if __name__ == "__main__":
    check()
