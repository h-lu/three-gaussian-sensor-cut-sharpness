"""Basic exact matrix operations, including empty matrices."""
from sympy import Matrix, zeros


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def rank(matrix):
    return matrix.to_DM().rank()


def basis(*matrices):
    table = Matrix.hstack(*matrices)
    return table[:, list(table.rref()[1])]


def null(matrix):
    vectors = matrix.nullspace()
    return Matrix.hstack(*vectors) if vectors else zeros(matrix.cols, 0)


def intersection(spaces):
    current = spaces[0]
    for other in spaces[1:]:
        common = null(current.row_join(-other))
        current = current * common[:current.cols, :]
    return current
