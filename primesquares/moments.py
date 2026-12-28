"""Recompute the finite sums in the note. Python 3.10+, standard library."""
from fractions import Fraction
from math import comb, isqrt


def moment_pair(p):
    """Sum over every nonzero representative, without pairing or symmetry."""
    if p < 5 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError(f"{p} must be a prime at least 5")
    c3 = c5 = 0
    for j in range(1, p):
        # The least residue of j**p modulo p**2 is j + p*q(j).
        q = (pow(j, p, p*p) - j) // p
        inv = pow(j, -1, p)
        term = q * pow(inv, 3, p) % p
        c3 += term
        if p >= 7:
            c5 += term * (inv * inv % p)
    return c3 % p, c5 % p if p >= 7 else None


def bernoulli(n):
    """Use sum_{k=0}^r binom(r+1,k) B_k = 0 for r >= 1."""
    values = [Fraction(1)]
    for r in range(1, n + 1):
        values.append(-sum(comb(r+1, k) * values[k] for k in range(r)) / (r+1))
    return values[n]


def check(p, expected):
    pair = moment_pair(p)
    if pair != expected:
        raise ArithmeticError(f"p={p} gives {pair}, expected {expected}")
    if p <= 11:
        for m, c in zip((3, 5), pair):
            if m > p - 2:
                continue
            ratio = bernoulli(p-m) / m
            residue = ratio.numerator * pow(ratio.denominator, -1, p) % p
            if residue != c:
                raise ArithmeticError(f"p={p}, m={m}, C_m != B_(p-m)/m")
    print(p, pair[0], pair[1] if p >= 7 else "-", sep=",")


if __name__ == "__main__":
    print("p,C3,C5")
    check(5, (2, None))
    check(7, (1, 4))
    check(11, (5, 1))
    check(16843, (0, 9662))
    check(2124679, (0, 531754))
