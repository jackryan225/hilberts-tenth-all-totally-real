"""Check the split-prime example in §§3 and 6 using integer arithmetic."""

from itertools import product
from math import isqrt


def cubic(x):
    return x**3 - 4*x + 1


def quadratic(x):
    return x*x - 5


def cyclotomic(x):
    return x*x + x + 1


def split_fibre(p):
    polynomials = (cubic, quadratic, cyclotomic)
    roots = [[x for x in range(p) if f(x) % p == 0] for f in polynomials]
    assert [len(r) for r in roots] == [3, 2, 2]
    return list(product(*roots))


def coefficient(a, s, z):
    return a + s + z - 7


def curve_order(b, p):
    """For each x there are 1 + chi(b² + 4x³) choices of y, plus infinity."""
    squares = {y*y % p for y in range(1, p)}
    order = 1
    for x in range(p):
        disc = (b*b + 4*x**3) % p
        if disc == 0:
            order += 1
        elif disc in squares:
            order += 2
    return order


def frobenius(p, trace, z):
    """Find π = u + vζ of norm p with the given trace and zero differential."""
    # 4p = (2u-v)^2 + 3v^2.
    bound = isqrt(4*p // 3)
    candidates = []
    for v in range(-bound, bound + 1):
        u = (trace + v) // 2
        if 2*u-v == trace and u*u-u*v+v*v == p and (u+v*z) % p == 0:
            candidates.append((u, v))
    assert len(candidates) == 1
    return candidates[0]


def main():
    p = 241
    fibre = split_fibre(p)
    assert [t for t in fibre if coefficient(*t) % p == 0] == [(95, 138, 15)]
    lifts = (3951, 39421, 41226)
    for f, x, root in zip((cubic, quadratic, cyclotomic), lifts, (95, 138, 15)):
        assert x % p == root and f(x) % (p*p) == 0
    assert coefficient(*lifts) % (p*p) == 110*p
    print("At 241: B has order one at (95,138,15) and order zero at the other 11 places.")

    ell = 1249
    print("At 1249:   a    s    z   B   σB   #E_B   #E_σB   trace predicted for E_σB")
    for a, s, z in split_fibre(ell):
        b = coefficient(a, s, z) % ell
        conjugate = coefficient(a, -s, z) % ell
        assert b and conjugate
        ratio = conjugate * pow(b, -1, ell) % ell
        mu = pow(ratio, 2*((ell-1)//3), ell)
        assert mu in (z, z*z % ell) and mu != 1
        order = curve_order(b, ell)
        u, v = frobenius(ell, ell + 1 - order, z)
        if mu == z:
            real, imag = -v, u-v
        else:
            real, imag = v-u, -u
        predicted_trace = 2*real - imag
        twisted_order = curve_order(conjugate, ell)
        assert twisted_order == ell + 1 - predicted_trace
        print(f"         {a:4} {s:4} {z:4} {b:4} {conjugate:4} {order:6} {twisted_order:6} {predicted_trace:5}")


if __name__ == "__main__":
    main()
