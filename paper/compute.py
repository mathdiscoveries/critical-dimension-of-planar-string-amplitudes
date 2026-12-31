"""Exact sample checks of the envelope and the exceptional scalar."""
from fractions import Fraction
from ouropen_emit import Emitter


def minimum(a):
    # After the last candidate the successive differences are positive.
    x = 3 * (a - 1)**2
    last = 3
    while last * (last + 1) <= x:
        last += 1
    costs = {m: 1 + 6*a + m + Fraction(x, m) for m in range(3, last+1)}
    best = min(costs.values())
    return best, [m for m, v in costs.items() if v == best]


def main():
    e = Emitter()
    for a, d, levels in [(1, 10, [3]), (2, 17, [3]), (3, 26, [3, 4]),
                         (6, Fraction(163, 3), [9])]:
        e.check(f'envelope_{a}', minimum(a) == (d, levels))
    # P_5 at lambda two is (x^2-1/4)(x^2-1/36). Average over
    # the sphere in D-1 real coordinates using its even moments.
    k = minimum(2)[0] - 1
    scalar = 3 / (k * (k+2)) - Fraction(10, 36) / k + Fraction(1, 144)
    e.check('exceptional_scalar', scalar == 0)
    e.save()


if __name__ == '__main__':
    main()
