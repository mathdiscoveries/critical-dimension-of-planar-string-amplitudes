#!/usr/bin/env python3
"""Checks for "Critical dimension of the Cheung-Hillman-Remmen planar amplitudes for 0 < lambda <= 6 and for all large lambda".

Part 1  exact: sign reduction, the depth-one identity, the constants gamma_2, gamma_3, g in Q(sqrt 3).
Part 0  cross-check of the elementary functions used in the interval arithmetic, near every table entry (not a proof step).
Part 2  interval arithmetic: Proposition D (saddle dominance) on circles, 0 < r <= 9/5, all mu >= 0.
Part 3  interval arithmetic: Proposition D on half-ellipses, 9/5 <= r <= 6.  Boxes are infeasible, interior or straddling with
        respect to the hypothesis B >= alpha_0 mu.  Mean-value bounds are used on interior boxes only; the program fails if one
        is requested elsewhere, if a midpoint is infeasible, or if a listed interval on an interior box is inverted.
Part 4  interval arithmetic: constants of the hand proof of Proposition D for r >= 6 and of Case 3.
Part 5  controls: formulas against independent evaluation, a false variant that must be rejected, exact samples (evidence only).
Part 6  exact integer arithmetic: the interval 0 < lambda <= 6 (seven pieces M = 3..9), with strict positivity off the listed zeros.
        This is the certificate of the earlier theorem for 0 < lambda <= 6, rerun here, plus the strictness tests.
Part 7  exact: range of the epsilon bound (closed interval of failure), the sign change of c_{M,M-3}, the zero (lambda,n,l) = (2,5,0), the table, the weights at D = 3 lambda+5;
        floating point: an illustration of Proposition 5 (not used in the proof).
Needs numpy only.  Intervals are pairs of doubles.  The only assumption on the machine is that + - * / sqrt are the correctly
rounded IEEE 754 binary64 operations.  After every operation each end is moved outward by 1.6e-15 relative (14 units 2^-53).
exp, log, sin, cos are computed from these operations and exact rational tables with proved error bounds; numpy's own elementary
functions enter no certified bound.  A certified inequality tests one end of one enclosure.  Its other end may be infinite, which
is a correct bound; a NaN makes the test false.  Parts 5 and 7e use numpy's functions and are illustrations or cross-checks.
Exit code 0 iff all checks pass.
The parts are independent and run in two to eight processes.
"""
import os, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import comb, factorial, inf, isqrt, nextafter
import numpy as np
np.seterr(all="ignore")
LOG = []
def report(name, ok, info=""): LOG.append((name, bool(ok), info))

# ---------------------------------------------------------------- Part 1: exact arithmetic
class R3:                                   # a + b sqrt(3), a, b rational
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def __add__(s, o): o = r3(o); return R3(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return R3(-s.a, -s.b)
    def __sub__(s, o): return s+(-r3(o))
    def __rsub__(s, o): return r3(o)-s
    def __mul__(s, o): o = r3(o); return R3(s.a*o.a+3*s.b*o.b, s.a*o.b+s.b*o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = r3(o); n = o.a**2-3*o.b**2; return s*R3(o.a/n, -o.b/n)
    def __rtruediv__(s, o): return r3(o)/s
    def __pow__(s, k):
        z = R3(1)
        for _ in range(k): z = z*s
        return z
    def __eq__(s, o): o = r3(o); return s.a == o.a and s.b == o.b
    def pos(s):                             # exact sign test a + b sqrt 3 > 0
        a, b = s.a, s.b
        if a >= 0 and b >= 0: return a > 0 or b > 0
        if a <= 0 and b <= 0: return False
        return a*a > 3*b*b if a > 0 else 3*b*b > a*a
def r3(x): return x if isinstance(x, R3) else R3(x)

fact = factorial
def residue_poly(n, lam):                   # R_n as polynomial in x from the Pochhammer definition
    k = n-1+lam; p = [Q(1)]
    for j in range(n-1):                    # (1+lam)/2 + lam t + j with lam t = -k(1-x)/2
        c0 = (1+lam)/2-k/2+j; c1 = k/2
        q = [Q(0)]*(len(p)+1)
        for i, v in enumerate(p): q[i] += c0*v; q[i+1] += c1*v
        p = q
    d = Q(1)
    for j in range(n-1): d *= (1+3*lam)/2+j
    return [v/d for v in p]
def gegenbauer(L, al):
    C = [[Q(1)], [Q(0), 2*al]]
    for m in range(2, L+1):
        a = [Q(0)]+[2*(m+al-1)*v/m for v in C[m-1]]
        for i, v in enumerate(C[m-2]): a[i] -= (m+2*al-2)*v/m
        C.append(a)
    return C[:L+1]
def partial_waves(n, D, lam):
    p = residue_poly(n, lam)[:]; C = gegenbauer(n-1, (D-3)/2); out = [Q(0)]*n
    for l in range(n-1, -1, -1):
        out[l] = p[l]/C[l][l]
        for i, v in enumerate(C[l]): p[i] -= out[l]*v
    assert all(v == 0 for v in p); return out
def hseq(c, b, k2, P):                      # Taylor coefficients of (z/sinh z)^c 0F1(;b;k2 z^2/4), exact
    s = [Q(1, fact(2*j+1)) for j in range(P+1)]                # sinh z / z
    u = [Q(1)]                                                 # (sinh z/z)^(-c)
    for m in range(1, P+1):
        u.append(sum((-c*j-(m-j))*s[j]*u[m-j] for j in range(1, m+1))/m)
    f = [Q(1)]
    for m in range(1, P+1): f.append(f[-1]*k2/(4*m*(b+m-1)))
    return [sum(u[i]*f[p-i] for i in range(p+1)) for p in range(P+1)]
def Fval(lam):
    x = 3*(lam-1)**2; M = 3
    while M*(M+1) < x: M += 1
    return 1+6*lam+M+x/M, M

def part1():
    ok = True
    for n in range(1, 10):
        for lam, D in ((Q(7, 3), Q(11)), (Q(13, 2), Q(121, 2)), (Q(1, 2), Q(29, 4))):
            c = partial_waves(n, D, lam); al = (D-3)/2; k = n-1+lam
            pref = Q(1)                                        # After the loop, pref*k**l = (n-1)! (k/2)^(n-1) k^(l-n+1) / ((1+3lam)/2)_(n-1).
            for j in range(n-1): pref *= (k/2)/((1+3*lam)/2+j)*(j+1)/k
            for l in range(n):
                if (n-1-l) % 2: ok &= c[l] == 0; continue
                L = (n-1-l)//2; poch = Q(1)
                for j in range(l): poch *= al+j
                ok &= c[l] == pref*k**l/(2**l*poch)*hseq(n, l+(D-1)/2, k*k, L)[L]
    report("1a c_{n,l} = positive factor * h_L, exact, n<=9", ok)
    ok = True
    for c in range(3, 30):
        for L in range(1, (c-1)//2+1):
            for lam in (Q(2), Q(19, 3), Q(40)):
                D, M = Fval(lam); d = lam-1; b = c-2*L-1+(D-1)/2; k = c+d
                a = k*k/(4*b)-Q(c, 6)
                ok &= 12*b*a == c*(4*(L-1)+(c+3*d*d/c)-(D-7-6*d)) and a >= Q(c)*(L-1)/(3*b)
    report("1b depth-one identity and a >= c(L-1)/(3b)", ok)
    s = R3(0, 1); lam = 1/s                                   # chat = 1, lamhat = 1/sqrt3
    k = 1+lam; b = 1+(3+s)*lam
    g2 = (Q(1, 90)-k**4/(16*b**3))/2; g3 = (k**6/(32*b**5)-Q(1, 945))/3; g = 1/(3*b)
    ok = 3*k*k-2*b == R3(0) and g == (2-s)/3 and g2*s == Q(1, 24)-s/45 and g3*s == Q(-1, 27)+R3(0, Q(241, 11340))
    ok &= g2.pos() and (-g3).pos() and (g2*g+g3).pos()        # |g3|/(2 g2 g) < 1/2
    ok &= all(((-g3-q*2*g2*g)*sg).pos() for q, sg in ((Q(40027, 10**5), 1), (Q(40028, 10**5), -1)))     # 0.40027 < |g3|/(2 g2 g) < 0.40028
    f = lambda z: float(z.a)+float(z.b)*3**.5
    report("1c gamma_2>0>gamma_3 and .40027 < |gamma_3|/(2 g gamma_2) < .40028", ok, f"ratio |g3|/(2 g2 g) = {-f(g3)/(2*f(g2)*f(g)):.4f}")

# ---------------------------------------------------------------- interval arithmetic
# Assumed of the machine: IEEE 754 binary64, + - * / sqrt rounded to nearest, u = 2^-53.  numpy is used only for these five
# operations, for exact ones (abs, min, max, rint, frexp, table look-up, comparisons) and for choosing grids and splits.
# exp, log, sin, cos are computed below from the five operations and from tables of exact rational origin; the error bounds
# stated at each function are proved in proof.md, 3.2 ("Rounding").
EPS = 1.6e-15                               # approximately 14.4 u, strictly greater than 14 u
class I:
    __slots__ = ("a", "b")
    def __init__(s, a, b=None):
        s.a = np.asarray(a, float); s.b = s.a if b is None else np.asarray(b, float)
def out(a, b): return I(a-np.abs(a)*EPS-1e-300, b+np.abs(b)*EPS+1e-300)     # absorbs a relative error of 10 u in each end
def w(x): return x if isinstance(x, I) else I(x)
def add(x, y): x = w(x); y = w(y); return out(x.a+y.a, x.b+y.b)
def neg(x): x = w(x); return I(-x.b, -x.a)
def sub(x, y): return add(x, neg(y))
def mul(x, y):
    x = w(x); y = w(y); p = x.a*y.a; q = x.a*y.b; r = x.b*y.a; s = x.b*y.b
    return out(np.minimum(np.minimum(p, q), np.minimum(r, s)), np.maximum(np.maximum(p, q), np.maximum(r, s)))
def inv(x):                                 # informative for x > 0 only; otherwise [-inf, inf]
    ok = x.a > 0
    return out(np.where(ok, 1/np.where(ok, x.b, 1), -np.inf), np.where(ok, 1/np.where(ok, x.a, 1), np.inf))
def div(x, y): return mul(x, inv(w(y)))
def invp(x):                                # for a quantity known to be > 0 whose lower bound may be <= 0: then the upper end is
    return out(1/np.maximum(x.b, 1e-300), np.where(x.a > 0, 1/np.where(x.a > 0, x.a, 1), np.inf))   # +inf, a correct bound
def sq(x):
    a = np.abs(x.a); b = np.abs(x.b); lo = np.where((x.a <= 0) & (x.b >= 0), 0, np.minimum(a, b)); hi = np.maximum(a, b)
    return out(lo*lo, hi*hi)
def sqrt(x): return out(np.sqrt(np.maximum(x.a, 0)), np.sqrt(np.maximum(x.b, 0)))
def isect(x, y): return I(np.maximum(x.a, y.a), np.minimum(x.b, y.b))
def clip0(x): return I(np.maximum(x.a, 0), np.maximum(x.b, 0))
def mag(x): return np.maximum(np.abs(x.a), np.abs(x.b))
def pick(x, i): return I(x.a[i], x.b[i])

# exact rational enclosures -> intervals.  Python's int/int division is rounded to nearest.
def rnd(q): return q.numerator/q.denominator
def enc(lo, hi=None): return I(nextafter(rnd(lo), -inf), nextafter(rnd(lo if hi is None else hi), inf))
def machin(N=60):                           # pi = 16 atan(1/5) - 4 atan(1/239), alternating series
    def at(m):
        s = sum(Q((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(N)); e = Q(1, (2*N+1)*m**(2*N+1)); return s-e, s+e
    (a, b), (c, d) = at(5), at(239); return 16*a-4*d, 16*b-4*c
PIQ = machin(); PIF = enc(*PIQ); PI = np.pi
def bern(n):                                # Bernoulli numbers B_0..B_n
    B = [Q(1)]
    for m in range(1, n+1): B.append(-sum(comb(m+1, k)*B[k] for k in range(m))/(m+1))
    return B

# tables: e^(j/32), cos(j/32), sin(j/32), log(j/64), each entry the double nearest to a rational within 1e-30 (relative) of it
def horner(num, den, N, step):              # sum_{k<=N} prod_{i<=k} (num/(den*step(i))), exact
    n, d = 1, 1
    for k in range(N, 0, -1): m = den*step(k); n, d = d*m+num*n, d*m
    return n, d
def atanh2(z, N=70): return 2*sum(z**(2*i+1)/(2*i+1) for i in range(N))      # log((1+z)/(1-z)); |z| <= 1/3: rest < 1e-66
E0, E1, T1 = -13*32, 7*32, 9*16             # e^t for -13 <= t <= 7;  cos t, sin t for 0 <= t <= 4.5
TE = np.array([(lambda p: p[0]/p[1])(horner(j, 32, 110, lambda k: k)) for j in range(E0, E1+1)])
TC = np.array([(lambda p: p[0]/p[1])(horner(-j*j, 1024, 40, lambda k: (2*k-1)*2*k)) for j in range(T1+1)])
TS = np.array([(lambda p: (j*p[0])/(32*p[1]))(horner(-j*j, 1024, 40, lambda k: 2*k*(2*k+1))) for j in range(T1+1)])
TL = np.array([rnd(atanh2(Q(j-64, j+64))) for j in range(32, 65)]); LN2 = -TL[0]
def expf(t):                                # relative error <= 5 u on [-13, 7]; NaN outside
    ok = (t >= -13) & (t <= 7); t = np.where(ok, t, 0.); j = np.rint(32*t); x = t-j/32                       # x exact, |x| <= 1/64
    p = 1+x*(1+x/2*(1+x/3*(1+x/4*(1+x/5*(1+x/6))))); return np.where(ok, TE[(j-E0).astype(np.intp)]*p, np.nan)
def trig(t):                                # cos t, sin t with absolute error <= 6 u on [0, 4.5]; NaN outside
    ok = (t >= 0) & (t <= 4.5); t = np.where(ok, t, 0.); j = np.rint(32*t); x = t-j/32; y = x*x; j = j.astype(np.intp)
    c = 1-y/2*(1-y/12*(1-y/30)); s = x*(1-y/6*(1-y/20*(1-y/42))); C, S = TC[j], TS[j]
    return np.where(ok, C*c-S*s, np.nan), np.where(ok, S*c+C*s, np.nan)
def logf(x):                                # value and error bound for finite x > 0 (absolute error <= 5 u (1+|k|)); NaN otherwise
    ok = (x > 0) & (x < np.inf); m, k = np.frexp(np.where(ok, x, 1.)); j = np.rint(64*m); c = j/64
    z = (m-c)/(m+c); y = z*z; v = (k*LN2+TL[j.astype(np.intp)-32])+2*z*(1+y*(1/3+y*(1/5+y/7)))
    return np.where(ok, v, np.nan), 1e-15*(1+np.abs(k))
TE1 = 1e-15                                 # > 6 u, absolute allowance for cos and sin
def exp(x): return out(expf(x.a), expf(x.b))
def log(x):
    (va, ea), (vb, eb) = logf(x.a), logf(x.b); return out(np.where(x.a > 0, va-ea, -np.inf), vb+eb)
def rcothp(t):                              # enclosure of t coth t at the numbers t in [0, 6.4]
    T = I(t); y = sq(T); e = exp(mul(-2., T)); big = div(mul(T, add(1., e)), sub(1., e))
    s6 = add(1., mul(y, add(enc(Q(1, 3)), mul(y, add(enc(Q(-1, 45)), mul(y, enc(Q(2, 945))))))))
    sm = I(sub(s6, mul(sq(sq(y)), enc(Q(1, 4725)))).a, s6.b)                 # alternating series 1+t^2/3-t^4/45+2t^6/945-t^8/4725+..
    return I(np.where(t > .0625, big.a, sm.a), np.where(t > .0625, big.b, sm.b))
def rcoth(r): return I(rcothp(r.a).a, rcothp(r.b).b)                         # r coth r, increasing
SQ3 = sqrt(I(3.)); A0 = add(3., SQ3); PISQ = sq(PIF)

# ---------------------------------------------------------------- Part 2: circles |z| = r <= 9/5
# s = 1/(1+mu) in [0,1], R = r^2, Bh = B/(1+mu), C = cos(arg z^2).  On the circle, with Delta = E(r) - Re E(z),
#   Delta/((1+mu) R) = int_C^1 Y dC',  Y = 1/(4 p) - s * sum_k 1/(x_k + 2 R C),  p = Re sqrt(Bh^2 + z^2),
#   x_k = pi^2 k^2 + R^2/(pi^2 k^2).
# At C = -1 the number p may be 0.  Only lower ends of the enclosures of Y, dY/dC and Delta are tested.  An enclosure of p that
# touches 0 gives Y the upper end +inf, which is a correct bound and is not used, and gives dY/dC the lower end -inf, which fails.
KN = 4; J = 36
def tail(p, z):                             # sum_{k>KN} (pi k)^(-p) for even p, z = zeta(p)/pi^p (rational)
    S = sum(Q(1, k**p) for k in range(1, KN+1)); return enc(z-S/PIQ[0]**p, z-S/PIQ[1]**p)
BN = bern(2*J); ZP = {j: abs(BN[2*j])*Q(2**(2*j-1), fact(2*j)) for j in range(1, J+1)}                       # zeta(2j)/pi^(2j)
t2, t4, t6 = tail(2, ZP[1]), tail(4, ZP[2]), tail(6, ZP[3])
BIN = [Q(1)]
for j in range(1, J+2): BIN.append(BIN[-1]*(Q(3, 2)-j)/j)                    # binomial(1/2, j)
assert abs(BIN[J+1]) < Q(1, 500)
ZI = {j: enc(ZP[j]) for j in ZP}; BI = [enc(v/2) for v in BIN]

def circ_par(s, r, a0):
    R = sq(r); al = mul(a0, clip0(sub(1., s))); B2 = sub(sq(add(mul(s, rcoth(r)), al)), R); al2 = sq(al).a
    return R, I(np.maximum(B2.a, al2), B2.b), B2.b < al2                     # last: B >= alpha_0 mu fails on the whole box
def circ_YD(s, R, B2, C):                   # enclosures of Y and of (dY/dC)/R
    RC = mul(R, C); re = add(B2, RC); ab = sqrt(add(add(sq(B2), mul(2., mul(B2, RC))), sq(R)))
    ab = I(np.maximum(ab.a, np.maximum(re.a, 0)), ab.b); p2 = mul(.5, add(ab, re)); p = sqrt(p2); S = I(0.); DD = I(0.)
    for k in range(1, KN+1):
        q = mul(PISQ, float(k*k)); i = inv(add(add(q, div(sq(R), q)), mul(2., RC))); S = add(S, i); DD = add(DD, sq(i))
    # k > KN, R <= 3.3, q = pi^2 k^2 > 246, d = 2RC+R^2/q: 1/(q+d) = 1/q - 2RC/q^2 + e, |e| <= 6 R^2/q^3; q^2/(q+d)^2 in [.9, 1.1]
    S = add(add(S, sub(t2, mul(mul(2., RC), t4))), mul(sq(R), mul(I(-6., 6.), t6))); DD = add(DD, mul(t4, I(.9, 1.1)))
    return sub(mul(.25, invp(p)), mul(s, S)), sub(mul(mul(2., s), DD), mul(add(1., div(B2, ab)), invp(mul(16., mul(p, p2)))))
def ipow(x, n):
    z = I(np.ones_like(x.a))
    for _ in range(n): z = mul(z, x)
    return z
def circ_coef(s, R, B2):                    # j c_j/(1+mu), powers of R, and tail(m) >= sum_{j>J} |j c_j| R^(j-m)/(1+mu)
    Bh = sqrt(B2); iB = inv(B2); pw = I(np.ones_like(R.a)); jc = {}; Rp = [pw]
    for j in range(1, J+1):
        pw = mul(pw, iB); z = ZI[j]
        jc[j] = add(mul(BI[j], mul(Bh, pw)), mul(s, z if j % 2 == 0 else neg(z))); Rp.append(mul(Rp[-1], R))
    # |binom(1/2,j)| <= 1/500 for j > J (it decreases); zeta(2j)/pi^(2j) <= 1.1/9.8^j
    q = mul(R, iB); y = div(R, enc(Q(49, 5))); o = q.b < 1; q1 = I(np.where(o, q.b, 0.)); R1 = I(R.b); iB1 = I(np.where(o, iB.b, 0.))
    def tail(m):
        t = add(div(mul(mul(enc(Q(1, 1000)), I(Bh.b)), mul(ipow(q1, J+1-m), ipow(iB1, m))), sub(1., q1)),
                div(mul(I(1.2), mul(ipow(I(y.b), J+1-m), ipow(enc(Q(5, 49)), m))), sub(1., I(y.b))))
        return np.where(o, t.b, np.inf)
    return Bh, jc, Rp, tail
def circ_e(s, shift):                       # ((1+sqrt3)s-sqrt3)^2; 'shift' replaces alpha_0 by alpha_0+shift (control only)
    e = sq(sub(mul(add(1., SQ3), s), SQ3)); return clip0(e) if shift == 0 else sub(e, mul(2.*shift, mul(s, clip0(sub(1., s)))))
def circ_c1(s, R, Bh, X, e):                # c_1/(1+mu) = (e + 4 s X)/(12 Bh - 4 R s), an increasing function of e
    return div(add(e, mul(mul(4., s), X)), sub(mul(12., Bh), mul(4., mul(R, s))))
def pm(t): return I(-t, t)
def circ_end(s, R, B2, shift=0):            # lower bound of Delta(C=-1)/(2(1+mu)R^3) = c_1/((1+mu)R^2) + (c_3 + c_5 R^2 + ..)/(1+mu)
    Bh, jc, Rp, tail = circ_coef(s, R, B2); X = I(0.); O = I(0.)
    for j in range(2, J+1): X = add(X, mul(jc[j], Rp[j-2]))
    for j in range(3, J+1, 2): O = add(O, mul(div(jc[j], float(j)), Rp[j-3]))
    e = circ_e(s, shift); lo = np.where(e.a >= 0, np.minimum(div(I(np.maximum(e.a, 0)), sq(I(R.b))).a, 1e6), -np.inf)     # e/R^2 >= lo
    return add(circ_c1(s, R, Bh, add(X, pm(tail(2))), I(lo)), add(O, pm(tail(3)))).a
def cheb(Cs):                               # enclosures of (1-T_j(C))/(1-C) and of 1-C at the grid points (exact rationals), C < 1
    U = {j: [] for j in range(2, J+1)}; cq = [Q(float(C)) for C in Cs]
    for C in cq:
        a, b = Q(1), C
        for j in range(2, J+1): a, b = b, 2*C*b-a; U[j].append((1-b)/(1-C))
    vec = lambda v: I(np.array([enc(x).a for x in v]), np.array([enc(x).b for x in v]))
    return {j: vec(U[j]) for j in U}, vec([1-C for C in cq])
def circ_val(s, R, B2, ch, shift=0):        # lower bounds of Delta/((1+mu)R) at the grid points C of ch = cheb(grid)
    Bh, jc, Rp, tail = circ_coef(s, R, B2); X = I(0.); U, C1 = ch; col = lambda x: I(x.a[:, None], x.b[:, None])
    for j in range(2, J+1): X = add(X, mul(jc[j], Rp[j]))
    V = col(circ_c1(s, R, Bh, add(X, pm(tail(0))), circ_e(s, shift)))
    for j in range(2, J+1): V = add(V, mul(col(mul(div(jc[j], float(j)), Rp[j-1])), U[j]))
    return sub(mul(V, C1), I(2*tail(1)[:, None])).a                          # |1-T_j| <= 2
def circles(rmax, shift=0, maxit=9, cap=20000):
    a0 = add(A0, shift) if shift else A0; chs = {}
    s0 = np.linspace(0, 1, 41); r0 = np.linspace(0, rmax, 21); tot = 0
    if not (chain(s0, 0, 1) and chain(r0, 0, rmax)): return False, 0
    sa, ra = [x.ravel() for x in np.meshgrid(s0[:-1], r0[:-1], indexing="ij")]
    sb, rb = [x.ravel() for x in np.meshgrid(s0[1:], r0[1:], indexing="ij")]
    for it in range(maxit):
        nC = 40 if it < 4 else 160; Cg = np.linspace(1, -1, nC+1); n = len(sa); tot += n
        if not chain(-Cg, -1, 1): return False, tot
        s = I(sa, sb); R, B2, infeas = circ_par(s, I(ra, rb), a0); col = lambda x: I(x.a[:, None], x.b[:, None])
        Y, D = circ_YD(col(s), col(R), col(B2), I(Cg[None, 1:], Cg[None, :-1])); yp = Y.a > 0; dp = D.a > 0
        okb = B2.a <= B2.b; yp &= okb[:, None]; dp &= okb[:, None]
        pre = np.concatenate([np.ones((n, 1), bool), np.logical_and.accumulate(yp, 1)], 1)
        suf = np.concatenate([np.logical_and.accumulate(dp[:, ::-1], 1)[:, ::-1], np.ones((n, 1), bool)], 1)
        good = infeas | yp.all(1)                                            # (a) Y > 0 throughout
        i = np.where((pre & suf).any(1) & ~good)[0]                          # (b) Y > 0, then Y increasing; end value > 0
        if len(i): good[i] = circ_end(pick(s, i), pick(R, i), pick(B2, i), shift) > 0
        i = np.where(~good)[0]                                               # (c) cell by cell
        if len(i):
            if nC not in chs: chs[nC] = cheb(Cg[1:])
            val = circ_val(pick(s, i), pick(R, i), pick(B2, i), chs[nC], shift); cell = np.zeros((len(i), nC), bool)
            hc = sub(I(Cg[:-1]), I(Cg[1:])).b[None, 1:]
            cell[:, 1:] = add(I(val[:, :-1]), mul(I(np.minimum(0, Y.a[i][:, 1:])), I(hc))).a > 0
            e = np.concatenate([np.ones((len(i), 1), bool), val > 0], 1)
            good[i] = okb[i] & (cell | (dp[i] & e[:, 1:] & e[:, :-1]) | pre[i][:, 1:]).all(1)
        bad = ~good
        if not bad.any(): return True, tot
        sa, sb, ra, rb = sa[bad], sb[bad], ra[bad], rb[bad]; ms = (sa+sb)/2; mr = (ra+rb)/2
        sa, sb, ra, rb = [np.concatenate(v) for v in ((sa, ms, sa, ms), (ms, sb, ms, sb), (ra, ra, mr, mr), (mr, mr, rb, rb))]
        if len(sa) > cap: break
    return False, tot

# ---------------------------------------------------------------- Part 3: z = r cos th + 2 i sin th, 9/5 <= r <= 6
def cosI(t): return clip0(out(trig(t.b)[0]-TE1, trig(t.a)[0]+TE1))           # 0 <= th <= pi/2, box end up to HALF
def sinI(t): return out(np.maximum(trig(t.a)[1]-TE1, 0), np.where(t.b > 1.57, 1., trig(t.b)[1]+TE1))                        # 1.57 < pi/2
def cos2(y):                                                                 # cos 2y for 0 <= y <= 2.1, 2y < 2 pi
    y = clip0(y)
    ca, cb = trig(2*y.a)[0], trig(2*y.b)[0]
    return out(np.where((2*y.a <= PIF.b) & (2*y.b >= PIF.a), -1, np.minimum(ca, cb)-TE1), np.maximum(ca, cb)+TE1)
def sinc(u):                                                                 # sin u/u, decreasing on [0, 4.49]
    def pt(t):                              # enclosure at the numbers t; alternating series for t <= 1/64
        sn = trig(t)[1]; T = I(np.maximum(t, 1/64)); g = div(out(sn-TE1, sn+TE1), T); y = sq(I(t))
        s4 = add(1., mul(y, add(enc(Q(-1, 6)), mul(y, enc(Q(1, 120)))))); lo = sub(s4, mul(mul(y, sq(y)), enc(Q(1, 5040))))
        return I(np.where(t > 1/64, g.a, lo.a), np.where(t > 1/64, g.b, s4.b))
    u = clip0(u); return I(pt(u.b).a, pt(u.a).b)
# Box types, with W = B^2-(alpha_0 mu)^2 = r^2/sinh^2 r + 2 mu (alpha_0 r coth r - r^2) - mu^2 r^2 :
#   0 infeasible: W < 0 on the whole box, nothing to prove;   2 interior: W > 0 on the whole box;   1 straddling: the rest.
# Straddling boxes use pointwise enclosures only.  They hold at every feasible point (mu,r,th) of the box, because there
# B^2 >= (alpha_0 mu)^2.  The mean-value bound needs a whole segment of feasible points and is used on interior boxes only.
# STAT["inverted_interior"] counts interior boxes on which a listed interval has lower end > upper end.  Listed are: all of geom,
# and in slope P, PK, Re E' and the final value; in gap0 B, lg and the final value; in grad B, dl, the three derivatives.  Every
# operation except isect and the cut-off in ell_par sends ordered intervals to ordered ones.  Every result of these two that enters a
# bound is listed or is intersected with a listed one.  The second output of csq in slope is neither listed nor used.
STAT = {"mv_calls_not_interior": 0, "inverted_interior": 0, "bad_midpoint": 0}
def rat(r):                                 # r coth r (increasing) and r^2/sinh^2 r (decreasing) for r >= 1
    def pt(t):
        T = I(t); e = exp(mul(-2., T)); d = inv(sub(1., e)); q = mul(T, d); return mul(q, add(1., e)), mul(mul(4., e), sq(q))
    (A, g), (A2, g2) = pt(r.a), pt(r.b); return I(A.a, A2.b), I(g2.a, g.b)
def classify(mu, r, a0):
    A, g = rat(r); W = add(g, mul(mu, sub(mul(2., sub(mul(a0, A), sq(r))), mul(mu, sq(r)))))
    return np.where(W.b < 0, 0, np.where(W.a > 0, 2, 1))
def ell_par(mu, r, a0, clamp):              # r coth r, B^2, alpha_0 mu, r^2/sinh^2 r;  clamp: use B^2 >= (alpha_0 mu)^2 (feasible points only)
    A, g = rat(r); am = mul(a0, mu)
    B2 = add(g, add(mul(mu, mul(2., sub(mul(a0, A), sq(r)))), mul(sq(mu), sub(sq(a0), sq(r)))))
    return A, I(np.maximum(B2.a, sq(am).a), B2.b) if clamp else B2, am, g
def ordered(xs):                            # True where every listed interval has finite ends, lower <= upper
    ok = True
    for x in xs: ok = ok & (x.a <= x.b) & np.isfinite(x.a) & np.isfinite(x.b)
    return ok
def inverted(xs):                           # True where some listed interval has lower end > upper end
    bad = False
    for x in xs: bad = bad | (x.a > x.b)
    return bad
def csq(re, im):                            # p, q >= 0 with (p+iq)^2 = re + i im, im >= 0
    im = clip0(im); ab = sqrt(add(sq(re), sq(im))); p = sqrt(clip0(mul(.5, add(ab, re)))); q = sqrt(clip0(mul(.5, sub(ab, re))))
    f = lambda q: out(im.a/np.maximum(2*q.b, 1e-300), np.where(q.a > 0, im.b/np.maximum(2*q.a, 1e-300), np.inf))      # p = im/(2q)
    return isect(p, f(q)), isect(q, f(p))
def geom(mu, r, th, a0, clamp=True):
    A, B2, am, g = ell_par(mu, r, a0, clamp); K = add(1., mu); K2 = sq(K); c = cosI(th); s = sinI(th); x = mul(r, c); y = mul(2., s)
    x2 = sq(x); y2 = sq(y); m2 = add(x2, y2); im2 = inv(m2); p, q = csq(add(B2, mul(K2, sub(x2, y2))), mul(mul(2., K2), mul(x, y)))
    P = mul(add(mul(p, x), mul(q, y)), im2)                                  # Re sqrt(K^2+B^2/z^2)
    Qy = neg(mul(mul(B2, p), mul(im2, inv(add(sq(p), mul(K2, y2))))))        # Im sqrt(K^2+B^2/z^2) / y
    e = exp(mul(-2., clip0(x))); c2 = cos2(y); den = add(1., add(mul(mul(-2., e), c2), sq(e)))
    ImE = add(Qy, add(mul(am, im2), div(mul(mul(4., e), sinc(mul(2., y))), den)))   # Im E'(z) / y
    return A, B2, am, K, K2, c, s, x, y, x2, y2, m2, im2, p, q, P, Qy, e, c2, den, ImE, g
def slope(mu, r, th, a0, kind):             # lower bound of -(d/dth) Re E(z(th)) / sin th, pointwise on every box
    G = geom(mu, r, th, a0); A, B2, am, K, K2, c, s, x, y, x2, y2, m2, im2, p, q, P, Qy, e, c2, den, ImE, g = G
    v = mul(B2, sq(im2)); wr = mul(v, sub(x2, y2)); wi = mul(mul(2., v), mul(x, y)); P = isect(P, csq(add(K2, wr), wi)[0])
    Qm = neg(mul(Qy, y)); PK = isect(div(add(mul(wr, add(P, K)), mul(wi, Qm)), add(sq(add(P, K)), sq(Qm))), sub(P, K))
    ReE = add(add(PK, mul(mu, sub(1., mul(a0, mul(x, im2))))), div(mul(mul(2., e), sub(e, c2)), den))
    F = add(mul(r, ReE), mul(mul(4., c), ImE)); L = G+(P, PK, ReE, F)
    STAT["inverted_interior"] += int((inverted(L) & (kind == 2)).sum())
    return np.where(ordered(L), F.a, -np.inf), np.zeros(len(r.a), bool)
def gap0(mu, r, th, a0, clamp=True):        # pointwise lower bound of Delta = E(r) - Re E(z(th)) at the feasible points of the box
    G = geom(mu, r, th, a0, clamp); A, B2, am, K, K2, c, s, x, y, x2, y2, m2, im2, p, q, P, Qy, e, c2, den, ImE, g = G; B = sqrt(B2); T = add(A, am)
    W1 = lambda p, q, X, Y: div(mul(B2, add(p, mul(K, X))), add(sq(add(p, mul(K, X))), sq(add(q, mul(K, Y)))))
    W2 = lambda p, q, M: mul(mul(.5, B), log(div(add(sq(add(B, p)), sq(q)), mul(K2, M)))); z = I(np.zeros_like(r.a))
    lg = sub(mul(.5, log(den)), log(sub(1., exp(mul(-2., r)))))
    V = add(add(mul(mul(mu, r), sub(1., c)), add(sub(W1(T, z, r, z), W1(p, q, x, y)), sub(W2(p, q, m2), W2(T, z, sq(r))))),
            add(mul(mul(.5, am), log(div(m2, sq(r)))), lg))
    L = G+(B, lg, V); od = ordered(L); return np.where(od, V.a, -np.inf), od, inverted(L)
def grad(mu, r, th, a0):                    # d Delta/d(mu,r,th) on an interior box; B^2 is not cut off
    G = geom(mu, r, th, a0, clamp=False); A, B2, am, K, K2, c, s, x, y, x2, y2, m2, im2, p, q, P, Qy, e, c2, den, ImE, g = G; B = sqrt(B2); T = add(A, am)
    dl = mul(.5, log(div(mul(sq(r), add(sq(add(B, p)), sq(q))), mul(sq(add(B, T)), m2))))
    Bm = div(add(sub(mul(a0, A), sq(r)), mul(mu, sub(sq(a0), sq(r)))), B)
    Br = div(sub(mul(T, sub(div(A, r), div(g, r))), mul(K2, r)), B)
    dmu = add(add(mul(Bm, dl), div(sub(T, p), K)), mul(mul(.5, a0), log(div(m2, sq(r)))))
    ReE = sub(sub(P, mul(am, mul(x, im2))), div(sub(1., sq(e)), den))
    dr = sub(mul(Br, dl), mul(c, ReE)); dth = add(mul(mul(r, s), ReE), mul(mul(2., c), mul(y, ImE)))
    L = G+(B, dl, dmu, dr, dth); return dmu, dr, dth, ordered(L) & (B2.a > 0), inverted(L)
def gap(mu, r, th, a0, kind):               # gap0 on every box; on interior boxes that gap0 leaves open, the mean-value bound
    v, od, bad = gap0(mu, r, th, a0); STAT["inverted_interior"] += int((bad & (kind == 2)).sum())
    mv = np.zeros(len(v), bool); i = np.where((kind == 2) & ~(v > 0))[0]
    if len(i):
        mu, r, th = pick(mu, i), pick(r, i), pick(th, i); STAT["mv_calls_not_interior"] += int((classify(mu, r, a0) != 2).sum())
        m = lambda x: (x.a+x.b)/2; M = [I(m(mu)), I(m(r)), I(m(th))]         # doubles in the box
        h = lambda x, m: I(np.maximum(sub(x, m).b, sub(m, x).b))             # h >= |q-m| for every q in [x.a, x.b]
        STAT["bad_midpoint"] += int(((classify(M[0], M[1], a0) != 2) | (M[2].a >= PIF.a/2)).sum())
        base, o1, b1 = gap0(*M, a0, clamp=False); D = grad(mu, r, th, a0); o2, b2 = D[3:]; STAT["inverted_interior"] += int((b1 | b2).sum())
        w = I(base)
        for x, x0, d in zip((mu, r, th), M, D): w = sub(w, mul(I(mag(d)), h(x, x0)))
        mv[i] = o1 & o2 & (w.a > 0); v[i] = np.where(mv[i], w.a, v[i])
    return v, mv
def chain(e, lo, hi):                       # the closed intervals between successive entries of e cover [lo, hi] (exact comparison)
    return bool((np.diff(e) > 0).all()) and Q(float(e[0])) <= Q(lo) and Q(float(e[-1])) >= Q(hi)
def boxes(fun, reg, re, me, te, a0=A0, cap=1e6, maxit=40):                   # reg: rational bounds of r, mu, th that the grid must cover
    cnt = np.zeros(5, int)
    if not all(chain(e, *b) for e, b in zip((re, me, te), reg)): return False, cnt
    lo = [a.ravel() for a in np.meshgrid(re[:-1], me[:-1], te[:-1], indexing="ij")]
    hi = [a.ravel() for a in np.meshgrid(re[1:], me[1:], te[1:], indexing="ij")]
    for it in range(maxit):                 # cnt: examined, infeasible, certified interior, certified straddling, of these by mean value
        n = len(lo[0]); cnt[0] += n; good = np.zeros(n, bool)
        for a in range(0, n, 20000):
            sl = slice(a, a+20000); r, m, t = [I(lo[k][sl], hi[k][sl]) for k in range(3)]
            kind = classify(m, r, a0); v = np.zeros(len(kind)); mv = np.zeros(len(kind), bool); i = np.where(kind != 0)[0]
            if len(i): v[i], mv[i] = fun(pick(m, i), pick(r, i), pick(t, i), a0, kind[i])
            g = (kind == 0) | (v > 0); good[sl] = g
            if (mv & (kind != 2)).any(): return False, cnt
            cnt[1:] += [(kind == 0).sum(), (g & (kind == 2)).sum(), (g & (kind == 1)).sum(), (g & mv).sum()]
        bad = ~good
        if not bad.any(): return True, cnt
        lo = [x[bad] for x in lo]; hi = [x[bad] for x in hi]                 # the choice of the edge to halve affects speed only
        d = np.argmax(np.array([(hi[0]-lo[0])*2, np.minimum((hi[1]-lo[1])/(lo[1]+np.exp(-2*hi[0])), 50), (hi[2]-lo[2])*3]), 0)
        mid = [(lo[k]+hi[k])/2 for k in range(3)]
        lo, hi = ([np.concatenate([lo[k], np.where(d == k, mid[k], lo[k])]) for k in range(3)],
                  [np.concatenate([np.where(d == k, mid[k], hi[k]), hi[k]]) for k in range(3)])
        if len(lo[0]) > cap: break
    return False, cnt
# Split points.  The doubles 1.8 and .2 are larger than 9/5 and 1/5, so grids that start there start one double lower.
HALF = PI/2+1e-12; RL = nextafter(1.8, 0); ML = nextafter(.2, 0); HP = PIQ[1]/2

def show(n): return f"{n[0]} boxes examined; {n[1]} infeasible, {n[2]} interior ({n[4]} by mean value), {n[3]} straddling (0 by mean value)"
def guard(tag):
    report("3f "+tag+": no mean-value bound off interior boxes, no infeasible midpoint, no listed interval inverted on an interior box", not any(STAT.values()), str(STAT))
def part2(): ok, n = circles(1.8); report("2  dominance on circles, 0<r<=9/5, all mu>=0", ok and Q(1.8) >= Q(9, 5), f"{n} boxes")
def part3(tag):
    ls = np.linspace; small = np.concatenate([[0], np.geomspace(1e-6, .2, 25)]); small[-1] = .2; big = ls(ML, 3.7, 36)
    fun, reg, grid, text = {
        "3a": (slope, ((Q(9, 5), 4), (0, Q(1, 5)), (0, HP)), (ls(RL, 4, 25), small, ls(0, HALF, 13)), "Re E decreasing on ellipses, 9/5<=r<=4, mu<=1/5"),
        "3b": (slope, ((4, 6), (0, Q(2, 5)), (0, HP)), (ls(4, 6, 25), np.concatenate([small, [.3, .4]]), ls(0, HALF, 13)), "Re E decreasing on ellipses, 4<=r<=6, mu<=2/5"),
        "3c": (slope, ((Q(9, 5), 4), (Q(1, 5), Q(37, 10)), (0, Q(1, 2))), (ls(RL, 4, 25), big, ls(0, .5, 7)), "Re E decreasing for th<=1/2, 9/5<=r<=4, 1/5<=mu<=3.7"),
        "3d": (gap, ((Q(9, 5), 4), (Q(1, 5), Q(37, 10)), (Q(1, 2), HP)), (ls(RL, 4, 25), big, ls(.5, HALF, 13)), "Delta>0 for 1/2<=th<=pi/2, 9/5<=r<=4, 1/5<=mu<=3.7")}[tag]
    for k in STAT: STAT[k] = 0
    ok, n = boxes(fun, reg, *grid); report(tag+" "+text, ok, show(n)); guard(tag)
def gt(x, v): return bool(np.isfinite(x.a)) and Q(float(x.a)) > Q(v)     # exact comparisons with rationals
def lt(x, v): return bool(np.isfinite(x.b)) and Q(float(x.b)) < Q(v)
def part3e():
    # hypothesis B>=alpha_0 mu  <=>  mu(mu+2-2 a0 coth(r)/r) <= 1/sinh^2 r; the bracket and the right side are monotone in r
    def f(r, m):
        r = enc(r); m = enc(m); y = sq(r); return sub(mul(m, sub(add(m, 2.), mul(mul(2., A0), div(rcoth(r), y)))), div(rat(r)[1], y))
    report("3e hypothesis fails for mu>=3.7, r>=9/5 and for mu>=0.4, r>=4", gt(f(Q(9, 5), Q(37, 10)), Q(1, 10)) and gt(f(Q(4), Q(2, 5)), Q(1, 100)))
def part_fn():                              # cross-check of the elementary functions against 400-bit fixed-point Taylor sums, near every table entry
    rng = np.random.default_rng(7); ok = True; u = Q(1, 2**53)
    H = 400; one = 1 << H                    # fixed point, 400 bits: >> and // round down, so the sums are approximate, not exact rationals
    def ser(X, a, b, N):                    # sum over k = a, a+b, .. < N of x^k/k!, with sign (-1)^((k-a)/2) if b = 2
        s = 0; t = one if a == 0 else X; X2 = X if b == 1 else -(X*X >> H)
        for k in range(a, N, b): s += t; t = (t*X2 >> H)//(k+1 if b == 1 else (k+1)*(k+2))
        return s
    def lg(z):                              # 2 atanh z, |z| <= 1/3
        s = 0; t = z; y = z*z >> H
        for i in range(110): s += t//(2*i+1); t = t*y >> H
        return 2*s
    fx = lambda t: int(Q(float(t))*one); near = lambda v, e, tol: abs(fx(v)-e) <= int(tol*one)+(one >> 300)
    for t in np.concatenate([np.clip((np.arange(E0, E1+1)+rng.uniform(-.5, .5, E1-E0+1))/32, -13, 7), [-13., 7., 0., 1/64, -1/64, 3/64, 1e-9]]):
        e = ser(fx(t), 0, 1, 140); ok &= near(expf(t), e, 5*u*Q(e, one))
    for t in np.concatenate([np.clip((np.arange(T1+1)+rng.uniform(-.5, .5, T1+1))/32, 0, 4.5), [0., 4.5, 1/64, 3/64, 1e-9, PI/2, PI]]):
        c, s = trig(t); ok &= near(c, ser(fx(t), 0, 2, 100), 6*u) and near(s, ser(fx(t), 1, 2, 100), 6*u)
    ln2 = lg(one//3)
    for t in np.concatenate([rng.uniform(.5, 1, 200), rng.uniform(.4, 2.5, 40), np.exp(rng.uniform(-30, 30, 40)), [1., .5, nextafter(1., 0), nextafter(1., 2)]]):
        m, k = np.frexp(t); X = fx(m); e = int(k)*ln2+lg((X-one)*one//(X+one)); ok &= near(logf(t)[0], e, 5*u*(1+abs(int(k))))
    report("0  exp, log, sin, cos within the proved error bounds at sample points (cross-check)", ok)

# ---------------------------------------------------------------- Part 4: constants of the hand estimates (interval arithmetic)
def part4():
    F = lambda x: enc(Q(x)); a0 = A0; e6 = exp(F(-12)); S6 = div(sq(sub(1., e6)), mul(4., e6)); PI2 = mul(.5, PIF)     # e^-12, sinh^2 6
    G = lambda x: sub(sub(6., x), mul(a0, log(div(F(6), sqrt(add(sq(x), sq(PI2)))))))
    c6 = div(rcoth(F(6)), F(36))                                             # coth(6)/6
    br = sub(2., mul(mul(2., a0), c6)); m6 = div(inv(S6), br); x0 = mul(.5, sub(a0, sqrt(sub(sq(a0), PISQ))))
    L1 = lambda t: log(add(1., exp(t)))
    ok = gt(sub(mul(div(F(4), PISQ), div(F(1), sq(mul(6., c6)))), F(Q(1, 6))), Q(1, 5)) and gt(G(F(3)), Q(28, 100)) and gt(G(x0), Q(-7, 10))
    ok &= gt(G(F(6)), 0) and gt(x0, Q(59, 100)) and lt(x0, Q(6, 10)) and gt(br, Q(42, 100)) and lt(m6, Q(6, 10**5))
    ok &= gt(sub(L1(F(-6)), L1(F(-12))), Q(24, 10**4)) and gt(sub(L1(neg(PIF)), L1(F(-12))), Q(42, 1000)) and lt(div(mul(F(72), inv(PIF)), S6), Q(6, 10**4))
    ch = mul(.5, add(exp(F(Q(1, 2))), exp(F(Q(-1, 2)))))
    ok &= gt(L1(F(-1)), Q(313, 1000)) and lt(log(ch), Q(1202, 10**4))
    report("4  constants for r>=6 and Case 3 (interval arithmetic)", ok)

# ---------------------------------------------------------------- Part 5: controls
def Edirect(z, mu, B, K, a0):
    s = np.sqrt(B*B+K*K*z*z+0j); return (s+B*np.log(K*z/(B+s))-a0*mu*np.log(z)-np.log(np.sinh(z))).real
def part5():
    rng = np.random.default_rng(1); a0 = 3+3**.5; worst = 0; cnt = 0; ok = True
    while cnt < 300:
        r = rng.uniform(.3, 6); mu = rng.uniform(0, 3.5)*rng.random()**3; K = 1+mu; B2 = (r/np.tanh(r)+a0*mu)**2-K*K*r*r
        if B2 < (a0*mu)**2: continue
        B = np.sqrt(B2); cnt += 1; one = lambda v: I(np.array([v]))
        if r > 1.8:
            th = rng.uniform(.05, 1.5); f = lambda t: Edirect(r*np.cos(t)+2j*np.sin(t), mu, B, K, a0); D = Edirect(r+0j, mu, B, K, a0)-f(th)
            worst = max(worst, abs(gap0(one(mu), one(r), one(th), A0)[0][0]-D), abs(slope(one(mu), one(r), one(th), A0, np.array([2]))[0][0]+(f(th+1e-5)-f(th-1e-5))/2e-5/np.sin(th))*1e-3)
        else:
            C = rng.uniform(-.99, .9); f = lambda C: Edirect(r*np.exp(.5j*np.arccos(C)), mu, B, K, a0); s, R, Bh = one(1/K), one(r*r), one(B2/K**2)
            Y, D = circ_YD(s, R, Bh, one(C)); y = (f(C+1e-5)-f(C-1e-5))/2e-5/(K*r*r); worst = max(worst, abs((Y.a+Y.b)[0]/2-y)*1e-3)
            ok &= Y.b[0]-Y.a[0] < 2e-2
            if r*r < .7*B2/K**2: worst = max(worst, abs(circ_val(s, R, Bh, cheb([C]))[0, 0]-(Edirect(r+0j, mu, B, K, a0)-f(C))/(K*r*r))*1e-3,
                                             abs(circ_end(s, R, Bh)[0]*2*K*r**6-(Edirect(r+0j, mu, B, K, a0)-Edirect(1j*r+1e-12, mu, B, K, a0))))
    w2 = 0; cnt = 0
    while cnt < 200:                        # the three derivatives of the mean-value bound against central differences
        r = rng.uniform(1.8, 4); mu = rng.uniform(.2, 3); th = rng.uniform(.5, 1.5); one = lambda v: I(np.array([v]))
        if classify(one(mu), one(r), A0)[0] != 2: continue
        def DL(m, r, t):
            K = 1+m; B = np.sqrt((r/np.tanh(r)+a0*m)**2-K*K*r*r); return Edirect(r+0j, m, B, K, a0)-Edirect(r*np.cos(t)+2j*np.sin(t), m, B, K, a0)
        cnt += 1; h = 1e-5; g = grad(one(mu), one(r), one(th), A0); g = [(x.a[0]+x.b[0])/2 for x in g[:3]]
        nd = [(DL(mu+h, r, th)-DL(mu-h, r, th))/(2*h), (DL(mu, r+h, th)-DL(mu, r-h, th))/(2*h), (DL(mu, r, th+h)-DL(mu, r, th-h))/(2*h)]
        w2 = max(w2, max(abs(x-y)/(1+abs(y)) for x, y in zip(g, nd)))
    report("5a' derivatives in the mean-value bound agree with central differences", w2 < 1e-5, f"max deviation {w2:.1e}")
    report("5a interval formulas agree with direct evaluation of E", ok and worst < 1e-6, f"max scaled deviation {worst:.1e}")
    # with a slope larger than 6+2 sqrt 3 dominance is false near r=0, mu=1/sqrt 3, so the check must reject it
    report("5b control: alpha_0 enlarged by 0.01 is not certified", not circles(1.8, .01, maxit=6)[0])
    ok = True; cnt = 0; zeros = set()
    for lam, ns in ((Q(13, 2), range(3, 31)), (Q(12), range(3, 31)), (Q(30), (5, 20, 48, 50, 51, 52, 60)), (Q(1)+Q(100, 3), (57, 58, 59))):
        D, M = Fval(lam)
        for n in ns:
            for L in range(1, min((n-1)//2, 14)+1):
                h = hseq(n, n-1-2*L+(D-1)/2, (n-1+lam)**2, L)[L]; cnt += 1
                ok &= h > 0 if L >= 2 else h >= 0
                if h == 0: zeros.add((lam, n, L)); ok &= n+3*(lam-1)**2/n == M+3*(lam-1)**2/M
    report("5c exact samples at D=F(lambda): positive for L>=2, zero only at minimizers", ok, f"{cnt} values, {len(zeros)} zeros")

# ---------------------------------------------------------------- Part 6: 0 < lambda <= 6, exact
# delta = lambda-1; on each piece D = D_M(delta) = 7+6 delta+M+3 delta^2/M and delta = (lo+hi s)/(1+s), s >= 0;
# 4p(p+b-1) h_p = sum_{r=2}^{p+1} alpha_r M(p,r) h_{p+1-r}, alpha_r = 2^(2r-1)/(2r)!.
# (M, lo, hi, strip width w, packing width in bits)
PIECES = [(3, Q(-1), Q(2), 6, 256), (4, Q(2), Q(13, 5), 7, 384), (5, Q(5, 2), Q(19, 6), 8, 448),
          (6, Q(25, 8), Q(15, 4), 10, 704), (7, Q(11, 3), Q(13, 3), 11, 768),
          (8, Q(30, 7), Q(49, 10), 12, 896), (9, Q(39, 8), Q(5), 13, 896)]
# ---------------------------------------------------------------- sparse integer polynomials
NV = 6
class Poly:
    __slots__ = ("d",)
    def __init__(self, d): self.d = d
    @staticmethod
    def of(o): return o.d if isinstance(o, Poly) else ({(0,) * NV: o} if o else {})
    def _comb(self, o, c):
        d = dict(self.d)
        for k, v in Poly.of(o).items():
            t = d.get(k, 0) + c * v
            if t: d[k] = t
            else: d.pop(k, None)
        return Poly(d)
    def __add__(self, o): return self._comb(o, 1)
    __radd__ = __add__
    def __sub__(self, o): return self._comb(o, -1)
    def __rsub__(self, o): return (self * -1)._comb(o, 1)
    def __mul__(self, o):
        d = {}
        for k, v in self.d.items():
            for m, w in Poly.of(o).items():
                t = tuple(map(int.__add__, k, m)); d[t] = d.get(t, 0) + v * w
        return Poly({k: v for k, v in d.items() if v})
    __rmul__ = __mul__
    def norm1(self): return sum(abs(v) for v in self.d.values())
V = [Poly({tuple(int(i == j) for j in range(NV)): 1}) for i in range(NV)]

def model(M, lo, hi, l, s, L):
    """Return Mpr(p,r) = 2 M B^2 M(p,r) and den(p) = 2 M B^2 * 4p(p+b-1), with delta=A/B on D=D_M."""
    q = lo.denominator * hi.denominator
    A = int(lo * q) + int(hi * q) * s; B = q * (1 + s)
    MB = M * (B * B); D = (7 + M) * MB + 6 * M * (A * B) + 3 * (A * A)       # D = M B^2 * dimension
    c = l + 2 * L + 1; k2 = M * (2 * c * (A * B) + A * A)                    # M B^2 (kappa^2-c^2)
    tb = (2 * l - 1) * MB + D                                                # M B^2 * 2b
    def Mpr(p, r):
        g = p + 1 - r
        return (k2 * (r * (2 * r - 1)) + 2 * c * ((2 * c + 1) * MB - tb) * r
                + 2 * c * (tb - (c + 2) * MB)
                - 4 * g * ((2 * g - 2) * MB + tb - 2 * c * MB + 2 * c * r * MB))
    def den(p): return 4 * p * ((2 * p + 2 * l - 3) * MB + D)
    return Mpr, den

# ---------------------------------------------------------------- A. reduction and recurrence
def series_h(c, b, k2, P):
    """h_0..h_P directly from the two Taylor series (exact)."""
    sh = [Q(1, factorial(2 * i + 1)) for i in range(P + 1)]
    f = [Q(1)] + [Q(0)] * P                      # f = (sinh z/z)^(-c):  f' g = -c g' f
    for m in range(1, P + 1):
        f[m] = sum((Q(-c) * i - (m - i)) * sh[i] * f[m - i] for i in range(1, m + 1)) / m
    t = [Q(1)]
    for i in range(1, P + 1): t.append(t[-1] * k2 / (4 * i * (b + i - 1)))
    return [sum(f[i] * t[m - i] for i in range(m + 1)) for m in range(P + 1)]

def gegenbauer_coeffs(n, lam, D):
    """Expand prod_{k=1}^{n-1}(x+(2k-n)/(n-1+lam)) in C_l^{((D-3)/2)} by triangular elimination."""
    al = (D - 3) / 2; p = [Q(1)]
    for k in range(1, n):
        a = Q(2 * k - n) / (n - 1 + lam)
        p = [(p[i - 1] if i else 0) + (a * p[i] if i < len(p) else 0) for i in range(len(p) + 1)]
    C = [[Q(1)], [Q(0), 2 * al]]
    for m in range(2, n):
        q = [Q(0)] * (m + 1)
        for i, v in enumerate(C[m - 1]): q[i + 1] += 2 * (m + al - 1) * v / m
        for i, v in enumerate(C[m - 2]): q[i] -= (m + 2 * al - 2) * v / m
        C.append(q)
    out = [Q(0)] * n
    for l in range(n - 1, -1, -1):
        out[l] = p[l] / C[l][l]
        for i, v in enumerate(C[l]): p[i] -= out[l] * v
    return out

def part_A():
    ok = True
    for lam, D in ((Q(1, 3), Q(5)), (Q(2), Q(17)), (Q(7, 2), Q(29)), (Q(6), Q(101, 2))):
        for n in range(1, 10):
            N = n - 1; k = N + lam; got = gegenbauer_coeffs(n, lam, D)
            t = Q(1, 7)          # residue formula R_n(t) against the product, at a sample t
            mu = (n + lam - 1) / lam; x = 1 + 2 * t / mu; num = den = pr = Q(1)
            for j in range(N):
                num *= (1 + lam) / 2 + lam * t + j; den *= (1 + 3 * lam) / 2 + j
            for j in range(1, n): pr *= x + (2 * j - n) / k
            ok &= num == pr * (k / 2) ** N and den > 0
            for l in range(n):
                if (N - l) % 2: ok &= got[l] == 0; continue
                L = (N - l) // 2; b = l + (D - 1) / 2; h = series_h(n, b, k * k, L)
                poch = Q(1)
                for i in range(l): poch *= (D - 3) / 2 + i
                ok &= got[l] == factorial(N) * Q(1, 2 ** l) * k ** (l - N) / poch * h[L]
    report("A1 Gegenbauer coefficient = positive factor * h_L (n<=9, 4 samples)", ok)
    ok = True
    for M, lo, hi, w, W in PIECES:
        s = Q(2, 3); dl = (lo + hi * s) / (1 + s); D = 7 + 6 * dl + M + 3 * dl * dl / M
        for l in (0, 3):
            for L in (3, 8):
                Mpr, den = model(M, lo, hi, l, s, L); c = l + 2 * L + 1; b = l + (D - 1) / 2
                h = series_h(c, b, (c + dl) ** 2, L)
                for p in range(1, L + 1):
                    ok &= den(p) * h[p] == sum(Q(2 ** (2 * r - 1), factorial(2 * r)) * Mpr(p, r) * h[p + 1 - r]
                                               for r in range(2, p + 2))
                ok &= h[1] == (3 * (c + dl) ** 2 - 2 * b * c) / (12 * b)
    report("A2 Bessel recurrence and the formula for h_1 (samples on every piece)", ok)

# ---------------------------------------------------------------- B. bulk
def part_B(M, lo, hi, w):
    l, s, X, Y, U, _ = V                         # r=2+Y, p=U+Y+1, L=p+w+X
    Mpr, _ = model(M, lo, hi, l, s, U + Y + 1 + w + X)
    m = Mpr(U + Y + 1, Y + 2)
    return bool(m.d) and min(m.d.values()) >= 0, len(m.d)

# ---------------------------------------------------------------- C. first exit certificate
def scale(w):
    """S with S^(r-1) alpha_r an integer for 2<=r<=w+1."""
    S = 1
    for pr in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        e = 0
        for r in range(2, w + 2):
            n = factorial(2 * r); v = 0
            while n % pr == 0: n //= pr; v += 1
            if pr == 2: v -= 2 * r - 1
            e = max(e, -(-v // (r - 1)))
        S *= pr ** e
    return S

def part_C(M, lo, hi, w, W, probe=None):
    """All coefficients of the exit polynomial in (l,s,X,Y), R=w+X, L=w+X+Y, are >= 0.
    l,s are packed in one integer (slot width W); a norm bound guarantees |coefficient| < 2^(W-1)."""
    l, s, L, R, _, _ = V
    Mpr, den = model(M, lo, hi, l, s, L); S = scale(w); ns = 2 * w + 1
    al = {}
    for r in range(2, w + 2):
        num = S ** (r - 1) * 2 ** (2 * r - 1); assert num % factorial(2 * r) == 0
        al[r] = num // factorial(2 * r)
    def pack(p):                              # -> {R-degree: {L-degree: [(bit shift, coefficient)]}}, the packed integers term by term
        o = {}
        for (i, j, k, r, _, _), v in p.d.items():
            o.setdefault(r, {}).setdefault(k, []).append((W * (j + ns * i), v))
        return o
    def mul(X, B):
        Y = [0] * (len(X) + max(B))
        for k, v in B.items():
            for i, x in enumerate(X):
                if x: Y[i + k] += sum((x * c) << h for h, c in v)
        return Y
    def add(X, Y):
        if len(X) < len(Y): X, Y = Y, X
        X = list(X)
        for i, y in enumerate(Y): X[i] += y
        return X
    dens = [den(L - u) for u in range(w)]; pd = [pack(d)[0] for d in dens]; nd = [d.norm1() for d in dens]
    Phi, nP = [[1]], [1]                      # Phi_d = S^d F_d prod_{u<d} den_u
    for d in range(1, w):
        acc, na = [0], 0
        for u in range(d):
            if u: acc = mul(acc, pd[u]); na *= nd[u]
            m = Mpr(L - u, d - u + 1) * al[d - u + 1]
            acc = add(acc, mul(Phi[u], pack(m)[0])); na += nP[u] * m.norm1()
        Phi.append(acc); nP.append(na)
    acc, na = {}, 0                           # polynomial in R with coefficient lists in L
    for u in range(w):
        if u: acc = {k: mul(v, pd[u]) for k, v in acc.items()}; na *= nd[u]
        g = Poly.of(2 ** (w - 1 - u) * S ** (w - 1 - u)); g = Poly(g)
        for i in range(u): g = g * ((R + 1 - i) * (2 * R + 1 - 2 * i))
        m = g * Mpr(L - u, R - u + 1)
        for r, B in pack(m).items():
            t = mul(Phi[u], B); acc[r] = add(acc[r], t) if r in acc else t
        na += nP[u] * m.norm1()
    dL = max(map(len, acc.values())); deg = dL + max(acc)
    U = [[0] * deg for _ in range(dL)]        # L=R+Y : U[Y-degree][R-degree]
    for r, v in acc.items():
        for i, x in enumerate(v):
            if x:
                for j in range(i + 1): U[j][i - j + r] += x * comb(i, j)
    if (na * 2 ** dL * (1 + w) ** deg).bit_length() >= W - 2:
        return False, "slot width too small"
    off = sum(1 << (W * i + W - 1) for i in range(ns * (2 * w + 1))); cnt = 0
    for row in U:
        for i in range(deg):                  # R=w+X
            for k in range(deg - 2, i - 1, -1): row[k] += w * row[k + 1]
        for x in row:
            if x:
                cnt += 1
                if x < 0 or (x + off) & off != off: return False, "negative coefficient"
    if not probe:                             # strictness: constant monomial (s = 0) and top power of s (s = infinity) at l = X = Y = 0
        k0 = U[0][0] & ((1 << W)-1); k1 = (U[0][0] >> (W * 2 * w)) & ((1 << W)-1)
        if not (k0 > 0 and k1 > 0): return False, "constant monomial"
    if probe:                                 # value of the certified polynomial at (l,s,X,Y)
        pl, ps, pX, pY = probe; val = Q(0); mask = (1 << W) - 1
        for j, row in enumerate(U):
            for i, x in enumerate(row):
                t = 0
                while x:
                    val += (x & mask) * Q(pl) ** (t // ns) * ps ** (t % ns) * pX ** i * pY ** j
                    x >>= W; t += 1
        return val
    return cnt > 0, "%d (X,Y)-monomials" % cnt

def probe_C():
    """Compare the packed polynomial with E_R computed directly from its definition, and test
    h_L = sum_R E_R h_{L-R}, at sample points."""
    ok = True
    for (M, lo, hi, w, W), l, sv in ((PIECES[0], 2, Q(3, 2)), (PIECES[1], 1, Q(1, 3))):
        L = w + 3; Mpr, den = model(M, lo, hi, l, sv, L); dl = (lo + hi * sv) / (1 + sv)
        al = lambda r: Q(2 ** (2 * r - 1), factorial(2 * r))
        C = lambda p, r: al(r) * Mpr(p, r) / den(p)
        f = [Q(1)]
        for d in range(1, w): f.append(sum(f[u] * C(L - u, d - u + 1) for u in range(d)))
        E = {R: sum(f[u] * C(L - u, R - u + 1) for u in range(w)) for R in range(w, L + 1)}
        D = 7 + 6 * dl + M + 3 * dl * dl / M; c = l + 2 * L + 1
        h = series_h(c, l + (D - 1) / 2, (c + dl) ** 2, L)
        ok &= h[L] == sum(E[R] * h[L - R] for R in E)
        dens = Q(1)
        for u in range(w): dens *= den(L - u)
        for R in (w, w + 2):
            v = part_C(M, lo, hi, w, W, probe=(l, sv, R - w, L - R))
            ok &= v == E[R] * dens * (2 * scale(w)) ** (w - 1) / al(R + 1)
    report("A3 first-exit identity and certificate polynomial against direct evaluation", ok)

# ---------------------------------------------------------------- D. shallow trajectories
def pos_halfline(p, depth=0):
    """Certify p(s)>0 for 0<=s<=infinity (at infinity: leading coefficient) after exact bisection at s=1."""
    if p[0] <= 0 or p[-1] <= 0: return False
    if min(p) >= 0: return True
    if depth > 14: return False
    n = len(p) - 1
    right = [sum(p[i] * comb(i, j) for i in range(j, n + 1)) for j in range(n + 1)]      # s=1+t
    left = [0] * (n + 1)                                                                # s=t/(1+t)
    for i, v in enumerate(p):
        for j in range(n - i + 1): left[i + j] += v * comb(n - i, j)
    return pos_halfline(right, depth + 1) and pos_halfline(left, depth + 1)

def shallow_poly(M, lo, hi, L, S):
    l, s = V[0], V[1]; Mpr, den = model(M, lo, hi, l, s, L); H = [Poly(Poly.of(1))]
    for p in range(1, L + 1):
        acc = Poly({})
        for g in range(p):
            if g: acc = acc * den(g)
            r = p + 1 - g; a = S ** (r - 1) * 2 ** (2 * r - 1); assert a % factorial(2 * r) == 0
            acc = acc + H[g] * Mpr(p, r) * (a // factorial(2 * r))
        H.append(acc)
    d = {}
    for k, v in H[L].d.items(): d.setdefault(k[0], {})[k[1]] = v
    ns = 1 + max(k[1] for k in H[L].d); return [[d.get(i, {}).get(j, 0) for j in range(ns)] for i in range(1 + max(d))]

def part_D(M, lo, hi, w):
    S = scale(w); info = []
    for L in range(2, w):
        P = shallow_poly(M, lo, hi, L, S); nl = len(P); ns = len(P[0]); l0 = 0
        def shifted(a):
            return [[sum(P[i][j] * comb(i, m) * a ** (i - m) for i in range(m, nl)) for j in range(ns)] for m in range(nl)]
        while min(min(r) for r in shifted(l0)) < 0:
            l0 += 1
            if l0 > 60: return False, "no shift for L=%d" % L
        for a in range(l0):
            p = [sum(P[i][j] * a ** i for i in range(nl)) for j in range(ns)]
            if (M, L, a) == (3, 2, 0):
                # (n,l)=(5,0): must be a positive multiple of (w-4)^2 (w^2-1), w=lambda+2=3+delta
                q = [1]          # with delta=(-1+2s)/(1+s): w-4=(s-2)/(1+s), w-1=(1+4s)/(1+s), w+1=(3+6s)/(1+s)
                for f in ((-2, 1), (-2, 1), (1, 4), (3, 6)):
                    q = [(f[0] * q[i] if i < len(q) else 0) + (f[1] * q[i - 1] if i else 0) for i in range(len(q) + 1)]
                if not (len(p) == len(q) and p[0] * q[0] > 0 and all(p[0] * y == q[0] * x for x, y in zip(p, q))):
                    return False, "touching zero"
            elif not pos_halfline(p): return False, "L=%d l=%d" % (L, a)
        top = shifted(l0)[0]                  # l = l0: value at s = 0 and at s = infinity (degree 2L) must be positive
        if not (ns == 2 * L + 1 and top[0] > 0 and top[-1] > 0): return False, "strictness L=%d" % L
        info.append(l0)
    return True, "shifts l0(L=2..)=%s" % info

# ---------------------------------------------------------------- E. covering, samples
def part_E():
    ok = PIECES[0][1] == -1 and PIECES[-1][2] == 6 - 1 and [p[0] for p in PIECES] == list(range(3, 10))
    for M, lo, hi, w, W in PIECES:
        ok &= M == 3 or (lo > 0 and 3 * lo * lo <= M * (M - 1))
        ok &= M == 9 or 3 * hi * hi >= M * (M + 1)
    ok &= 3 * PIECES[-1][2] ** 2 <= 9 * 10
    report("E1 pieces contain {delta : M(M-1) <= 3 delta^2 <= M(M+1)} and cover 0<lambda<=6", ok)
    ok = True
    for lam in (Q(1, 50), Q(1), Q(2), Q(3), Q(16, 5), Q(9, 2), Q(6)):
        rhs, M = min((1 + 6 * lam + m + 3 * (lam - 1) ** 2 / m, m) for m in range(3, 40))
        for n in range(1, 17):
            g = gegenbauer_coeffs(n, lam, rhs); ok &= min(g) >= 0
            if n == M: ok &= g[n - 3] == 0 and gegenbauer_coeffs(n, lam, rhs + Q(1, 100))[n - 3] < 0
    report("E2 direct expansion at D=RHS: no negative c_{n,l} for n<=16; c_{M,M-3} changes sign", ok)
    report("E3 c_{5,0}=0 at lambda=2, D=17", gegenbauer_coeffs(5, Q(2), Q(17))[0] == 0)

# ---------------------------------------------------------------- Part 7: statement checks
def part7():
    # with X = 3 (lambda-1)^2: (3+X/3)^2-(1+4X) = (X-6)(X-12)/9, compared at 3 points (quadratics in X)
    ok = all((3+x/3)**2-1-4*x == (x-6)*(x-12)/9 for x in (Q(0), Q(1), Q(5)))
    # for 3 <= M, M(M-1) <= X <= M(M+1): (M+X/M)^2 <= 1+4X, since (M-X/M)^2 <= 1 <=> |M^2-X| <= M
    ok &= all((M+Q(X)/M)**2 <= 1+4*X for M in range(3, 60) for X in range(M*(M-1), M*(M+1)+1))
    # for 0 < t = sqrt X < sqrt 6: eps = (3-t)^2/3 and eps-1/(4t) = f(t)/(12t), f(t) = 4t(3-t)^2-3 (12t times it: cubics, compared at 5 points)
    f = lambda t: 4*t*(3-t)**2-3
    ok &= all(12*t*((3-t)**2/3-1/(4*t)) == f(t) for t in (Q(1, 7), Q(1), Q(3, 2), Q(2), Q(12, 5)))
    # f is a cubic: one sign change in each of three disjoint intervals means exactly one simple root in each and no others
    br = [(Q(88, 1000), Q(89, 1000)), (Q(2446, 1000), Q(2447, 1000)), (Q(3465, 1000), Q(3466, 1000))]
    ok &= [(f(a) > 0, f(b) > 0) for a, b in br] == [(False, True), (True, False), (False, True)] and all(f(a)*f(b) != 0 for a, b in br)
    ok &= br[1][1]**2 < 6 and br[2][0]**2 > 12                 # t_-, t_+ < sqrt 6; the third root lies beyond sqrt 12, where M = 3 is no minimizer
    ok &= f(Q(1, 100)) < 0 and f(Q(1)) > 0 and f(Q(2)) > 0 and f(Q(2448, 1000)) < 0 and Q(2448, 1000)**2 < 6
    report("7a range of the epsilon bound: strict bound fails exactly for t_- <= t <= t_+ (closed), t = sqrt3 (lambda-1) > 0", ok, "4t(3-t)^2-3: signs -,0,+,0,- on (0, sqrt 6); roots in (0.088, 0.089), (2.446, 2.447)")
    # decimals: signs of f at rational t, and at t = sqrt3 (lambda-1) for rational lambda, exact in Q(sqrt 3)
    e5 = lambda k: Q(k, 100000); g = lambda la: 4*(R3(0, 1)*(la-1))*(3-R3(0, 1)*(la-1))**2-3
    ok = f(e5(8847)) < 0 < f(e5(8848)) and f(e5(244629)) > 0 > f(e5(244630)) and f(e5(346522)) < 0 < f(e5(346523))
    ok &= (-g(e5(105108))).pos() and g(e5(105109)).pos() and g(e5(241237)).pos() and (-g(e5(241238))).pos() and (e5(241238)-1)**2 < 2
    report("7a' end points: t_- = 0.08847.., t_+ = 2.44629.., lambda = 1.05108.. and 2.41237.. (truncated), exact signs", ok)
    ok = True                                                  # upper bound D_c <= F: the coefficient (M, M-3) at, below and above D = F
    for lam in (Q(1, 2), Q(2), Q(3), Q(5), Q(13, 2), Q(7), Q(10), Q(12)):
        D, M = Fval(lam); v = [partial_waves(M, D+x, lam)[M-3] for x in (Q(-1, 100), Q(0), Q(1, 100))]; ok &= v[0] > 0 and v[1] == 0 and v[2] < 0
    report("7g c_{M,M-3} is > 0, = 0, < 0 just below, at, just above D = F(lambda), from the definition (samples, 1/2 <= lambda <= 12)", ok)
    p = partial_waves(5, Q(17), Q(2)); ok = p[0] == 0 and p[2] > 0 and p[4] > 0 and Fval(Q(2)) == (17, 3)
    for j in range(1, 13):
        lam = Q(j, 4); w = lam+2; h = hseq(5, (w*w)/2, (4+lam)**2, 2)[2]; ok &= h == (w-4)**2*(w*w-1)/(12*w*w*(w*w+2)); ok &= (h == 0) == (lam == 2)
    report("7b c_{5,0}(17,2) = 0 exactly; closed form along D = (lambda+2)^2+1", ok, f"level 5 partial waves {[str(v) for v in p]}")
    tab = {Q(1, 2): Q(29, 4), Q(1): Q(10), Q(2): Q(17), Q(3): Q(26), Q(4): Q(177, 5), Q(5): Q(314, 7), Q(6): Q(163, 3), Q(13, 2): Q(2363, 40), Q(12): Q(2111, 19), Q(30): Q(14073, 50), Q(103, 3): Q(28055, 87)}
    report("7c table of F", all(Fval(k)[0] == v for k, v in tab.items()))
    # weights of the recurrence at D = 3 lambda+5, polynomials in l, u=r-2, m=p+1-r, q=L-p, lambda
    l, u, m, q, la, _ = V; r = u+2; p = m+u+1; L = q+p; c = l+2*L+1; D = 3*la+5; g = m; tb = 2*l+D-1
    M2 = (2*c*(la-1)+(la-1)*(la-1))*(r*(2*r-1))+2*c*(2*c-tb+1)*r+2*c*(tb-c-2)-4*g*(2*g-2+tb-2*c+2*c*r)
    report("7d all recurrence weights at D = 3 lambda+5 have nonnegative coefficients", min(M2.d.values()) > 0, f"{len(M2.d)} monomials")
def circle_ratio(L, lam, N=20000):          # Re int_{right half} H e^{-iL phi} / int_{left half} |H| on the saddle circle, n = minimizer
    X = 3*(lam-1)**2; M0 = max(3, isqrt(int(X))-2); mn, n = min((M+X/M, M) for M in range(M0, M0+6)); d = lam-1; J = 40
    b = n-1-2*L+(6+6*d+mn)/2; sg = [0, (n+d)**2/(4*b)]; co = [0, n*(L-1)/(3*b)]
    for j in range(2, J+1): sg.append(sum(sg[i]*sg[j-i] for i in range(1, j))/(b-1+j))       # Rayleigh sums times kappa^(2j)
    for j in range(2, J+1): co.append((-1)**(j-1)*(sg[j]-n*sum(i**-(2.*j) for i in range(1, 200))/PI**(2*j))/j)
    lo, hi = 0., 5.
    for _ in range(100):
        x = (lo+hi)/2; lo, hi = (x, hi) if sum(j*co[j]*x**j for j in range(1, J+1)) < L else (lo, x)
    ph = (np.arange(N)+.5)/N*2*PI-PI; v = hi*np.exp(1j*ph); lg = sum(co[j]*v**j for j in range(1, J+1)); H = np.exp(lg-lg.real.max()); rt = abs(ph) < PI/2
    return float((H*np.exp(-1j*L*ph)).real[rt].sum()/abs(H)[~rt].sum())
def part7f():
    v = [circle_ratio(9, x) for x in (1e2, 1e4, 1e6, 1e8)]
    report("7e illustration of Proposition 5, depth 9: ratio falls below 1", v[0] > 1 > v[-1] and v == sorted(v, reverse=True), "lambda=1e2,1e4,1e6,1e8: "+", ".join(f"{x:.3f}" for x in v))

# ---------------------------------------------------------------- driver
def piece(M):
    M, lo, hi, w, W = PIECES[M-3]
    ok, info = part_B(M, lo, hi, w); report("6B M=%d bulk, w=%d" % (M, w), ok, "%d terms" % info)
    ok, info = part_D(M, lo, hi, w); report("6D M=%d shallow 2<=L<%d, strict" % (M, w), ok, info)
def pieceC(M):
    M, lo, hi, w, W = PIECES[M-3]
    ok, info = part_C(M, lo, hi, w, W); report("6C M=%d first exit, strict" % M, ok, info)
TASKS = [("piece 9, 6C", pieceC, (9,)), ("piece 9, 6B 6D", piece, (9,)), ("half-ellipses 3d", part3, ("3d",)), ("piece 8, 6C", pieceC, (8,)), ("piece 8, 6B 6D", piece, (8,)), ("half-ellipses 3c", part3, ("3c",)),
         ("half-ellipses 3a", part3, ("3a",)), ("half-ellipses 3b", part3, ("3b",)), ("circles", part2, ()), ("ranges", part3e, ()), ("functions", part_fn, ()), ("controls", part5, ()), ("piece 7, 6C", pieceC, (7,)), ("piece 7, 6B 6D", piece, (7,)),
         ("reduction", part1, ()), ("constants", part4, ()), ("samples", part_A, ()), ("probe", probe_C, ()), ("covering", part_E, ()),
         ("statement", part7, ()), ("illustration", part7f, ())]+[("piece %d, %s" % (k, n), f, (k,)) for k in (6, 5, 4, 3) for n, f in (("6C", pieceC), ("6B 6D", piece))]
def run(i):
    LOG.clear(); t = time.time(); name, f, a = TASKS[i]
    try: f(*a)
    except Exception as e: report("task "+name, False, repr(e))
    return list(LOG), time.time()-t
if __name__ == "__main__":
    t0 = time.time(); allok = True; count = 0
    with ProcessPoolExecutor(max(2, min(8, os.cpu_count() or 2))) as ex:
        for i, (log, dt) in zip(range(len(TASKS)), ex.map(run, range(len(TASKS)))):
            allok &= len(log) > 0; print(f"-- {TASKS[i][0]} ({dt:.1f}s)")
            for name, ok, info in log: allok &= ok; count += 1; print(f"{'PASS' if ok else 'FAIL'}  {name}  {info}", flush=True)
    print(f"{'ALL' if allok else 'NOT ALL'} CHECKS PASSED ({count} checks, {time.time()-t0:.1f}s)"); sys.exit(0 if allok else 1)
