# The critical dimension of the Cheung–Hillman–Remmen planar amplitudes for 0 < λ ≤ 6 and for all large λ

**Abstract.** For the one-parameter planar amplitudes of Cheung, Hillman and Remmen we consider the critical dimension D_c(λ), the largest dimension up to which all partial-wave coefficients are nonnegative, and the explicit function F(λ) = 1 + 6λ + min_{M≥3}(M + 3(λ−1)²/M). We prove D_c(λ) = F(λ) for 0 < λ ≤ 6 and for all λ ≥ Λ, where Λ is a finite number that is shown to exist but is not computed. **The bounded interval 6 < λ < Λ is not settled.** The upper bound D_c(λ) ≤ F(λ) holds for every λ > 0, so what is open there is only whether all coefficients are nonnegative at D = F(λ). On that interval we prove D_c(λ) ≥ max(163/3, 3λ+5), and that the open question amounts to finitely many coefficient inequalities, with no explicit bound on their number.

## Definitions

Let λ > 0 be real. The planar amplitude of Cheung, Hillman and Remmen (arXiv:2408.03362, section "Planar Analogue") has massless external states and massive poles at s = μ_n = (n+λ−1)/λ, n = 1, 2, 3, …. Its residue at s = μ_n is, up to a positive constant,

R_n(t) = ((1+λ)/2 + λt)_{n−1} / ((1+3λ)/2)_{n−1}, where (a)_k = a(a+1)…(a+k−1), (a)_0 = 1.

Put t = −μ_n(1−x)/2 with x = cos θ. As a polynomial in x, R_n is a positive constant times ∏_{k=1}^{n−1}( x + (2k−n)/(n−1+λ) ).

For real D > 3 define c_{n,l}(D,λ) by

R_n = Σ_{l=0}^{n−1} c_{n,l}(D,λ) C_l^{((D−3)/2)}(x),

where C_l^{(α)} is the Gegenbauer polynomial with generating function (1−2xt+t²)^{−α}. By parity c_{n,l} = 0 when n−1−l is odd. The **critical dimension** is

D_c(λ) = sup { D > 3 : c_{n,l}(D′,λ) ≥ 0 for all n ≥ 1, all 0 ≤ l ≤ n−1 and all 3 < D′ ≤ D }.

Define

F(λ) = 1 + 6λ + min_{M ∈ ℤ, M ≥ 3} ( M + 3(λ−1)²/M ).

An integer M ≥ 3 attaining this minimum is called a *minimizer* for λ. There are one or two of them.

## Theorem 1 (the critical dimension outside a bounded interval)

There is a real number Λ ≥ 6 such that, for every λ in (0,6] ∪ [Λ,∞):

1. D_c(λ) = F(λ);
2. c_{n,l}(D,λ) > 0 for all 3 < D < F(λ), all n ≥ 1 and all 0 ≤ l ≤ n−1 with n−1−l even;
3. at D = F(λ) all coefficients are ≥ 0, and those with n−1−l even that vanish are exactly c_{M,M−3} with M a minimizer for λ, and, only for λ = 2 (where F(2) = 17), also c_{5,0};
4. c_{M,M−3}(D,λ) < 0 for every minimizer M and every D > F(λ).

*The extra zero.* c_{5,0}(17, λ=2) = 0 exactly, although n = 5 is not a minimizer (the minimizer is M = 3). So at λ = 2 strict positivity away from the minimizers is false, and the first item of Theorem 2 below does not extend to all n and all λ > 0: for λ₀ ≤ 2 every admissible C(λ₀) exceeds 5.

## Theorem 2 (positivity at D = F(λ), uniform in level, spin and λ)

For every real λ₀ > 1 there exists a real number C = C(λ₀), depending only on λ₀, such that for all real λ ≥ λ₀ and all integers n ≥ 1 with max(n, λ) ≥ C:

- c_{n,l}(F(λ),λ) > 0 for every l with 0 ≤ l ≤ n−1, n−1−l even and l ≠ n−3;
- if n ≥ 3, then c_{n,n−3}(F(λ),λ) ≥ 0, with equality if and only if n is a minimizer for λ.

In Theorem 1 one may take Λ = max(6, C(2)).

**Status of the constants.** C(λ₀) and Λ are only shown to exist. The proof is by contradiction along sequences and gives neither a numerical value nor a procedure for computing one.

## Bounds for every λ > 0

For every real λ > 0:

- if M is a minimizer for λ, then c_{M,M−3}(D,λ) < 0 for every D > F(λ); hence D_c(λ) ≤ F(λ);
- D_c(λ) ≥ 3λ+5, and D_c is nondecreasing on (0,∞).

Consequently, for each λ > 0, D_c(λ) = F(λ) if and only if c_{n,l}(F(λ),λ) ≥ 0 for all n ≥ 1 and 0 ≤ l ≤ n−1. On 6 < λ < Λ this nonnegativity at the single value D = F(λ) is the only open part.

## Theorem 3 (the open interval)

Let Λ = max(6, C(2)) and 6 < λ < Λ. Then

max( 163/3, 3λ+5 ) ≤ D_c(λ) ≤ F(λ),

and D_c(λ) = F(λ) if and only if c_{n,l}(F(λ),λ) ≥ 0 for all n < Λ and 0 ≤ l ≤ n−5. The set of λ in (6,Λ) with D_c(λ) ≠ F(λ) is a finite (possibly empty) union of intervals, where single points count as intervals. So the remaining range reduces to finitely many coefficient inequalities, with no explicit bound given on their number.

## Corollary 4 (consequences of the formula)

(a) For every λ > 0: D_c(λ) = (λ+2)² + 1 if and only if λ ≤ 3. In particular D_c(1) = 10 (open superstring) and D_c(3) = 26 (residues of the open bosonic string).

(b) For λ ≥ 1+√2 write F(λ) = (6+2√3)λ + 1 − 2√3 + ε(λ). Then

0 ≤ ε(λ) ≤ √(1+12(λ−1)²) − 2√3(λ−1) < 1/(4√3(λ−1)),

and ε(λ) = 0 if and only if √3(λ−1) is an integer. By Theorem 1 this describes D_c(λ) for λ in [1+√2, 6] ∪ [Λ,∞).

*Remark (the range 1 < λ < 1+√2).* At 3(λ−1)² = 6 the minimizer of M+3(λ−1)²/M over all integers M ≥ 1 changes from 2 to 3, so for 1 < λ < 1+√2 the constraint M ≥ 3 raises the minimum. There ε(λ) = (3−√3(λ−1))²/3, and the middle bound ε(λ) ≤ √(1+12(λ−1)²) − 2√3(λ−1) fails for every such λ.

For the weaker bound let t₋ < t₊ be the two roots of 4t(3−t)² = 3 in (0,√6); t₋ = 0.08847… and t₊ = 2.44629…. For λ > 1, the strict bound ε(λ) < 1/(4√3(λ−1)) fails exactly on the closed interval

1 + t₋/√3 ≤ λ ≤ 1 + t₊/√3,

that is, from 1.05108… to 2.41237…. Equality holds at the two end points, and ε(λ) is larger than the bound strictly between them. So for this weaker bound 1+√2 = 2.41421… is a sufficient threshold, not the sharp one, which is 1 + t₊/√3: the strict bound holds for every λ > 1 + t₊/√3 and fails at λ = 1 + t₊/√3. The end points are defined by the cubic; the decimals are truncated approximations.

## Proposition 5 (a one-saddle circle estimate fails at every fixed depth)

For n−1−l = 2L the sign of c_{n,l}(D,λ) is the sign of h_L = [v^L]H(v), where H(z²) = (z/sinh z)^n ₀F₁(;b;(n−1+λ)²z²/4) and b = l+(D−1)/2. For every fixed L ≥ 2 and C₀ > 0 there is λ₁ such that for all λ ≥ λ₁, with D = F(λ), n a minimizer for λ, l = n−1−2L, and every radius 0 < R ≤ C₀/√λ,

Re ∫_{|φ|≤π/2} H(Re^{iφ})e^{−iLφ}dφ < ∫_{π/2≤|φ|≤π} |H(Re^{iφ})|dφ.

For fixed L and large λ this includes, for suitable C₀ = C₀(L), the circle through the smallest positive saddle point of H(v)v^{−L}. Hence, for fixed L and C₀, bounding the real part of the integral of H(Re^{iφ})e^{−iLφ} over the left half-circle π/2 ≤ |φ| ≤ π from below by −∫_{π/2≤|φ|≤π} |H(Re^{iφ})|dφ does not prove h_L > 0 on any of these circles when λ ≥ λ₁, and settling finitely many depths L < L₀ separately cannot make this estimate sufficient for all L ≥ L₀ and all large λ, whatever L₀ is.

This estimate takes the absolute value inside the integral over the left half-circle. It gives no conclusion about the modulus of that integral or about other contours.
