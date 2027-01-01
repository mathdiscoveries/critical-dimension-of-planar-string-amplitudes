# Proof

**Notation.** δ = λ−1, α₀ = 3+√3, α = (D−3)/2, X = 3δ². For a triple (n,l,λ) with n−1−l = 2L ≥ 0 put

c = n = l+2L+1, κ = n−1+λ = c+δ, b = l+(D−1)/2, ν = b−1 = l+α.

We call L the depth. In Steps 2 to 4, D = F(λ). Limits are written with stars or hats.

**Plan and sources.**

- Step 1 turns the sign of c_{n,l} into the sign of a Taylor coefficient h_L, gives the upper bound D_c ≤ F for all λ > 0, and settles the ε-bound.
- Steps 2 to 4 prove Theorem 2 by contradiction: a sequence of counterexamples with max(n,λ) → ∞ has a subsequence in one of three regimes, and each is excluded. Case 1 (L ≪ max(c,λ)) contains the delicate region n ≈ √3λ, where two saddle points compete. Case 2 (L and b comparable to c) is a saddle-point estimate and needs Proposition D, that the positive real saddle dominates. Case 3 (b ≪ c) has its saddle point going to infinity.
- Step 5 proves the formula and the list of zeros for 0 < λ ≤ 6. The formula there is an earlier theorem ("Exact critical dimension of the Cheung–Hillman–Remmen planar amplitudes for 0 < λ ≤ 6"). Its proof is reproduced in full, with a small addition that yields strict positivity.
- Step 6 assembles Theorems 1 and 3 and Corollary 4. Step 7 proves Proposition 5.

Two parts are computer-assisted, and `verify.py` contains both: Proposition D for 0 < r ≤ 6 (interval arithmetic, Step 3) and the polynomial certificates of Step 5 (exact integers). The recurrence method in Step 5 is that of Chen and Yin (arXiv:2608.25183), who treat λ = 3; it is not used in Steps 2 to 4.

---

## Step 1. Reduction, depth one, upper bound

**Lemma 1.** For D > 3 and n−1−l = 2L ≥ 0, c_{n,l}(D,λ) is a positive multiple of h_L, where

H(z) = (z/sinh z)^c Φ_b(κz) = Σ_{p≥0} h_p z^{2p}, Φ_b(w) = ₀F₁(;b;w²/4) = Σ_r (w²/4)^r/((b)_r r!).

*Proof.* With N = n−1, λt = −κ(1−x)/2 gives (1+λ)/2+λt+j = (κx+2j+1−N)/2, so R_n is a positive multiple of ∏_{k=1}^{N}(κx+2k−N−1). For every y, ∏_{k=1}^N(y+2k−N−1) = N![z^N] e^{yz}(z/sinh z)^{N+1}: the right side is N! Res_{z=0} e^{yz} sinh^{−N−1}z dz, and w = e^{2z} turns it into N!·2^N Res_{w=1} w^{(y+N−1)/2}(w−1)^{−N−1}dw = N!·2^N binom((y+N−1)/2, N). Insert the Gegenbauer expansion of a plane wave,

e^{ax} = Σ_l a^l/(2^l(α)_l) Φ_{α+l+1}(a) C_l^{(α)}(x),

with a = κz, y = κx. The coefficient of C_l^{(α)} is N!κ^l/(2^l(α)_l)·[z^{N−l}](z/sinh z)^cΦ_b(κz). ∎

So h_0 = 1 and c_{n,n−1} > 0 always.

**Lemma 2.** h_1 = a := κ²/(4b) − c/6, and for all L ≥ 1 and every D

12ab = 3κ² − 2bc = c[ 4(L−1) + (c+3δ²/c) − (D−7−6δ) ]. (1)

*Proof.* log(z/sinh z) = −z²/6+… gives h_1. Insert b = c−2L−1+(D−1)/2 and κ = c+δ. ∎

For L = 1, c = n ≥ 3, (1) says that c_{n,n−3}(D,λ) has the sign of 7+6δ+n+3δ²/n − D. Since F(λ) = 7+6δ+min_{M≥3}(M+3δ²/M), this gives, for every λ > 0:

- c_{n,n−3}(F(λ),λ) ≥ 0 for n ≥ 3, with equality iff n is a minimizer;
- c_{M,M−3}(D,λ) < 0 for a minimizer M and D > F(λ); hence **D_c(λ) ≤ F(λ)**.

At D = F(λ) and L ≥ 2 we have c = n ≥ 5, so c+3δ²/c ≥ min_M(…) = F−7−6δ, and (1) gives

**a ≥ c(L−1)/(3b) > 0.** (2)

**Size of F.** Let λ ≥ 1+√2, i.e. δ ≥ √2, X ≥ 6. The map M ↦ M+X/M is convex and its increment from M to M+1 is 1−X/(M(M+1)). So a minimizer M ≥ 4 satisfies M(M−1) ≤ X ≤ M(M+1), and M = 3 is a minimizer only if X ≤ 12; as X ≥ 6 = 3·2, the same inequalities hold for M = 3. Thus |M²−X| ≤ M, so (M+X/M)² = (M−X/M)²+4X ≤ 1+4X, and

2√X ≤ min_{M≥3}(M+X/M) ≤ √(1+4X) < 2√X + 1/(4√X). (3)

The lower bound in (3) holds for every δ. Therefore α = (F−3)/2 = 2+3δ+½min_M(…) satisfies **α/λ → α₀ as λ → ∞**. On any range λ ≥ λ₀ > 1 there is K = K(λ₀) with α ≤ Kδ, and α > 2.

*The range of (3).* Let 0 < X < 6. Then M = 3 is the minimizer, and (3+X/3)²−(1+4X) = (X−6)(X−12)/9 > 0, so the middle inequality in (3) fails for every such X. The unrestricted integer minimum is smaller there: 2+X/2 < 3+X/3. With t = √X = √3|δ|, which is √3δ = √3(λ−1) when λ > 1, the difference between the minimum and 2√X is ε = (3−t)²/3, and for 0 < t < √6

ε − 1/(4t) = f(t)/(12t), f(t) = 4t(3−t)²−3. (3′)

The cubic f changes sign in (0.088, 0.089), in (2.446, 2.447) and in (3.465, 3.466), so it has exactly one root in each of these intervals and no others. Since 2.447² < 6 < 3.465², exactly two roots, t₋ < t₊, lie in (0,√6), and f is negative on (0,t₋), zero at t₋, positive on (t₋,t₊), zero at t₊ and negative on (t₊,√6) (check 7a). *For λ > 1 the strict bound ε < 1/(4t) therefore fails exactly on the closed interval t₋ ≤ t ≤ t₊, i.e. 1+t₋/√3 ≤ λ ≤ 1+t₊/√3: for t ≥ √6, i.e. λ ≥ 1+√2, the strict bound is (3), and for 0 < t < √6 its failure is f(t) ≥ 0 by (3′).* At the two end points ε equals 1/(4t), and strictly between them ε is larger. The end points are defined by the cubic; numerically t₋ = 0.08847…, t₊ = 2.44629…, and the corresponding λ are 1.05108… and 2.41237… (truncated decimals, check 7a′).

Two cautions. The third root 3.46522… of f is not a further point of failure: it is larger than √12 = 3.46410…, where M = 3 stops being a minimizer, so (3′) does not describe ε there. And 1+√2 = 2.41421… is a sufficient threshold for the bound 1/(4t), not the sharp one, which is 1+t₊/√3; for the middle bound in (3), 1+√2 is sharp among λ > 1, by the identity above.

**Lemma 3 (lowering D).** If c_{n,l}(D,λ) ≥ 0 for all l at some D > 3, the same holds at every 3 < D′ ≤ D. This follows from the classical connection formula C_J^{(ν')} = Σ_q (ν'−μ)_q(ν')_{J−q}(J−2q+μ)/(μ q!(μ+1)_{J−q}) C_{J−2q}^{(μ)} for ν' ≥ μ > 0, whose coefficients are nonnegative. If ν' > μ, they are all positive. So if in addition D′ < D, then c_{n,l}(D′,λ) > 0 for all l with n−1−l even, because it contains a positive multiple of c_{n,n−1}(D,λ) > 0. ∎

---

## Step 2. Analytic tools

**Contour form.** Since c−2L−1 = l,

h_L = (1/2πi)∮ 𝔉(z)dz, 𝔉(z) = z^l Φ_b(κz)/sinh^c z. (4)

Here 𝔉(−z) = (−1)^{l+c}𝔉(z) = −𝔉(z), and 𝔉 is real on (0,∞). Let P be a path from r > 0 to iY, 0 < Y < π, inside {Re z > 0, 0 < Im z < π} except for its end points, and let P̄ be its mirror image. The path from −iY to iY through r, together with its negative, is a closed curve around 0 that does not enclose ±iπ, ±2iπ, …. By oddness both halves contribute equally, so

h_L = (1/πi)∫_{−iY}^{iY}𝔉 dz = (2/π) Im ∫_P 𝔉 dz. (5)

**Bessel asymptotics.** Φ_b(w) = Γ(b)(w/2)^{−ν}I_ν(w), so z^lΦ_b(κz) = Γ(b)(2/κ)^ν z^{−α}I_ν(κz).

**Lemma 4.** Fix ϑ > 0. As ν+|w| → ∞ with ν ≥ 0, along any sequence with either ν → ∞ or ν bounded and |w| → ∞, uniformly in |arg w| ≤ π/2−ϑ,

I_ν(w) = (2π)^{−1/2}(ν²+w²)^{−1/4} exp( √(ν²+w²)+ν log( w/(ν+√(ν²+w²)) ) )·(1+o(1)).

*Proof.* For ν → ∞ this is the leading term of Olver's uniform expansion (DLMF 10.41.3, valid uniformly in the sector |arg| ≤ π/2−ϑ by §10.41(iii)). For ν in a compact subset of [0,∞), Poisson's integral gives I_ν(w) = (w/2)^ν e^w/(√π Γ(ν+½)) ∫_0^2 e^{−wu}(u(2−u))^{ν−1/2}du, and Re w ≥ |w| sin ϑ. Watson's lemma, uniform for ν in a compact set, gives I_ν(w) = (2πw)^{−1/2}e^w(1+O(1/|w|)). The displayed exponent is w+O(1/|w|) in this case. ∎

Consequently, with a constant A > 0 independent of z,

𝔉(z) = A (ν²+κ²z²)^{−1/4}e^{S(z)}(1+o(1)),
S(z) = √(ν²+κ²z²)+ν log(κz/(ν+√(ν²+κ²z²))) − α log z − c log sinh z, (6)

in {|arg z| ≤ π/2−ϑ, |Im z| < π, |z| ≥ ϑ}. All functions are analytic in {Re z > 0, |Im z| < π} and real on (0,∞); √ has positive real part. Differentiating,

S′(z) = √(κ²+ν²/z²) − α/z − c coth z. (7)

**Lemma 5.** For fixed y the function x ↦ |Φ_b(κ(x+iy))| is nondecreasing on x ≥ 0.

*Proof.* Φ_b(κz) = ∏_k(1+κ²z²/j_{ν,k}²) with real j_{ν,k}. With q = κ²/j² and X = x², |1+q(x+iy)²|² = (1+q(X−y²))²+4q²Xy² has X-derivative 2q(1+q(X+y²)) > 0. ∎

---

## Step 3. Proposition D (dominance of the real saddle)

For μ ≥ 0 and r > 0 put K = 1+μ, 𝒜 = r coth r, T = 𝒜+α₀μ, B² = T²−K²r², and assume B² > 0, B > 0 and **B ≥ α₀μ**. Define on {Re z > 0, |Im z| < π}

E(z) = √(B²+K²z²)+B log(Kz/(B+√(B²+K²z²))) − α₀μ log z − log sinh z.

Re E extends continuously to iy, 0 < y < π (as B > 0, B+√ ≠ 0 there). Also E′(z) = √(K²+B²/z²) − α₀μ/z − coth z, and E′(r) = 0 by the choice of B.

**Proposition D.** There is a piecewise smooth path P from r to some iY, 0 < Y < π, inside {Re z > 0, 0 < Im z < π} except for its end points, leaving r vertically, with Re E(z) < E(r) for all z ∈ P, z ≠ r. Moreover E″(r) > 0.

Write Δ(z) = E(r) − Re E(z). There are three ranges of r.

### 3.1. 0 < r ≤ 9/5: the arc z = re^{iθ}, 0 ≤ θ ≤ π/2 (interval arithmetic)

Put R = r², v = z² = Re^{iφ}, φ = 2θ, C = cos φ. On |z| = r, dRe E/dφ = −½ Im(√(B²+K²v) − z coth z). Let first 0 ≤ φ < π, i.e. −1 < C ≤ 1, and p₀ = Re√(B²+K²v). Then p₀ > 0, because B²+K²v is positive for φ = 0 and not real for 0 < φ < π. So Im√(B²+K²v) = K²R sin φ/(2p₀). With z coth z = 1+2Σ_k v/(v+π²k²), Im(z coth z) = 2R sin φ Σ_k π²k²/|v+π²k²|². Hence, for −1 < C ≤ 1,

Δ = R∫_C^1 Y(C′)dC′, Y(C) = K²/(4p₀) − Σ_{k≥1} 1/(x_k+2RC), x_k = π²k²+R²/(π²k²), (8)

dY/dC = R[ 2Σ_k(x_k+2RC)^{−2} − K⁴(1+B²/|B²+K²v|)/(16p₀³) ]. (9)

*The end point C = −1.* There B²+K²v = B²−K²R, so p₀ = 0 if B² ≤ K²R (for example μ = 0, r = 1, where B² = 1/sinh²1 < 1), and (8) and (9) have no meaning at C = −1. They are therefore used for C > −1 only, and "Y > 0" or "dY/dC > 0" on a set of values C always means: at its points with C > −1. The value of Δ at C = −1 is reached by continuity: Re E is continuous up to z = ir, so Δ(−1) = lim_{C→−1+}Δ(C). If Y ≥ −m on (−1,C′] with m ≥ 0, letting C → −1 in Δ(C) = Δ(C′)+R∫_C^{C′}Y gives Δ(−1) ≥ Δ(C′)−Rm(C′+1); if Y > 0 on (−1,C′], then Δ increases as C decreases to −1, and Δ(−1) > Δ(C′).

For |v| < min(π², B²/K²) also Δ = Σ_j c_jR^j(1−cos jφ), where

j c_j = ½ binom(½,j) K^{2j}B^{1−2j} + (−1)^j ζ(2j)/π^{2j}, c_1 = [ (1−√3μ)² + 4Σ_{j≥2} j c_jR^j ]/(12B−4R). (10)

The formula for c_1 holds because Σ_j jc_jR^j = ½(√(B²+K²r²)−B−r coth r+1) = ½(1+α₀μ−B), while 12Bc_1 = 3K²−2B and 3(1+μ)²−2B = (1−√3μ)²+2(1+α₀μ−B). It keeps the square explicit, which matters near μ = 1/√3, R = 0, where Δ degenerates.

**The check.** `verify.py` part 2 covers all (s,r) ∈ [0,1]×[0,9/5], s = 1/(1+μ), by boxes. All quantities are divided by K, so s = 0 causes no singularity. On every box meeting the hypothesis B ≥ α₀μ it certifies one of the following, on a grid 1 = C_0 > C_1 > … > −1:

- (a) Y > 0 on (−1,1];
- (b) for some k, Y > 0 on [C_k,1] and dY/dC > 0 on [−1,C_k], and Δ > 0 at C = −1;
- (c) every cell [C_{k+1},C_k] has one of: Y > 0 on [C_{k+1},1]; or dY/dC > 0 on the cell and Δ > 0 at its end points (C = 1 excepted); or Δ(C_k)/(KR)+min(0, min_cell Y/K)·(C_k−C_{k+1}) > 0.

Each implies Δ > 0 for all C ∈ [−1,1) when R > 0. In (a), Δ > 0 for −1 < C < 1 by (8), and Δ(−1) > Δ(0) > 0 by the limit above. The first and third tests in (c) include C = −1 in the same way: the first by strict increase of Δ as C decreases, the third by the limit with m = −min(0, inf_cell Y). Where dY/dC > 0 on (−1,C′], Δ is concave there and, being continuous, concave on [−1,C′]; so the second test, and (b), use the certified sign of Δ at C = −1 itself. In general, where dY/dC > 0, Δ is concave in C, so on an interval it exceeds the smaller of its end values in the interior; if one end is C = 1, where Δ = 0, and Δ > 0 at the other end, then Δ > 0 on the interval except at C = 1. Also Y(1) > 0: this is immediate if Y > 0 near 1, and in the concave situation the slope of Δ at C = 1, which is −RY(1) by (8), is negative, since Δ(1) = 0 and Δ > 0 at the other end of the interval. Since Δ = RY(1)(1−cos 2θ)+O(θ⁴) and Δ = ½E″(r)r²θ²+O(θ³), E″(r) = 4Y(1) > 0. In (b), the value at C = −1 is bounded below after division by R³, through Δ/(2R) = c_1+c_3R²+c_5R⁴+… and (10), so boxes touching R = 0 are covered. Here Y = r ≤ 9/5 < π is the height of the end point.

All bounds in (s,r) are pointwise: for a fixed (s,r) in the box satisfying the hypothesis, the enclosures of B², Y, dY/dC and Δ are valid, and the integration is over C only, at that fixed (s,r). So the program may use B² ≥ (α₀μ)² to shorten the enclosure of B² on a box that meets B < α₀μ. No derivative in s or r is used in part 2.

*One-sided tests.* All tests in (a), (b), (c) are of the form "the lower end of an enclosure is positive". Near C = −1 the enclosure of p₀ may reach 0. Then 1/p₀ gets the upper end +∞, which is a correct bound for every C > −1. For Y this affects only the upper end, which no test uses; the lower end K²/(4 sup p₀)−Σ stays finite and valid. For dY/dC the lower end becomes −∞ and the test dY/dC > 0 fails, as it should. A value of Δ at a grid point is computed from (10) and only accepted where the enclosure of K²R/B² is below 1; otherwise its lower bound is −∞.

### 3.2. 9/5 ≤ r ≤ 6: the half-ellipse z = r cos θ+2i sin θ, 0 ≤ θ ≤ π/2 (interval arithmetic)

The hypothesis B ≥ α₀μ is equivalent to

μ( μ+2−2α₀ coth r/r ) ≤ 1/sinh²r. (11)

The bracket increases and the right side decreases with r, so (11) fails for μ ≥ 3.7 if r ≥ 9/5 and for μ ≥ 0.4 if r ≥ 4 (check 3e). On the rest, `verify.py` certifies:

- (3a, 3b) for 9/5 ≤ r ≤ 4, μ ≤ 1/5, and for 4 ≤ r ≤ 6, μ ≤ 2/5: −(d/dθ)Re E(z(θ)) > 0, after division by sin θ, on [0,π/2]. Hence Δ > 0 for θ > 0;
- (3c) for 9/5 ≤ r ≤ 4, 1/5 ≤ μ ≤ 3.7: the same for 0 ≤ θ ≤ 1/2;
- (3d) for 9/5 ≤ r ≤ 4, 1/5 ≤ μ ≤ 3.7: Δ > 0 directly for 1/2 ≤ θ ≤ π/2.

*The boxes cover these ranges exactly.* A decimal such as 1.8 or 0.2 is not a binary number, and the nearest doubles exceed 9/5 and 1/5 by 2^{−54}·(4/5) and 2^{−54}·(1/5). So the grids of (3a), (3c), (3d) begin in r at the next smaller double 1.8−2^{−52}, which is less than 9/5, and those of (3c), (3d) begin in μ at the next smaller double 0.2−2^{−55}, which is less than 1/5. The grid of (3a) and (3b) in μ contains the double nearest to 1/5 and that of (3b) ends at the double nearest to 2/5; both exceed the rational number, as does the double nearest to 3.7, where (3c) and (3d) end. The numbers 4, 6, 0 and 1/2 are doubles, and the last θ-boxes end at a double between π/2 and π/2+2·10⁻¹². Neighbouring boxes share their common face, and bisection keeps this. Before it starts, the program compares the end points of every grid with 9/5, 1/5, 2/5, 37/10, 1/2, 4, 6 and a rational upper bound of π/2 in exact rational arithmetic, and it fails if a range is not contained in the union of the boxes. The circles of 3.1 are covered up to the double nearest to 1.8, which exceeds 9/5. At points with θ > π/2 in the last boxes nothing is claimed.

**Box types.** A point (μ,r,θ) is *feasible* if B² ≥ (α₀μ)², i.e. W(μ,r) ≥ 0, where

W = B²−α₀²μ² = r²/sinh²r + 2μ(α₀r coth r−r²) − μ²r².

Only feasible points matter. From an interval enclosure of W, computed from this formula, the program sorts each box Q = [μ]×[r]×[θ]:

- *infeasible*: W < 0 on all of Q. Nothing has to be proved and the box is dropped;
- *interior*: W > 0 on all of Q, so every point of Q is feasible;
- *straddling*: everything else. Such a box may contain feasible and infeasible points.

**Bounds used.**

- *Pointwise bound, on straddling and interior boxes.* The program evaluates a formula for the quantity in question (Δ, or the quotient above) in interval arithmetic, with the enclosure of B² cut off below at (α₀μ)². At a feasible point of Q the true B² lies in this shortened enclosure, so the true value of the quantity lies in the computed interval. If the lower end is positive, the inequality holds at every feasible point of Q. Nothing is claimed at infeasible points, and no two points of Q are compared.
- *Mean-value bound, on interior boxes only, and only in (3d).* Let m be the midpoint of Q and h_μ, h_r, h_θ its half-widths. On an interior box B² > (α₀μ)² > 0 everywhere, so B is smooth and positive there, and Δ is C¹ on Q∩{θ ≤ π/2} (its derivatives extend continuously to Re z = 0). The segment from m to any point q of Q with θ ≤ π/2 stays in Q, which is convex, so

  Δ(q) ≥ Δ(m) − h_μ sup_Q|∂_μΔ| − h_r sup_Q|∂_rΔ| − h_θ sup_Q|∂_θΔ|.

  Here Δ(m) and the derivatives are enclosed with the full enclosure of B², without the cut-off, and its lower end must be positive. With Π = √(B²+K²z²),

  ∂Δ/∂B = log( r|B+Π| / ((B+T)|z|) ), ∂_μΔ = (∂B/∂μ)(∂Δ/∂B) + (T−Re Π)/K + α₀log(|z|/r), ∂_rΔ = (∂B/∂r)(∂Δ/∂B) − cos θ·Re E′(z), ∂_θΔ = r sin θ Re E′(z)+2cos θ Im E′(z),

  where ∂B/∂μ = (α₀T−Kr²)/B and ∂B/∂r = (T(coth r−r/sinh²r)−K²r)/B. (At z = r we have Π = T and E′(r) = 0.)

A box that is not certified is bisected. A straddling box is therefore either certified by the pointwise bound or subdivided; the mean-value bound is never applied to it. The program fails if the mean-value bound is requested on a box that is not interior, if a midpoint is infeasible or has θ ≥ π/2, or if one of the intervals listed next has, on an interior box, its lower end above its upper end (check 3f). The list is: r coth r, r²/sinh²r, B², α₀μ, K, K², cos θ, sin θ, x, y, x², y², |z|², 1/|z|², the real and imaginary parts of Π, the real part and the imaginary part divided by y of √(K²+B²/z²), e^{−2x}, cos 2y, |1−e^{−2z}|² and Im E′/y, on every box; in the slope tests (3a) to (3c) also the refined enclosure of Re√(K²+B²/z²), its difference from K, Re E′(z) and the final quotient; in the pointwise bound for Δ also B, log|sinh z|−log sinh r−x+r and the final value of Δ; in the mean-value bound also B, ∂Δ/∂B and the three derivatives.

This list suffices to detect an inversion. The other intermediate results are not inspected, and need not be: sums, products, squares, reciprocals, roots and the elementary functions send ordered intervals to ordered intervals, so only two operations can create an inverted one, the intersection of two enclosures and the cut-off of B² at (α₀μ)², and every result of these two that enters a certified bound is in the list or is intersected with a listed one, which is then inverted too. One intersection is neither inspected nor used: in (3a) to (3c) the real part of √(K²+B²/z²) is enclosed a second time through a complex square root, which also returns an enclosure of the imaginary part, and this second output is discarded. Check 3f is a test of the program, not a step of the proof: at a feasible point every enclosure contains the true value, whether or not it is inspected. For a bound to count, all listed intervals of its box, both ends of the final one included, must also be finite and ordered; otherwise the box is "not certified". An infinite end elsewhere is a correct bound, and an undefined result (NaN) makes every later comparison false. The reference run gives

| check | infeasible | interior | of these by mean value | straddling | of these by mean value |
|---|---|---|---|---|---|
| 3a | 0 | 296316 | 0 | 0 | 0 |
| 3b | 7178 | 61546 | 0 | 19485 | 0 |
| 3c | 6902 | 1008304 | 0 | 12015 | 0 |
| 3d | 327597 | 418989 | 244773 | 1009110 | 0 |

These are counts of the final boxes, which cover the region. In (3a) to (3c) the θ-integration is at fixed (μ,r), so pointwise bounds suffice there too. Proposition D uses only the signs certified here. No numerical margin from these checks enters Case 2 of Step 4 or any theorem.

**Formulas.** Here −(d/dθ)Re E = r sin θ Re E′(z)+2cos θ Im E′(z). The quotient by sin θ is evaluated without singularity from Im√(K²+B²/z²) = −B²p₀y/(|z|²(p₀²+K²y²)), where z = x+iy, and Im(−coth z) = sin 2y/(cosh 2x−cos 2y). Terms that cancel as μ and e^{−2r} become small are combined algebraically, for example 1−Re coth z = 2e^{−2x}(e^{−2x}−cos 2y)/(1−2e^{−2x}cos 2y+e^{−4x}). At θ = 0 the certified quotient equals 4E″(r): Re E′(z(θ)) = O(θ²) and Im E′(z(θ)) = 2θE″(r)+O(θ²), so the quotient tends to 4E″(r). Hence E″(r) > 0.

**Rounding.** The enclosures rest on one assumption about the machine: +, −, ×, ÷ and √ on doubles are the IEEE 754 operations, rounded to nearest. Put u = 2^{−53} and ε = 1.6·10^{−15} > 14u. The exponential, logarithmic and trigonometric functions of a numerical library are not used in any certified bound; they are built from the five operations as follows.

*Outward step.* Each operation on intervals computes candidates a, b for the two ends and returns a−(ε|a|+10^{−300}), b+(ε|b|+10^{−300}). Evaluating this costs at most three roundings, i.e. less than 3u|a|+10^{−301}, so each end is moved outward by more than 11u|a|+½·10^{−300}. This covers every candidate whose error is at most 10u|a|+10^{−301}. A single one of the five operations has error at most 1.01u|a|+2^{−1075}, and every interval sum, product, square, reciprocal and root is formed from one such operation per end. Minima, maxima, sign changes and multiplication by powers of 2 are exact.

*Tables.* The numbers e^{j/32} (−416 ≤ j ≤ 224), cos(j/32), sin(j/32) (0 ≤ j ≤ 144) and log(j/64) (32 ≤ j ≤ 64) are computed as partial sums of their Taylor series, the last as 2 artanh((j−64)/(j+64)), in exact rational arithmetic, with remainders at most 10^{−30} times the modulus of the value, and are then rounded to the nearest double. Exactly two of these numbers are 0, namely sin 0 and log 1; every term of their series vanishes, and their table entries are exactly 0. So a table entry for a number other than 0 has relative error at most 1.01u, and every table entry has absolute error at most 0.51u if the value has modulus at most 1.

*e^t for −13 ≤ t ≤ 7.* Let j be the integer nearest to 32t and x = t−j/32, so |x| ≤ 1/64. The subtraction is exact: this is clear if j = 0, and otherwise |x| ≤ 1/64 ≤ |t| and x is a multiple of the last binary place of t. The polynomial 1+x(1+(x/2)(1+(x/3)(1+(x/4)(1+(x/5)(1+x/6))))) differs from e^x by at most 1.01·|x|⁷/7!, which is less than 0.5u; at x = 0, that is, when t is one of the numbers j/32, the difference and this bound are both 0. If a bracket carries the error e, the next one carries at most (e+2.2u)/64+1.02u; so all brackets have errors below 1.1u, and the polynomial, which is at least 0.98, has relative error below 1.7u. With the table entry and the last product, the relative error of e^t is below 5u.

*cos t and sin t for 0 ≤ t ≤ 4.5.* With j and x as before, cos x = 1−(y/2)(1−(y/12)(1−y/30)) and sin x = x(1−(y/6)(1−(y/20)(1−y/42))), y = x² ≤ 2^{−12}, up to 10^{−19}. The computed values have errors below 1.1u and 0.1u. In cos t = cos(j/32)cos x−sin(j/32)sin x and sin t = sin(j/32)cos x+cos(j/32)sin x the first product has error below 2.2u, the second below 0.2u, and the last rounding adds at most 1.01u. So the absolute error is below 6u < 10^{−15}, and the program moves the ends by 10^{−15} before the outward step.

*log t for t > 0.* Write t = 2^k m with ½ ≤ m < 1 (exact), let j be the integer nearest to 64m, c = j/64 and z = (m−c)/(m+c). The difference m−c is exact, because c/2 ≤ m ≤ 2c, and |z| ≤ 1/127. Then log t = k log 2+log c+2z(1+z²/3+z⁴/5+z⁶/7), up to 3·10^{−20}. The last term is at most 0.016 and has error below 0.1u; the first two have errors at most 1.5u|k| and at most 0.6u, where the first error is exactly 0 if k = 0 and the second is exactly 0 if c = 1, and the two additions add at most 1.4u(|k|+1)+0.1u. So the absolute error is below 5u(1+|k|) < 10^{−15}(1+|k|), and the ends are moved by this amount before the outward step.

*Other functions.* r coth r = r(1+e^{−2r})/(1−e^{−2r}) and r²/sinh²r = 4r²e^{−2r}/(1−e^{−2r})² are evaluated in interval arithmetic at the two ends of [r]; the first increases and the second decreases. For r ≤ 1/16, r coth r lies between 1+r²/3−r⁴/45+2r⁶/945−r⁸/4725 and the same sum without the last term, because its series alternates with decreasing terms. The function sin w/w, which decreases on [0,4.49], is evaluated at the two ends of its argument, for w ≤ 1/64 from 1−w²/6+w⁴/120 and this minus w⁶/5040.

*Constants.* π is enclosed by rational numbers from π = 16 arctan(1/5)−4 arctan(1/239). The numbers ½binom(½,j), and ζ(2j)/π^{2j} = 2^{2j−1}|B_{2j}|/(2j)! with Bernoulli numbers B_{2j}, are exact rational numbers, as are the values of (1−cos jφ)/(1−C) at the grid points C, which are polynomials in C. Each is rounded outward.

*Remainders of the series in 3.1.* Here R ≤ 3.25.

- In (8) and (9) the terms k ≤ 4 are summed. For k ≥ 5 put q = π²k² > 246 and d = 2RC+R²/q, so |d| ≤ 2.02R and |d|/q < 0.027. Then 1/(q+d) = 1/q−2RC/q²+e with e = −R²/q³+d²/(q²(q+d)), so |e| ≤ 6R²/q³, and 0.9 ≤ q²/(q+d)² ≤ 1.1. The sums of q^{−1}, q^{−2}, q^{−3} over k ≥ 5 are 1/6, 1/90, 1/945 minus the first four terms.
- In (10) the terms j ≤ 36 are summed. Since |binom(½,j)| decreases and is below 1/500 for j = 37, and ζ(2j)/π^{2j} < 1.1/9.8^j, for ϱ₁ = K²R/B² < 1 and m ≤ 3

  Σ_{j≥37}|j c_j|R^{j−m}/K ≤ (B/K)R^{−m}ϱ₁^{37}/(1000(1−ϱ₁)) + 1.2 R^{−m}(R/9.8)^{37}/(1−R/9.8).

  Both terms increase with R and ϱ₁ once R^{−m} is cancelled, so they are evaluated in interval arithmetic at the upper ends. If the upper end of ϱ₁ is not below 1, the bound is +∞.

The final steps are interval operations as well: in (c) the sum Δ(C_k)/(KR)+min(0,·)(C_k−C_{k+1}), and in the mean-value bound the products and the subtraction, with half-widths h replaced by upper bounds of the distances from the computed midpoint, itself a point of the box, to the two ends. So every inequality certified in parts 2 and 3 holds for real numbers under the stated assumption. Check 3e and the constants of check 4 are evaluated in the same arithmetic and compared with the stated decimals exactly.

### 3.3. r ≥ 6: the segment from r to r+iπ/2, then the segment to iπ/2 (by hand)

Let 𝒮 = sinh²r. By (11) with 2−2α₀coth 6/6 > 0.42, 0 ≤ μ ≤ 6·10⁻⁵ (check 4). Moreover B² = r²/𝒮+2μ(α₀r coth r−r²)+μ²(α₀²−r²) ≤ r²/𝒮, because α₀ coth r < r.

*Vertical segment, z = r+iy, 0 < y ≤ π/2.* dRe E/dy = −Im E′. As Re(1/z²) ≥ 0, Re√(K²+B²/z²) ≥ K, so |Im√(K²+B²/z²)| ≤ B²ry/(K|z|⁴). Integrating Im E′,

Δ ≥ ½log(1+sin²y/𝒮)+(α₀μ/2)log(1+y²/r²) − B²y²/(2Kr(r²+y²)).

Use ½log(1+u) ≥ u/(2(1+u)), sin y ≥ 2y/π, and B² ≤ r²/𝒮. The first and third terms add up to at least (y²/2𝒮)[(4/π²)tanh²r−1/r] > 0. So Δ > 0, and Δ ≥ const·y² gives E″(r) > 0.

*Horizontal segment, z = x+iπ/2, 0 ≤ x ≤ r.* Here dRe E/dx = Re√(K²+B²/z²) − α₀μx/|z|² − tanh x. For x ≥ π/2 the root has real part ≥ K. For x < π/2, Re(B²/z²) ≥ −4B²/π², so the real part is ≥ K−4B²/(π²K). Integrate from x to r and add the vertical bound at y = π/2. The two logarithms with factor α₀μ combine, and

Δ ≥ (positive) + μG(x) + [log(1+e^{−2x})−log(1+e^{−2r})] − (2/π)B²·1_{x<π/2},
G(x) = r−x−α₀log(r/|z|), |z|² = x²+π²/4.

G increases with r for r > α₀. For fixed r, ∂_xG = −1+α₀x/|z|² is negative on [0,x₀), positive on (x₀,x₁), and negative beyond, with x₀ ≈ 0.597 and x₁ ≈ 4.14. At r = 6, G(3) > 0.28 and G(6) > 0, and G(r) = (α₀/2)log(1+π²/(4r²)) > 0. So G > 0 on [3,r] for every r ≥ 6, and G ≥ G|_{r=6}(x₀) > −0.7 everywhere.

- If x ≥ π/2 and G(x) ≥ 0, then Δ > 0.
- If x ≥ π/2 and G(x) < 0, then x < 3 and the bracket is ≥ 0.0024 > 0.7·6·10⁻⁵.
- If x < π/2, the bracket is ≥ 0.042, while (2/π)B² ≤ (2/π)·36/sinh²6 < 6·10⁻⁴ and |μG| < 10⁻⁴ when G < 0.

So Δ > 0. (All constants: check 4.) ∎

---

## Step 4. Proof of Theorem 2

Let λ₀ > 1. By Step 1 only L ≥ 2 has to be considered. Suppose Theorem 2 fails for λ₀. Then there are (n_i,l_i,λ_i) with λ_i ≥ λ₀, L_i ≥ 2, m_i := max(c_i,λ_i) → ∞ and **h_{L_i} ≤ 0** at D = F(λ_i). We drop the index i and pass to subsequences freely. Then one of the following holds.

- **Case 1:** L/m → 0.
- **Case 2:** L/m has a positive limit. As c > 2L, c/m is bounded below, so c → ∞, λ/c → μ* ∈ [0,∞) and L/c → β* ∈ (0,½]. Also α/c → α₀μ* (if λ is bounded both sides are 0), and ν/c → B* := 1−2β*+α₀μ*. Case 2 is B* > 0.
- **Case 3:** as in Case 2 but B* = 0. Then μ* = 0 and β* = ½, i.e. λ/c → 0 and l/c → 0.

### Case 1: L/m → 0

Let c/m → ĉ and λ/m → λ̂, so max(ĉ,λ̂) = 1. Then κ/m → k̂ = ĉ+λ̂ and b/m → b̂ = ĉ+α₀λ̂ ≥ 1 (if λ is bounded then λ̂ = 0 and b̂ = ĉ = 1). Work in v = z² and write log H = Σ_{j≥1}c_jv^j, with

j c_j = (−1)^{j−1}[ Σ_k(κ/j_{ν,k})^{2j} − cζ(2j)/π^{2j} ].

As j_{ν,1} > ν and κ/ν → k̂/b̂ ≤ 1, eventually κ²/j_{ν,1}² ≤ 2. With Σ_k j_{ν,k}^{−2} = 1/(4b) this gives |c_j| ≤ C₁m2^j for all j. From now on |v| ≤ 1/4, and C₁, C₂, … are constants independent of i. By the Rayleigh sums Σ_kj^{−4} = 1/(16b²(b+1)) and Σ_kj^{−6} = 1/(32b³(b+1)(b+2)), c_j/m → γ_j with

γ_1 = k̂²/(4b̂)−ĉ/6 = (ĉ−√3λ̂)²/(12b̂), γ_2 = ½(ĉ/90−k̂⁴/(16b̂³)), γ_3 = ⅓(k̂⁶/(32b̂⁵)−ĉ/945).

Here c_1 = a. If γ_1 = 0, then ĉ = √3λ̂, c/(3b) → g := (2−√3)/3, and

γ_2 = λ̂(1/24−√3/45) > 0, γ_3 = λ̂(−1/27+241√3/11340) < 0, **ϱ := |γ_3|/(2gγ_2) ≈ 0.4003, 0.40027 < ϱ < 0.40028, so ϱ < ½** (12)

(exact arithmetic in ℚ(√3), check 1c). By (2), when γ_1 = 0, a ≥ (g−o(1))(L−1).

**Case 1a: L bounded.** Pass to constant L ≥ 2.

If γ_1 > 0, then h_L is a^L/L! plus finitely many monomials ∏c_{j_s} with Σj_s = L and fewer than L factors. These are O(m^{L−1}), while a^L/L! is of order m^L. So h_L > 0, a contradiction.

If γ_1 = 0, then a = o(m), a > 0 and c_2 ≥ C₂m > 0. Let w_q = [v^q]exp(av+c_2v²) = Σ_{i+2k=q}a^ic_2^k/(i!k!) > 0 and e_j = [v^j]exp(Σ_{i≥3}c_iv^i), so h_L = Σ_je_jw_{L−j}, e_0 = 1, e_1 = e_2 = 0, e_3 = c_3, |e_j| ≤ C₃m^{⌊j/3⌋}. From q w_q = aw_{q−1}+2c_2w_{q−2} we get w_{q−2} ≤ (C₄/m)w_q.

- Even j ≥ 4: |e_j|w_{L−j} ≤ C₅m^{⌊j/3⌋−j/2}w_L = o(w_L).
- Odd j ≥ 5: |e_j|w_{L−j} ≤ C₅m^{⌊j/3⌋−(j−3)/2}w_{L−3} ≤ C₅w_{L−3} = o(m w_{L−3}).
- j = 3 (only if L ≥ 3): compare |c_3|w_{L−3} = (|γ_3|+o(1))m w_{L−3} with w_L termwise. Let t = a^ic_2^k/(i!k!) be a term of w_{L−3}, i+2k = L−3.
  - If i ≥ 1, the term a^{i−1}c_2^{k+2}/((i−1)!(k+2)!) of w_L equals t·c_2²i/(a(k+1)(k+2)). This is at least t·C₆m²/a, and m²/a ≫ m. So the sum of all m·t with i ≥ 1 is o(w_L).
  - If i = 0, then k = (L−3)/2 and the term a c_2^{k+1}/(k+1)! of w_L equals t·2ac_2/(L−1) ≥ t·(2gγ_2−o(1))m. By (12), |γ_3|m t ≤ (ϱ+o(1)) times this term.

Altogether h_L ≥ (1−ϱ−o(1))w_L > 0, a contradiction.

**Case 1b: L → ∞.** Let s(R) = Σ_jjc_jR^j. For small fixed R₁, s(R₁) ≥ C₇mR₁² (from γ_1 > 0, or γ_1 = 0 < γ_2 and a > 0), and L/m → 0. So the smallest positive root R of s(R) = L exists and R → 0. We integrate over |v| = R:

h_L = (R^{−L}/2π)∫_{−π}^{π}H(Re^{iφ})e^{−iLφ}dφ, φ = x/√L.

*(i) γ_1 > 0.* Then aR = L(1+o(1)) and mR² = o(L). On |φ| ≤ π,

log|H(Re^{iφ})|−log H(R) = −Σc_jR^j(1−cos jφ) ≤ −(2/π²)aRφ²+C₈mR²φ² ≤ −Lφ²/8 = −x²/8

eventually. For fixed x, log H(Re^{iφ})−log H(R)−iLφ = Σc_jR^j(e^{ijφ}−1−ijφ) → −x²/2. By dominated convergence 2π√L R^Lh_L/H(R) → √(2π) > 0, a contradiction.

*(ii) γ_1 = 0.* Then a > 0, a = o(m). Since aR+2c_2R²+O(mR³) = L and R → 0,

aR+2c_2R² = L(1+o(1)), mR² ≤ C₉L, mR³ = o(L), R² ≤ (1+o(1))L/(2c_2).

Split log H = ℰ+𝒪 into its even and odd parts in v: ℰ = c_2v²+c_4v⁴+…, 𝒪 = av+c_3v³+…. By (2) and (12), |c_3|R² ≤ (|γ_3|/(2γ_2)+o(1))L ≤ (ϱ+o(1))a. Also mR⁴ = o(L) = o(a). So on |v| = R

𝒪(v) = av+c_3v³+o(aR), |c_3|R³ ≤ (ϱ+o(1))aR, (13)

and ½aR ≤ 𝒪(R) ≤ 2aR, |𝒪(v)| ≤ 4𝒪(R), R|𝒪′(v)| ≤ C₁₀aR eventually. Only one parity in v contributes to h_L. Put 𝒯 = cosh for even L and 𝒯 = sinh for odd L. Then

h_L = (R^{−L}/π)∫_{−π/2}^{π/2}e^{ℰ(v)}𝒯(𝒪(v))e^{−iLφ}dφ, v = Re^{iφ}. (14)

*Domination.* For |φ| ≤ π/2, 1−cos 2φ ≥ 8φ²/π² and 1−cos φ ≥ 4φ²/π². So

- Re ℰ(v)−ℰ(R) ≤ −(8/π²)c_2R²φ²+o(L)φ²;
- Re 𝒪(v)−𝒪(R) ≤ −(4/π²)aRφ²+o(L)φ², because |c_3|R³(1−cos 3φ) = O(mR³φ²);
- −Re 𝒪(v)−𝒪(R) = −aR(1+cos φ)−c_3R³(1+cos 3φ)+o(aR) ≤ −(1−2ϱ−o(1))aR ≤ −aR/10 ≤ −aRφ²/25.

Since aR+2c_2R² ~ L, in all cases Re ℰ(v)+|Re 𝒪(v)|−ℰ(R)−𝒪(R) ≤ −Lφ²/40 eventually. Moreover |sinh w| ≤ min(1,|w|)e^{|Re w|} and |cosh w| ≤ e^{|Re w|}, while sinh q ≥ C₁₁min(1,q)e^q and cosh q ≥ ½e^q for q > 0. With |𝒪(v)| ≤ 4𝒪(R) we get

|e^{ℰ(v)}𝒯(𝒪(v))| ≤ C₁₂e^{ℰ(R)}𝒯(𝒪(R))e^{−x²/40}.

*Pointwise limit.* Pass to a subsequence with 𝒪(R) → ω ∈ [0,∞] and aR/L → τ ∈ [0,1], so 2c_2R²/L → 1−τ.

- ω < ∞. Then aR is bounded and τ = 0. For fixed x, 𝒪(v)−𝒪(R) = O(aR|φ|) = o(𝒪(R)), hence 𝒯(𝒪(v))/𝒯(𝒪(R)) → 1. Also ℰ(v)−ℰ(R)−iLφ = −iφR𝒪′(R)+Σ_{j even}c_jR^j(e^{ijφ}−1−ijφ) → −x², using Rℰ′(R)+R𝒪′(R) = L.
- ω = ∞. Then 𝒯(𝒪(R)) ~ ½e^{𝒪(R)}. The part ½e^{ℰ(v)+𝒪(v)−iLφ}, divided by ½e^{ℰ(R)+𝒪(R)}, tends to e^{−(1−τ/2)x²}, because Σ_jc_jR^j(e^{ijφ}−1−ijφ) = −½φ²(aR+4c_2R²)+o(1) → −½(τ+2(1−τ))x². The part with e^{−𝒪(v)} is at most e^{−aR/10} relative to e^{𝒪(R)}, and aR ≥ ½𝒪(R) → ∞.

So after division by e^{ℰ(R)}𝒯(𝒪(R)) and multiplication by √L the integral in (14) tends to ∫_{ℝ}e^{−(1−τ/2)x²}dx > 0 (with τ = 0 if ω < ∞). Hence h_L > 0 eventually, a contradiction.

### Case 2: L/c → β* > 0 and B* > 0

Now c → ∞ and ν ~ B*c → ∞. As l ≥ 0, ν ≥ α, so B* ≥ α₀μ*. Put K* = 1+μ* = lim κ/c. By (6), S/c → E uniformly with all derivatives on compact subsets of {Re z > 0, |Im z| < π}, where E is the function of Step 3 with μ = μ*, B = B*, for the r* found next.

*The saddle.* ψ(x) = √(B*²+K*²x²)−x coth x−α₀μ* has ψ(0+) = B*−1−α₀μ* = −2β* < 0. It is positive for large x: it tends to +∞ if μ* > 0, and if μ* = 0, so that K* = 1, then √(B*²+x²) = x+B*²/(2x)+O(x^{−3}) and x coth x = x+2x/(e^{2x}−1), hence ψ(x) = B*²/(2x)+O(x^{−3}), which is positive for large x because B* > 0. Let r* > 0 be a zero. Then B*² = (r* coth r*+α₀μ*)²−K*²r*², so (μ*,r*) satisfies the hypotheses of Proposition D. Take P from it. As E′(r*) = 0 and E″(r*) > 0, S′ has a real zero r_i → r*.

*Path.* Choose a small η₀ > 0. Let P_i go vertically from r_i to r_i+iη₀, then along a short segment to a point of P at height η₀, then along P to iY. Since P leaves r* vertically and E″(r*) > 0, for η₀ small and i large Re E ≤ E(r*)−E″(r*)η₀²/4 on the short segment. On the rest of P, Re E ≤ E(r*)−2d for some d > 0, by compactness and continuity up to iY. Decrease d so that this holds on the short segment also.

*Main part.* On z = r_i+iy, 0 ≤ y ≤ η₀, Re S(z) ≤ S(r_i)−cC₁₃y², and S(r_i+iy)−S(r_i) = −½S″(r_i)y²+O(cy³), S″(r_i) ~ cE″(r*). The factor (ν²+κ²z²)^{−1/4} varies continuously. With y = x/√c and dominated convergence,

√c·Im∫_{r_i}^{r_i+iη₀}𝔉dz/𝔉(r_i) → ∫_0^∞e^{−E″(r*)x²/2}dx > 0.

*The rest.* Fix a small x₁ > 0. On the part with Re z ≥ x₁, (6) applies and |𝔉(z)| ≤ C₁₄𝔉(r_i)e^{−cd}. On the part of P near iY with 0 ≤ x = Re z ≤ x₁, y = Im z, Lemma 5 gives

|𝔉(z)| ≤ |𝔉(x₁+iy)|·(|z|/|x₁+iy|)^l(|sinh(x₁+iy)|/|sinh z|)^c ≤ |𝔉(x₁+iy)|e^{cω(x₁)},

where ω(x₁) → 0 as x₁ → 0, because y stays in a compact subset of (0,π). By continuity of Re E up to the imaginary axis, |𝔉(x₁+iy)| ≤ C₁₄𝔉(r_i)e^{−cd} if x₁ is small. Choose x₁ with ω(x₁) < d/2. So the rest is O(e^{−cd/2})𝔉(r_i). By (5) h_L > 0 eventually, a contradiction.

### Case 3: λ/c → 0 and l/c → 0

Then c → ∞, L → ∞, κ/c → 1, α/c → 0 and ν/c → 0. Recall δ ≥ δ₀ := λ₀−1 > 0 and 2 < α ≤ Kδ, with K = K(λ₀) (this K is not the K of Step 3).

*The saddle.* ψ(x) := xS′(x) = √(κ²x²+ν²)−α−cx coth x has ψ(0+) = ν−α−c = l−c < 0, and ψ(x) → +∞ as x → ∞ because κ > c. Let r be a zero. On (0,X], ψ(x)/c ≤ x−x coth x+o(1) uniformly, and x coth x−x ≥ X coth X−X > 0. Hence **r → ∞**. Put

ω = e^{−2r}, q = √(κ²+ν²/r²)−κ ≥ 0, N = 2cω/(1−ω).

As coth r = 1+2ω/(1−ω), S′(r) = 0 reads

N = δ+q−α/r. (15)

Since α/r ≤ Kδ/r = o(δ), eventually N ≥ δ/2 ≥ δ₀/2, δ ≤ 2N, q ≤ 2N and N = (δ+q)(1+o(1)). Also ν/(κr) → 0, q/κ → 0, and ν²/(2κr²) = q(1+q/(2κ)) = q(1+o(1)). As ω → 0, N = o(c). As e^{2r} = 1/ω = 1+2c/N ≤ 1+4c/δ₀, r = O(log c).

*Path.* From r vertically to r+iπ/2, then horizontally to iπ/2; use (5) with Y = π/2.

*Bound on the vertical part.* As in 3.3, for 0 ≤ y ≤ π/2, Re S(r+iy) = S(r)−∫_0^yIm S′ with |Im√(κ²+ν²/z²)| ≤ ν²rη/(κ|z|⁴) at z = r+iη. So

S(r)−Re S(r+iy) ≥ (c/2)log(1+sin²y/sinh²r)+(α/2)log(1+y²/r²)−ν²y²/(2κr³). (16)

The first term is ≥ (c/2)sin²y/cosh²r = N sin²y(1−o(1)), and the last is ≤ 3Ny²/r. Hence S(r)−Re S(r+iy) ≥ Ny²/3 eventually, because 4/π² > 1/3.

*Bound on the horizontal part.* Let z = x+iπ/2, 0 ≤ x ≤ r. Here dRe S/dx = Re√(κ²+ν²/z²)−αx/|z|²−c tanh x. The root has real part ≥ κ for x ≥ π/2 and ≥ κ−ν²/κ for x < π/2. At y = π/2 the first term of (16) is c log coth r = c log((1+ω)/(1−ω)) ≥ 2cω = N(1−ω). Integrating,

S(r)−Re S(z) ≥ N(1−o(1))+δ(r−x)−α log(r/|z|)+c[log(1+e^{−2x})−log(1+ω)]−(π/2)(ν²/κ)1_{x<π/2}.

- c log(1+ω) ≤ cω ≤ N/2.
- For x ≤ π/2, log(1+e^{−2x}) ≥ 0.042, while ν²/κ ≤ 3qr² ≤ 6Nr² ≤ 12cωr²(1+o(1)) = o(c).
- α log(r/|z|) ≤ (δ/2)(r−x) for large r. If x ≥ r/2, log(r/|z|) ≤ (r−x)/x ≤ 2(r−x)/r. If x ≤ r/2, |z| ≥ 1 and K log r ≤ r/4 ≤ (r−x)/2.

So eventually, for 0 ≤ x ≤ r,

S(r)−Re S(z) ≥ N/3+(δ/2)(r−x)+(1−o(1))c log(1+e^{−2x})·1_{x<π/2}. (17)

For x ≥ ½ Lemma 4 applies (|arg z| ≤ arctan π < π/2, |κz| → ∞). There |ν²+κ²z²| ≥ Im(κ²z²) = πκ²x, and it is ≥ κ²r²/8 for x ≥ r/2 and large r. Thus

|𝔉(z)| ≤ C₁₅𝔉(r)e^{−N/3−(δ/2)(r−x)}(1+√r·1_{x<r/2}), ½ ≤ x ≤ r. (18)

For 0 ≤ x ≤ ½, Lemma 5 and |sinh(x+iπ/2)| = cosh x give |𝔉(x+iπ/2)| ≤ (cosh ½)^c|𝔉(½+iπ/2)|. By (17) this is at most C₁₆√r exp(c(0.1202−0.313+o(1)))𝔉(r), which tends to 0 relative to 𝔉(r) faster than any power of c. Since N = o(c), it is also o(N^{−1/2})𝔉(r).

*Case 3a: N → ∞.* On the vertical part put y = x/√N. From (7), S″(z) = −ν²/(z³√(κ²+ν²/z²))+α/z²+c/sinh²z. At z = r+iη with η → 0 the three terms are O(N/r), O(δ/r²) = o(N), and 2N(1+o(1)). So S(r+iy)−S(r) → −x² for fixed x. The prefactor in (6) relative to z = r tends to 1 uniformly, as ν/(κr) → 0 and r → ∞. Lemma 4 applies because |κz| → ∞. With domination e^{−x²/3},

√N·Im∫_r^{r+iπ/2}𝔉dz/𝔉(r) → ∫_0^∞e^{−x²}dx > 0.

By (18) the horizontal part contributes at most C₁₇e^{−N/3}(1/δ₀+√r·r e^{−δ₀r/4})𝔉(r)+o(N^{−1/2})𝔉(r) = o(N^{−1/2})𝔉(r). So h_L > 0 eventually, a contradiction.

*Case 3b: N bounded.* Pass to N → N* > 0. Then δ and q are bounded; let δ → δ* and q → q*. By (15), N* = δ*+q*, and α is bounded. Put z = r+ζ. For ζ in a compact set with −π/2 ≤ Im ζ ≤ π/2, uniformly:

- the first two terms of S change by ∫_r^z√(κ²+ν²/w²)dw = κζ+q*ζ+o(1), since √(κ²+ν²/w²)−κ → q*;
- α log(z/r) → 0;
- c log(sinh z/sinh r) = cζ+c log((1−ωe^{−2ζ})/(1−ω)) = cζ−(N*/2)(e^{−2ζ}−1)+o(1).

Hence 𝔉(r+ζ)/𝔉(r) → e^{−N*/2}exp(N*ζ+(N*/2)e^{−2ζ}). The bound (18) with δ ≥ δ₀ dominates the horizontal part, where ζ = ξ+iπ/2, −r ≤ ξ ≤ 0. So the full integral satisfies

(1/πi)∫_{−iπ/2}^{iπ/2}𝔉dz/𝔉(r) → (e^{−N*/2}/πi)∫_𝓛exp(N*ζ+(N*/2)e^{−2ζ})dζ,

where 𝓛 runs from −∞−iπ/2 via ±iπ/2 to −∞+iπ/2. Substitute t = (N*/2)e^{−2ζ}, dζ = −dt/(2t). The image, with orientation reversed by the minus sign, is Hankel's contour from −∞ around 0 counterclockwise, and

∫_𝓛 = ½(N*/2)^{N*/2}∫t^{−N*/2−1}e^tdt = ½(N*/2)^{N*/2}·2πi/Γ(1+N*/2).

The limit is e^{−N*/2}(N*/2)^{N*/2}/Γ(1+N*/2) > 0. So h_L > 0 eventually, a contradiction.

The three cases are exhaustive, so Theorem 2 holds. The argument is by contradiction along sequences, so it shows that C(λ₀) exists and gives no value for it. ∎

---

## Step 5. The interval 0 < λ ≤ 6

Write D_M(δ) = 7+6δ+M+3δ²/M. Since 1+6λ = 7+6δ, F(λ) = min_{M≥3}D_M(δ). For λ ≤ 6 we have −1 < δ ≤ 5.

**5.1. Pieces.** By convexity of M ↦ M+3δ²/M, the minimum is attained at M = 3 when 3δ² ≤ 12, and at M ≥ 4 when M(M−1) ≤ 3δ² ≤ M(M+1). For −1 < δ ≤ 5 only M = 3,…,9 occur, since 75 ≤ 90. The rational intervals I_M below contain the corresponding δ-ranges (check E1):

| M | I_M = [lo,hi] (δ) | strip width w |
|---|---|---|
| 3 | [−1, 2] | 6 |
| 4 | [2, 13/5] | 7 |
| 5 | [5/2, 19/6] | 8 |
| 6 | [25/8, 15/4] | 10 |
| 7 | [11/3, 13/3] | 11 |
| 8 | [30/7, 49/10] | 12 |
| 9 | [39/8, 5] | 13 |

We prove, for each M in the table:

**(P_M)** if δ ∈ I_M, δ > −1, D = D_M(δ), l ≥ 0 and L ≥ 2, then h_L > 0, except that h_L = 0 for (M,δ,l,L) = (3,1,0,2), i.e. (λ,n,l) = (2,5,0), D = 17.

If M is a minimizer for λ, then D_M(δ) = F(λ), so (P_M) covers all depths L ≥ 2 at D = F(λ).

**5.2. The recurrence.** Φ(z) = Φ_b(κz) satisfies Φ″+((2b−1)/z)Φ′−κ²Φ = 0. Put φ = coth z−1/z, so (sinh z/z)^c has logarithmic derivative cφ. Substituting Φ = (sinh z/z)^cH gives

H″+(2cφ+(2b−1)/z)H′ = (κ²−cφ′−c²φ²−(2b−1)cφ/z)H.

Multiply by z²sinh²z:

z²sinh²z·H″+[2cz²sinh z cosh z+(2b−1−2c)z sinh²z]H′ = 𝒩(z)H,

𝒩 = κ²z²sinh²z−c²z²cosh²z+cz²+c(2c−2b+1)z sinh z cosh z+c(2b−c−2)sinh²z.

Let ς_r = 2^{2r−1}/(2r)!. Then sinh²z = Σ_{r≥1}ς_rz^{2r}, z sinh z cosh z = Σ_{r≥1}rς_rz^{2r}, and ς_{r−1} = ½r(2r−1)ς_r. The z² coefficient of 𝒩 is −c²+c+c(2c−2b+1)+c(2b−c−2) = 0. Comparing coefficients of z^{2p+2}, with g = p+1−r,

4p(p+b−1)h_p = Σ_{r=2}^{p+1}ς_rM_{p,r}h_{p+1−r}, (19)

M_{p,r} = ½(κ²−c²)r(2r−1)+c(2c−2b+1)r+c(2b−c−2)−2g(2g−2+2b−2c+2cr).

This holds for all p ≥ 1 with the fixed values c, b, κ belonging to (n,l,λ). The factor 4p(p+b−1) = 2p(2p+2l+D−3) is positive. Check A2 compares (19) with the Taylor coefficients at sample points.

*Parametrization.* On I_M write δ = (lo+hi·s)/(1+s) with 0 ≤ s ≤ ∞, where s = ∞ stands for δ = hi. Both 2M(1+s)²M_{p,r} and 2M(1+s)²·4p(p+b−1), multiplied by the square of the common denominator of lo and hi, are polynomials with integer coefficients in l, s, L, p, r, of degree at most 2 in s. We call these versions *scaled*.

**5.3. Large depth, L ≥ w.**

*Bulk (check 6B).* Let p ≤ L−w and 2 ≤ r ≤ p+1. Put X′ = L−w−p ≥ 0, Y = r−2 ≥ 0, g = p+1−r ≥ 0, so p = g+Y+1 and L = g+Y+1+w+X′. For each piece, the scaled M_{p,r} is a polynomial in l, s, X′, Y, g with 60 monomials, all with positive coefficients. Hence M_{p,r} ≥ 0. Since h_0 = 1, induction in (19) gives

h_p ≥ 0 for 0 ≤ p ≤ L−w. (20)

*First exit (check 6C).* Put C_{p,r} = ς_rM_{p,r}/(4p(p+b−1)) and define

F_0 = 1, F_d = Σ_{u=0}^{d−1}F_uC_{L−u,d−u+1} (1 ≤ d ≤ w−1), E_R = Σ_{u=0}^{w−1}F_uC_{L−u,R−u+1} (w ≤ R ≤ L).

Start from (19) for h_L and substitute (19) successively for h_{L−1},…,h_{L−w+1}. When h_{L−u} is replaced, its total weight is F_u. All remaining terms have index at most L−w. Therefore

h_L = Σ_{R=w}^{L}E_Rh_{L−R}. (21)

Let d_u be the scaled 4p(p+b−1) at p = L−u. Since ς_{R−u+1}/ς_{R+1} = 2^{−u}∏_{i<u}(R+1−i)(2R+1−2i), the quantity

𝒫 = E_R·∏_{u=0}^{w−1}d_u·(2S)^{w−1}/ς_{R+1}

is a polynomial in l, s, L, R, of degree at most 2w in s. Here S is a fixed positive integer such that S^{r−1}ς_r is an integer for 2 ≤ r ≤ w+1, so 𝒫 has integer coefficients. Substitute R = w+X″, L = w+X″+Y″ with X″, Y″ ≥ 0. For each piece the program verifies that every coefficient of 𝒫 in (l,s,X″,Y″) is nonnegative, and that the coefficients of the monomials 1 and s^{2w} are positive.

So E_R ≥ 0 for w ≤ R ≤ L. For R = L we get more: at finite s, 𝒫 is at least its constant term, and at s = ∞ the limit of 𝒫/(1+s)^{2w} is at least the coefficient of s^{2w}. Hence E_L > 0. By (20) and (21), h_L ≥ E_Lh_0 = E_L > 0 for all L ≥ w and l ≥ 0.

*How check 6C is made rigorous.* The variables l and s are packed into a single integer in slots of W bits. The code carries an upper bound for the sum of the absolute values of all coefficients through each operation and requires it to be below 2^{W−2}. So slots cannot overlap, and the sign of each slot is read off exactly. Check A3 compares the packed polynomial with E_R computed from its definition and tests (21), at sample points.

**5.4. Shallow depths, 2 ≤ L < w (check 6D).** For fixed L, multiplying h_L by the positive scaled denominators in (19) and a positive integer gives a polynomial 𝓛_L(l,s) with integer coefficients, of degree 2L in s. For each piece and each L the program finds an explicit l₀ ≤ 8 for which 𝓛_L(l₀+l′,s) has only nonnegative coefficients in (l′,s), and checks that the coefficients of 1 and of s^{2L} are positive. This gives h_L > 0 for l ≥ l₀ and 0 ≤ s ≤ ∞. For each integer l < l₀, 𝓛_L(l,s) is a polynomial in s alone, and it is shown to be positive for 0 ≤ s ≤ ∞ by finitely many exact subdivisions (s = 1+t and s = t/(1+t)), after which all coefficients are nonnegative and the constant and leading ones are positive. The one exception is the next case.

*The zero of c_{5,0}.* For M = 3, L = 2, l = 0, i.e. (n,l) = (5,0), put 𝓌 = λ+2 = 3+δ. Then D = D_3(δ) = 𝓌²+1, κ = 𝓌+2, c = 5, b = 𝓌²/2. From h_2 = κ⁴/(32b(b+1))−cκ²/(24b)+c/180+c²/72,

h_2 = κ⁴/(8𝓌²(𝓌²+2))−5κ²/(12𝓌²)+3/8 = (𝓌−4)²(𝓌²−1)/(12𝓌²(𝓌²+2)). (22)

To check the last step, multiply by 24𝓌²(𝓌²+2): 3(𝓌+2)⁴−10(𝓌+2)²(𝓌²+2)+9𝓌²(𝓌²+2) = 2𝓌⁴−16𝓌³+30𝓌²+16𝓌−32 = 2(𝓌−4)²(𝓌²−1). For −1 < δ ≤ 2 we have 𝓌 > 2, so h_2 ≥ 0, with equality only at 𝓌 = 4, i.e. λ = 2 and D = 17. The program confirms that 𝓛_2(0,s) is a positive multiple of this product. It also computes the level-5 partial waves at λ = 2, D = 17 directly from the definition in exact arithmetic: (c_{5,0},…,c_{5,4}) = (0, 0, 1/35035, 0, 3/70070) (check 7b).

This proves (P_M) for M = 3,…,9.

---

## Step 6. Theorems 1 and 3, Corollary 4

**Lemma 6 (monotonicity in λ).** If all c_{n,l}(D,λ) ≥ 0 and λ′ > λ, then all c_{n,l}(D,λ′) ≥ 0. Hence D_c is nondecreasing on (0,∞).

*Proof.* Fix n and α = (D−3)/2, and let p(x) = ∏_{k=1}^{n−1}(κx+2k−n). Passing from λ to λ′ replaces p(x) by p(ρx) with ρ = κ′/κ > 1 (n = 1 is trivial). Now p(ρx) = exp((log ρ)·x d/dx)p. On the span of C_0^{(α)},…,C_{n−1}^{(α)} the operator x d/dx has a nonnegative matrix. Indeed (C_l^{(α)})′ = 2αC_{l−1}^{(α+1)}, and C^{(α+1)} expands nonnegatively in C^{(α)} by the connection formula of Lemma 3. Multiplication by x maps each C_j^{(α)} to a nonnegative combination of C_{j±1}^{(α)}, by 2(j+α)xC_j^{(α)} = (j+1)C_{j+1}^{(α)}+(j+2α−1)C_{j−1}^{(α)} for j ≥ 1 and xC_0^{(α)} = C_1^{(α)}/(2α). So the exponential, with log ρ > 0, also has a nonnegative matrix. ∎

**Lemma 7 (a lower bound for all λ).** D_c(λ) ≥ 3λ+5 for every λ > 0.

*Proof.* Take D = 3λ+5 in (19) and put q = L−p, u = r−2, g = p+1−r. For 1 ≤ p ≤ L and 2 ≤ r ≤ p+1 all three are ≥ 0. Inserting c = l+2L+1, κ = c+λ−1, b = l+(D−1)/2, L = q+g+u+1 gives

M_{p,r} = l²+2(λ+1)lu²+4luq+4(λ+1)lu+8lq+(3λ+2)l+4(λ+1)u³+4(λ+1)gu²+4(λ+3)u²q+(λ²+12λ+11)u²+8guq+8(λ+1)gu+8uq²+(8λ+28)uq+½(7λ²+22λ+15)u+16gq+12q²+(6λ+16)q+3λ(λ+1).

All coefficients are nonnegative (check 7d expands 2M_{p,r} symbolically). By (19) and h_0 = 1, h_p ≥ 0 for 0 ≤ p ≤ L. In particular h_L ≥ 0 for every (n,l), and Lemma 3 covers smaller D. ∎

**Proof of Theorem 1.** Let Λ = max(6, C(2)), with C(2) from Theorem 2 for λ₀ = 2.

*λ ≥ Λ.* Here max(n,λ) ≥ C(2) for every n. By Theorem 2 all c_{n,l}(F(λ),λ) are ≥ 0, and the only zeros with n−1−l even are at l = n−3 with n a minimizer.

*0 < λ ≤ 6.* At D = F(λ), depth 0 gives h_0 = 1, depth 1 was settled in Step 1 (nonnegative, zero exactly at minimizers), and depths L ≥ 2 are (P_M) for a minimizer M. So all coefficients are ≥ 0, and the zeros are the minimizers and (λ,n,l) = (2,5,0).

In both ranges Lemma 3 gives nonnegativity for all 3 < D ≤ F(λ), and positivity for D < F(λ), which is item 2. Hence D_c(λ) ≥ F(λ), and Step 1 gives D_c(λ) ≤ F(λ) and item 4. ∎

**Proof of the bounds for every λ > 0.** Let λ > 0 and let M ≥ 3 be a minimizer. By (1) with L = 1 and n = M, c_{M,M−3}(D,λ) has the sign of F(λ)−D, so it is negative for D > F(λ), and D_c(λ) ≤ F(λ). No restriction on λ enters. The lower bound is Lemma 7 and the monotonicity is Lemma 6. If all coefficients are ≥ 0 at D = F(λ), Lemma 3 gives D_c(λ) ≥ F(λ), hence equality. Conversely, if D_c(λ) = F(λ), the coefficients are ≥ 0 for 3 < D < F(λ) and continuous in D, so they are ≥ 0 at F(λ). ∎

**Proof of Theorem 3.** Let 6 < λ < Λ. The upper bound is in Step 1. The lower bounds are Lemma 7 and Lemma 6 with D_c(6) = F(6) = 37+9+75/9 = 163/3.

If c_{n,l}(F(λ),λ) ≥ 0 for n < Λ and l ≤ n−5, then Theorem 2 with λ₀ = 2 (for n ≥ Λ ≥ C(2)) and Step 1 (for l ≥ n−3) show that all coefficients are ≥ 0 at D = F(λ). Lemma 3 and Step 1 give D_c(λ) = F(λ). Conversely, if D_c(λ) = F(λ), the coefficients are ≥ 0 for 3 < D < F(λ), and they are continuous in D, so they are ≥ 0 at F(λ).

On (6,Λ), F is given by finitely many rational functions of λ on intervals. For each of the finitely many pairs (n,l) with n < Λ, c_{n,l}(F(λ),λ) is, on each such interval, a rational function of λ without poles. So the set where one of them is negative is a finite union of intervals. ∎

**Proof of Corollary 4.** (a) D_3(δ) = 10+6δ+δ² = (λ+2)²+1. If 0 < λ ≤ 3, then δ ∈ (−1,2], M = 3 is a minimizer, and D_c(λ) = F(λ) = (λ+2)²+1 by Theorem 1. If λ > 3, then 3δ² > 12, so D_4(δ) < D_3(δ) and D_c(λ) ≤ F(λ) ≤ D_4(δ) < (λ+2)²+1. This part does not need Theorem 1 for λ > 6.

(b) With √X = √3δ, F(λ) = 1+6λ+min_M(M+X/M) and (3) give the bounds on ε(λ) = min_M(M+X/M)−2√X. As M+X/M = 2√X iff M = √X, ε = 0 iff √3(λ−1) is an integer; for λ ≥ 1+√2 that integer is ≥ √6 > 2, so it is an admissible M. The statements of the remark after Corollary 4 are proved after (3), with t = √3(λ−1). ∎

---

## Step 7. Proof of Proposition 5

Fix L ≥ 2 and C₀ > 0 and suppose the inequality fails for a sequence λ → ∞ with radii R ≤ C₀/√λ. Let n be the minimizer in question. By |n²−X| ≤ n, n/λ → √3. We are in Case 1 of Step 4 with m = max(n,λ), L/m → 0 and ĉ = √3λ̂, so γ_1 = 0 < γ_2. As n is a minimizer, (1) gives a = c(L−1)/(3b), which is bounded. With |c_j| ≤ C₁m2^j and R = O(m^{−1/2}), uniformly on |v| = R,

log H(v) = c_2v²+O(R)+O(mR³) = c_2v²+O(m^{−1/2}).

Pass to a subsequence with c_2R² → ϱ₀ ∈ [0,∞). Then H(Re^{iφ}) → exp(ϱ₀e^{2iφ}) uniformly in φ. The left side of the inequality tends to

∫_{|φ|≤π/2}e^{ϱ₀cos 2φ}cos(ϱ₀sin 2φ−Lφ)dφ,

and the right side tends to ∫_{π/2≤|φ|≤π}e^{ϱ₀cos 2φ}dφ = ∫_{|φ|≤π/2}e^{ϱ₀cos 2φ}dφ. The first limit is strictly smaller, because ϱ₀sin 2φ−Lφ is not constant modulo 2π (L ≠ 0). So the inequality holds eventually, a contradiction.

*The saddle circle.* Let s(R) = Σ_jjc_jR^j. The smallest positive root R of s(R) = L tends to 0 and satisfies 2c_2R² ≤ L(1+o(1)), as in Case 1b, so R ≤ C₀(L)/√λ for large λ.

*Meaning.* 2πR^Lh_L is the sum of Re∫_{|φ|≤π/2}He^{−iLφ}dφ and the corresponding integral over the left half-circle. Bounding the latter from below by −∫|H|dφ over the left half-circle, that is, taking the absolute value inside the integral, leaves a negative number, for every fixed L ≥ 2 and large λ, on every circle with 0 < R ≤ C₀/√λ. So this bound does not prove h_L > 0 there. This concerns the integral of |H| only. The modulus of the left integral itself can be much smaller than the integral of |H|, and nothing is claimed about the bound that uses this modulus, or about other contours. For example, H(0) = 1, so for even L and fixed λ the left integral tends to ∫_{π/2≤|φ|≤π}e^{−iLφ}dφ = 0 as R → 0, while the integral of |H| over the left half-circle tends to π.

The inequality also shows that settling finitely many depths separately does not rescue this estimate. Given L₀, take the single depth L = max(L₀,2), which is not one of the depths below L₀; for this L and any C₀ > 0 the estimate fails on every circle with 0 < R ≤ C₀/√λ as soon as λ ≥ λ₁(L,C₀). So it is not sufficient for all L ≥ L₀ and all large λ.

The point v = −R has asymptotically the same weight as v = R. Case 1b avoids this by splitting log H into even and odd parts, which treats the two points together. ∎

---

## What `verify.py` checks and what it does not

The program is self-contained, reads no data, and exits 0 only if every check passes (about 40 s of processor time, spread over up to eight processes).

- Part 1 (exact): Lemma 1 for n ≤ 9 and Lemma 2 at sample parameters, as cross-checks of the written proofs; the constants (12) exactly.
- Part 0: comparison, at sample points near every table entry, of the program's own exp, log, sin and cos with reference values computed from Taylor sums in 400-bit fixed-point arithmetic. There every shift and every integer division rounds down, so the reference values are approximations and not exact rational sums. The differences must stay within the error bounds proved in 3.2 (*Rounding*) plus 2^{−300}. This is a cross-check at sample points; the bounds are proved there. Exact rational sums are used for the tables themselves (3.2, *Tables*).
- Parts 2 and 3 (interval arithmetic with outward rounding, valid under the assumption stated in 3.2 that the five arithmetic operations are rounded as in IEEE 754): Proposition D for 0 < r ≤ 6. This is a proof step. Check 3f records that no mean-value bound was used off interior boxes and that none of the intervals listed in 3.2 was inverted on an interior box; the exact comparison of the box ends with the stated ranges is part of 3a to 3d.
- Part 4 (interval arithmetic): the numerical constants in 3.3 and Case 3.
- Part 5: comparison of the interval formulas and of the three derivatives in the mean-value bound with direct evaluation; a control in which α₀ is replaced by α₀+0.01, which must fail and does; exact values of h_L at D = F(λ) for four values of λ > 6, which are illustration only.
- Part 6 (exact integers): checks 6B, 6C, 6D for M = 3,…,9 and the covering E1. These are proof steps. A1 to A3, E2 and E3 are cross-checks at sample points.
- Part 7: the identities used after (3), the signs of f at rational points on both sides of each root (7a), the decimals of the end points in λ by exact signs in ℚ(√3) (7a′), the sign change of c_{M,M−3} at D = F(λ) for sample λ on both sides of 6 (7g; the proof is (1)), the zero c_{5,0}, the values of F in the table below this list (7c) and the expansion in Lemma 7 (exact); a floating-point illustration of Proposition 5 at depth 9, where the ratio of the two sides is about 53.9, 1.34, 0.984, 0.954 at λ = 10², 10⁴, 10⁶, 10⁸.

*Sample values of F.* Check 7c recomputes the values F(λ) in the following table from the definition of F in exact rational arithmetic and compares them.

| λ | minimizers M | F(λ) |
|---|---|---|
| 1/2 | 3 | 29/4 |
| 1 | 3 | 10 |
| 2 | 3 | 17 |
| 3 | 3 and 4 | 26 |
| 4 | 5 | 177/5 |
| 5 | 7 | 314/7 |
| 6 | 9 | 163/3 |
| 13/2 | 10 | 2363/40 |
| 12 | 19 | 2111/19 |
| 30 | 50 | 14073/50 |
| 103/3 | 58 | 28055/87 |

The increment of M+X/M from M to M+1 is 1−X/(M(M+1)), so the smallest minimizer is the smallest integer M ≥ 3 with M(M+1) ≥ X, and M+1 is a second minimizer exactly when M(M+1) = X. In the table this happens only at λ = 3, where X = 12 = 3·4. The table only illustrates the definition of F, and no step of the proof uses it: where a step needs a value of F, it is computed in that step. For the entries with λ ≤ 6, F(λ) = D_c(λ) by Theorem 1. For the four entries with λ > 6 the table states only the value of F, which is an upper bound for D_c(λ) by Step 1.

Not established: any numerical value of C(λ₀) or Λ, and the equality D_c = F at any λ in the open interval (6,Λ).
