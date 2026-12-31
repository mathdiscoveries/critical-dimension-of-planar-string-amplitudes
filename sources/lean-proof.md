# Correspondence with the written proof

All names are in `CriticalDimensionCheungHillmanRemmenPlanar`.
The verification program supplies no Lean hypotheses. Rows marked
“replaced” give a different proof of the needed conclusion.

## Normalizations and proved examples

The monic normalization divides the Pochhammer quotient by its leading
coefficient. This changes magnitudes, so the level-five example uses different
positive entries from the table in Step 5.4. The circle variable in Lean is v.
Where the proof writes H(z) in Step 1, the corresponding value is
`waveH lam D n l (z^2)`.

| Written calculation | Lean calculation |
| --- | --- |
| Step 1, minimum at λ = 1 | `Sanity.candidate_one` exhibits 3 as the least objective value. `Sanity.minimizer_three` and `Sanity.minimizer_four_fails` test the levels. |
| Step 1, upper obstruction, sample at λ = 1 | `Sanity.nonneg_three_fails` rules out a nonnegative level-three expansion at D = 11 by evaluation at 0, 1 and −1. `Sanity.dims_bounded` then uses the intermediate dimension 11 to bound the good dimensions above by 11. |
| Step 5.4, extra zero | `level_five_expansion` checks the polynomial identity directly at λ = 2 and D = 17. The monic coefficients at spins 2 and 4 are 1/5040 and 1/3360. All other entries are zero. `Sanity.level_five_nonnegative` gives nonnegativity at this level. |
| Step 7, convention for the integral | `Sanity.circle_negative_quadratic` and `Sanity.circle_positive_quadratic` test the strict comparison for −v² and v² at L = 2 and R = 1. These are tests of the integral definition alone. |

## Alternative derivations

Write m = n−1, κ = m+λ, μ = (D−3)/2, and m = l+2L. Here λ > 0 and D > 3.
Let S(v) have coefficient 1/(2j+1)! at degree j and put U(z) = 1/S(z²).
Formal differentiation gives zU′ = U+zU−exp(z)U². Applying this rule to
exp((x−1)z)Uᵐ gives a recurrence in m for the coefficient of exp(xz)Uᵐ⁺¹.
Multiplication by m! gives the product with factors x+2k−n, 1 ≤ k ≤ m.
Substitution of κx and division by κᵐ restore the monic normalization.

The finite spin functional `project` with dilation 1 sends the l-th basis
polynomial to (μ)ₗ and kills the other basis polynomials through degree m.
For the monic residue its value times κᵐ is m!κˡ/2ˡ times the L-th coefficient
of P/Sⁿ, with P the numerator series of H. In particular the multiplier
relating the Taylor coefficient to the partial wave is
m!κˡ/(2ˡκᵐ(μ)ₗ). The formal computation and the analytic Taylor identification
are separate. `jet_quotient` uses the local product identity after multiplication
by the denominator and uniqueness of analytic power series.

For a source index α ≥ μ and dilation ρ ≥ 1 the same projection reduces
to forward differences of f(p) = (ρ²)ᵖ(a)ₚ/(b)ₚ. For basis degree l+2q
one has a = α+l+q and b = μ+l+1. Taking one difference gives
(ρ²−1)f plus ρ²(a−b)/b times the sequence with b increased by one.
This proves the signs needed for transfer without the explicit classical
connection formula. At fixed level, raising λ to λ′ uses ρ = (m+λ′)/(m+λ).

For the recurrence, the operator on series in v = z² is 2v∂ᵥ. In this
variable S² has constant term one. Consequently the coefficient comparison
at degree p gives the same row as the comparison at z^(2p+2) in the paper.

At depth two let n = l+5, b = l+(F−1)/2, G = 3κ²−2bn−4n. Multiplying
the formal coefficient by 1440b(b+1) gives

    5G(G+4n) + 4nb(2b+2−5n).

For λ ≤ 3 and l ≥ 2 the proof expands 81 times this expression in
l−2, λ and 3−λ. For l = 1 the two intervals meet at 2. The scalar
uses the separate factorization. For λ ≥ 3 put s = (F−1−6λ)/2 and
t = 10(s+3(λ−1))/27. The error bound gives s² ≤ 3(λ−1)²+1/4
and 10/3 ≤ s ≤ t. The level n gives G ≥ 0. For 2b+2 > 5n this
suffices. Otherwise b = n−2+27t/10 implies n ≥ 9t/5−2/3. Hence
G ≥ (n−t)²−1/4 > 0. Substituting the lower bound for G leaves
a positive polynomial on this region, as seen by expanding in
n−9t/5+2/3 and t−10/3 and bounding one quadratic separately.

## Proof correspondence

| Place in the proof | Argument | Lean status |
| --- | --- | --- |
| 1, Lemma 1 | Residue substitution, coefficient extraction, plane wave expansion and leading spin | `planar_expansion`, `leading_pos`. Coefficient extraction and plane wave expansion replaced by `extract_product`, `extract_scaled`, `extract_coeff`, `project_series`, `project_extract`, `jet_wave` and `planar_taylor_sign` as above. |
| 1, Lemma 2 | First Taylor coefficient, depth-one signs, upper bound and (2) | `first_correction`, `first_identity` and `first_lower` give the formal coefficient, identity and positive lower bound at depth ≥ 2 at F. `depth_identity`, `depth_factor`, `depth_at_candidate`, `depth_above_candidate` and `planar_upper_bound` use the second polynomial coefficient directly. |
| 1, (3) and (3′) | Integer minimization, growth of the index, error bounds, roots and signs | `cost_min_iff`, `minimum_exists`, `minimizer_iff`, `minimizers_adjacent`, `planar_minimizers`, `cost_square`, `planar_error_bounds`, `planar_error_small`, `cubic_sign`, `sqrt_enclosure`, `planar_error_sharp`. The size estimates for minimizing indices use the two adjacent cost comparisons. |
| 1, Lemma 3 | Connection coefficients, lowering dimension and strictness | Explicit connection formula replaced by `diff_step`, `diff_positive`, `diff_boundary`, `diff_nonneg`, `project_basis`, `project_pos`, `project_nonneg`, `all_transfer` and `lower_strict`. |
| 2, (4)–(5) | Contour deformation and symmetries | Replaced. Formal extraction in `jet_wave` and recurrence positivity via `tested_spin` avoid contour integration. |
| 2, Lemma 4 and (6)–(7) | Sector asymptotics for growing and bounded orders and phase derivative | Replaced. The recurrence at limiting ratios uses `norm_column_eq`, `norm_column_limit` and `checks_stable`. It has no Bessel order restriction. |
| 2, Lemma 5 | Horizontal monotonicity of the modulus | Product proof replaced by `flux_start`, `flux_positive` and `horizontal_mono` on x ≥ 0 at fixed imaginary part, for b ≥ 1 and scale κ²/4 ≥ 0. |
| 3.1 | Circular arcs, endpoint limit, sign tests and series tails | Replaced. The off-diagonal signs needed by `triangular_positive` follow from `multiplier_entry` and `row_high` under the finite row tests. |
| 3.2 | Ellipse slopes, direct gaps, box coverage, mean-value bounds and numerical enclosures | Replaced. For the recurrence proof, `Stencil.check_spec`, the eight `Stencil.band*` declarations and `cover_all` establish `rowCover` by integer inequalities. These boxes are in ratio space. |
| 3.3 | Vertical and horizontal segments for r ≥ 6 and completion of Proposition D | Replaced. Theorem `uniform_of_cover` applies the limiting tests by compactness. No contour gap estimate is needed. |
| 4, subdivision | Counterexample sequence and selection of limiting ratios | `uniform_iff_bounded` reduces failure to unbounded levels in a restricted region using `strict_extreme`. For bounded depth `bounded_depth` selects a convergent subsequence of (λ−1)/n. For diverging depths `obstruction` selects the two limiting ratios simultaneously. Theorem `small_ratio` excludes a zero limit for (λ−1)/n. Theorems `weight_split`, `increment_bound`, `weight_window`, `strict_window` and `limit_window` constrain the limits as explained below. |
| 4, Case 1 | Logarithmic coefficients, Rayleigh sums, bounds and constants in (12) | Replaced by the recurrence limits for bounded depth and by `log_equation`, `log_bound`, `log_terms` and `wave_log` for the critical ratio at small relative depth. |
| 4, Case 1a | Fixed depth, dominant terms and cubic correction | Replaced by the two limits of (19) in `normalize_weight`, `scaled_limit`, `pair_rows`, `pair_positive`, `ordinary_rows`, `normalized_solution`, `fixed_aux`, `fixed_sequence` and `bounded_depth` below. |
| 4, Case 1b | Small saddle, single peak and parity split, domination and scaled limits | Replaced by `strict_window` and `small_depth_strict`, combined in `proportional_depth` below. |
| 3 and 4, Case 2 | Existence and curvature of the limiting saddle | Replaced by `real_saddle` for positive t and 0 ≤ B < 1+(3+√3)t and `positive_saddle_slope` for nonnegative t at every positive root. Lean proves the slope sign for the equation multiplied by the radius. |
| 4, Case 2 | Passage to nearby saddles, paths, local limit and remainder near the imaginary axis | Replaced. Theorems `tested_spin`, `uniform_of_cover` and `cover_all` rule out the sequence from `interior_obstruction`. See the row proof below. |
| 4, Case 3 | Escaping saddle, (15)–(18) and bounds near the endpoint | Replaced by `small_ratio` for λ > 6, using the recurrence argument below. The range 0 < λ ≤ 6 at depths ≥ 3 uses `bounded_strict`. |
| 4, Cases 3a and 3b | Gaussian limit and Hankel integral limit | Both replaced by the same estimates independently of the auxiliary saddle parameter N. |
| 5.1–5.2 | Seven covering intervals, differential equation, recurrence and scaling | `seven_pieces`, `phi_ode`, `sinh_pair`, `power_second`, `wave_equation`, `square_coeff`, `wave_rows`. For M = 3 the scaling is proved in `quad_real`. At λ = 6 see `six_real`. Other pieces replaced by `affine_real` and `point_real` at the two auxiliary dimensions below. |
| 5.3 | Bulk induction, first-exit expansion and integer polynomial certificates | Bulk sign replaced by `weight_expansion`, `weight_positive`, `positive_block` and `wave_positive` through K ≤ L when D ≤ 3λ+5+4(L−K). `nine_rows` gives F ≤ 3λ+5+36 for 0 < λ ≤ 6. `first_exit` gives the substitution identity for the specified row and path recurrences. `exit_positive` needs nonnegative bulk and exit weights and a positive last weight. `reversed_row` reindexes (19) and `exit_test` proves positivity of the spin coefficient from the normalized exit weight conditions for 1 ≤ w ≤ L and D > 3 at λ > 0, provided w = L or D ≤ 3λ+5+4w. For M = 3 see `Packing.quad_wide`, `Packing.numerator_positive` and `quadratic_strict` below. The proof at λ = 6 uses `Packing.six_high` below. For 3 < λ < 6 the certificates are replaced by `Packing.affine_high`, the shallow tests below and `scaled_exit`. |
| 5.4 | Shallow-depth shifts, subdivisions and factorization (22) | `scalar_five` and `scalar_five_sign` for 0 < λ ≤ 3 at F, `level_five_expansion` and `planar_extra_zero` at λ = 2. The general depth-two certificates are replaced by `second_correction`, `depth_two_test`, `second_one`, `second_shifted`, `quadratic_depth_two`, `second_cone`, `second_large` and `depth_two` at F for all positive λ. For M = 3, `Packing.quad_3`, `Packing.quad_4` and `Packing.quad_5` treat the remaining shallow depths. At λ = 6 see `Packing.six_low_3` through `Packing.six_low_11`. The other shallow tests for 3 < λ < 6 are replaced by `Packing.affine_low_2` through `Packing.affine_low_11` and the seven `Packing.point_low_*` tests. |
| 6, Lemmas 6 and 7 | Dilation in λ and recurrence positivity at D = 3λ+5 | Dilation replaced by `scale_residue`, `transfer_identity`, `transfer_nonneg`, `all_transfer`, `good_mono` and `sup_mono`. `below_line` proves strict positivity at allowed parity for 3 < D ≤ 3λ+5. `lower_nonneg` and `planar_global_bounds` include the parity zeros. |
| 6, Theorems 1 and 3 | Common threshold, zeros, endpoint continuity, finite reduction and finite union | `coeff_continuous`, `good_sup`, `endpoint_criterion`, `planar_global_bounds`, `cutoff_gt_five`, `candidate_six`, `six_dimension` and `gap_lower`. `endpoint_deep` reduces endpoint equality at any positive λ to nonnegativity at F for depths ≥ 3. `classification` assumes strict positivity at depth ≥ 3 at F for the given positive λ. `finite_reduction` and `gap_cells` assume the high-level strict estimate at F. With separate level and parameter cutoffs, `compact_cutoff` supplies the hypothesis of `gap_cells_of_level` for `compact_gap`. The finite-union proof uses `clear_rise`, `sign_polynomial`, `negative_cells`, `minimizer_cell` and `bounded_minimizer`. `uniform_reduction` combines the results under two strict estimates at depth ≥ 3. `bounded_strict` supplies the first. `gap_consequences` proves the last two conjuncts of C5. `critical_of_ranges` assumes the two equality ranges. In `Completion.lean`, `planar_uniform_positivity_and_gap` supplies both ranges for `planar_critical_dimension_large` by taking a cutoff at floor two. |
| 6, Corollary 4 | Quadratic range, string values and error criterion | `candidate_quadratic`, `above_quadratic_range` and the error results in Step 1. `quadratic_of_small` assumes F is a least upper bound throughout 0 < λ ≤ 3. `quadratic_strict` and `classification` give this hypothesis for `planar_quadratic_range`. For λ ≥ 1+√2 in either equality range apply `planar_critical_dimension_large` and nonemptiness from `planar_global_bounds` to substitute the critical dimension for F. |
| 7, scaling at a minimizer | Size of n, first two logarithmic terms and control of the remainder | Replaced by `minimizing_scale`, `minimizing_parameters`, `wave_control` and the contiguous-ratio argument below. These bound the slope directly for λ ≥ 100L and L ≥ 2. |
| 7, uniform approximation | Subsequence limit of H on circles | Replaced by `flat_estimate`, `exp_estimate`, `disk_threshold` and `wave_disk`. The approximating exponential may depend on the radius, level and λ. |
| 7, strict integral comparison | Phase and limiting gap | `half_period`, `phase_crossing` and `circle_limit` for the unit circle, real ρ and L ≥ 2. `left_error`, `right_error`, `circle_stability` and `uniform_circle` transfer strictness uniformly for ρ ∈ [0,C₀²]. |
| 7, saddle | Least positive stationary point and bound | `stationary_iff`, `first_stationary`, `saddle_disk` and `planar_circle_estimate`. The finer asymptotic estimate for the radius is replaced by the required upper bound with C₀ = 10000(L+1). |

## Step 5 for M = 3

At D = (λ+2)²+1, 0 < λ ≤ 3 and L ≥ 3, take w = min(6,L).
Now D ≤ 3λ+5+4w, so `exit_test` applies. The finite path recurrence
has a solution F by `path_exists`. For R between w and L use the scaled
rows in `Packing.quad`, multiplying each denominator and weight by 2U²
where λ = A/U, U > 0 (`quad_real`). With S = 15015,
`Packing.clear_step` gives the integer multiple Sʲς_{j+1} for 1 ≤ j ≤ 5.
`Packing.sweep_identity` clears consecutive denominators. With Dᵢ the
scaled denominator at distance i, `Packing.paths_identity` identifies
the intermediate polynomial with SᵈF_d ∏_{i<d}Dᵢ for d < w after at
least d iterations. `Packing.factors_identity` gives the factorial ratios.
`Packing.numerator_positive` uses these identities to infer a positive
exit sum from positivity of the numerator.

For L ≥ 6 take coordinates l, y, L−R and R−6 with λ = 3y/(1+y)
or use U = 1, A = 3 at the endpoint. `Packing.wide_interior` and
`Packing.wide_end` are integer tests with 224-bit digits and radix 13
for the first three exponents. For 3 ≤ L < 6, R = L. Replace the
shallow recurrence test by the same exit sum with w = L. At depths
3 and 4 start with spin 1 and use three additional scalar tests on
[0,3/2], [3/2,2], [2,3]. At depth 5 start with spin 0. Each
interval [a/2,b/2] uses λ = (a+by)/(2+2y) with y ≥ 0 and a separate
test at b/2. The tests in `Tests.lean` have 192-bit digits.
`Packing.eval_quad` and `Packing.quad_test` pass from a successful
test on the numerator minus one to strict positivity of the numerator.
`Packing.quad_region` implements the interval substitution.
`quadratic_strict` combines these results with the first-exit proof.

The certificates use integer substitution. `Packing.Packed.single`,
`add`, `neg` and `mul` track degree and absolute sum bounds.
`Packing.slot_inj` separates monomials. `Packing.signed_digits` uses
`digit_bit` and `high_bits` to read signs after offsetting each
coefficient by half the digit base. `Packing.Packed.check` collects
terms in each slot, then `Packing.Cert.sound` converts a successful
test into nonnegativity at nonnegative coordinates.

There is also a shorter three-row proof when 0 < λ ≤ 3/2.
`three_rows` clears the denominators directly for w = 3. Here
`Packing.strip_sign` uses 80-bit digits and `strip_positive` removes
the positive scale factors. `initial_strict`, `initial_dimension`
and `superstring_dimension` give the resulting positivity at F for
L ≥ 3, the least upper bound, and the value at 1.

## Step 5 at λ = 6

Here `candidate_six` gives F(6) = 163/3. Take w = min(12,L)
for L ≥ 3. When w = L the only coefficient outside the substituted
rows is h₀ = 1. Otherwise the bulk inequality is automatic since
163/3 ≤ 3·6 + 5 + 4·12. The scaled rows in `Packing.six`
have a common multiplier 6 by `six_real`. With S = 111546435,
`six_step` clears the factorial weights of displacements 1 through 11.
`Packing.paths_scaled` and `Packing.numerator_scaled` generalize the
six-row calculation to arbitrary widths and positive integral scales
with the required factorial identities.

For L ≥ 12 the variables are R−12, l and L−R.
`Packing.six_wide` uses 640-bit digits with exponent radix 49.
`Packing.six_test` and `Packing.six_high` turn the check into strict
positivity of the scaled numerator. For L = 3 through 11, R = L,
the checks in `SixShallow.lean` write l as a nonnegative variable
plus 7, 6, 5, 3, 2, 0, 0, 0, 0 respectively and check every smaller
natural spin separately. Then `six_strict` uses `exit_test` to
prove the sign at F(6) in every depth L ≥ 3. Applying `classification`
yields the least upper bound used in `six_dimension`. By `sup_mono`
and `planar_global_bounds`, `gap_lower` follows for every λ ≥ 6.

## Direct approximation for Step 7

Write P_b(z) = ₀F₁(b, z). For b ≥ 1, termwise differentiation and
subtraction give P_b′ = P_{b+1}/b and
P_b − P_{b+1} = z P_{b+2}/(b(b+1)) (`phi_deriv`, `phi_contiguous`).
For fixed z, `phi_close` bounds |P_b(z)−1| by 1/4 for b sufficiently
large. On |z| ≤ b²/4, backwards induction in unit steps gives P_b(z) ≠ 0
and |P_{b+1}(z)| ≤ 2|P_b(z)| (`phi_ratio_bound`). For 0 ≤ a ≤ b² and
|v| ≤ 1/4, two applications of the difference bound give

    |P_{b+1}(av)/P_b(av) − 1 + av/(b(b+1))| ≤ 12|v|².

This is `phi_ratio_error` with δ = |v|. Multiplication by a/b gives
`slope_control`. By `sinh_factorial` and `wave_phi`, the denominator in H
is P_{3/2}(v/4)ⁿ.

For L ≥ 2, λ ≥ 100L, n minimizing and l = n−1−2L take D = F(λ),
b = l+(D−1)/2, a = (n−1+λ)²/4 and B = n/90−(a/b)²/(b+1).
Then λ/10000 ≤ B ≤ 2λ. On |v| ≤ 1/4 the equation H′ = WH has
|W(v)−Bv| ≤ L+28λ|v|². Put r = C₀/√λ with C₀ > 0 and K = L+28C₀².
For λ large enough, r ≤ 1/4 and Kr ≤ 1/2. The function
G(v) = exp(−Bv²/2)H(v) satisfies |G′| ≤ K|G| on the closed r-disk.
Taking a point of maximum modulus and using the mean value inequality
from zero shows that the maximum is at most two. Thus |G−1| ≤ 2Kr.
For each 0 < R ≤ r the approximating trace is exp(ρ exp(2iφ)) with
ρ = BR²/2 ∈ [0,C₀²]. The error is at most exp(C₀²)·2Kr.

For C₀ = 10000(L+1), r W(r) ≥ Br²−Kr ≥ L. The real slope is continuous
along the radius, so t W(t) reaches L. The zeros of (t W(t)−L)H(t)
in [0,r] form a nonempty compact set excluding zero. At positive t in
this interval they are precisely the stationary points. Its minimum
is therefore also the least positive stationary point globally.

## Step 5 between 3 and 6

Write δ = λ−1, d = (19λ−5)/2 and Dₙ = 1+6λ+n+3δ²/n.
For 3 ≤ λ < 6 the error bound gives F ≤ d since
1+12δ² ≤ (7δ/2)² (`candidate_affine`). At n ≥ 7 with n ≥ 2δ,
d ≤ Dₙ by the factorization (n−2δ)(n−3δ/2) ≥ 0 (`affine_level`).
When n ≥ 7 and n < 2δ use Dₙ itself. This leaves n = 7, 8 or 9
and λ ≥ 4. At either auxiliary dimension the leading coefficient is
positive by `leading_pos`. Depth one is nonnegative by `depth_factor`.

At d, write δ = A/U with A = 2+5y and U = 1+y for y ≥ 0.
Multiply row numerators and denominators by 4U². For L ≥ 12 the
polynomial `Packing.affine` uses width 12 and independent variables
l, y, L−12, R−12. The packed test `Packing.affine_wide` subtracts one
before checking signs. For L from 2 through 11 take width L and R = L.
The respective spin shifts are 9, 7, 6, 5, 4, 3, 1, 0, 0 and 0.
Below the shift each spin has a separate test. At L = 2 and l = 4
split δ at 4, taking A = 2+4y or A = 4+5y. The interval maps include
the left endpoint and omit the right endpoint.

At Dₙ use A = 3+5y and multiply by 2nU². The polynomial
`Packing.point` uses width L and R = L. For n from 7 through 9,
there are seven pairs (n,L) with L ≥ 2 and 2L+1 ≤ n.
Theorems `affine_real` and `point_real` identify the scaled numerators.
The scale for the factorial weights in both calculations is 111546435.
Theorems `affine_strict` and `point_strict` apply `scaled_exit` to
give strict positivity at depths ≥ 2 in the indicated ranges.
For L ≥ 3 we have n ≥ 7. If F is strictly smaller than the auxiliary
dimension, `level_transfer` uses `lower_slice` there. If they coincide,
the test applies directly. This proves `middle_strict` and completes
`bounded_strict` with the two earlier calculations.

## Further reductions in Steps 2 and 4

In `Horizontal.lean` put w = az² for real a ≥ 0 and Re z > 0.
For b ≥ 1 the real part of z φ(b+1,w) times the conjugate of φ(b,w)
is positive, where the real part is taken after multiplication.
At large b use `phi_diff_bound`. The contiguous relation expresses that
real part as Re(z) times the squared modulus of φ(b+1,w) plus
a‖z‖²/(b(b+1)) times the same real expression at b+1. Descent proves
the sign. The derivative of the squared modulus on a horizontal line
is 4a/b times this expression. The theorem gives nondecreasing modulus
for horizontal coordinate x ≥ 0.

In `Extremes.lean`, for λ ≥ 1, n = l+2L+1 and D = F, `candidate_linear`
gives F ≤ 10λ+5. In `weight_expansion` the coefficient
3λ+5+4(L−p)−F is therefore at least −7λ for p ≤ L.
For 5n ≤ λ or for n ≤ 2l and 54λ ≤ l, `weight_margin` absorbs this
loss, using the square (2u−7)² in the spin estimate. Then
`weight_extreme` proves strict positivity of the row weights for
g < p ≤ L, and `strict_extreme` uses induction in (19).
Thus only 6 < λ < 5n and (2l < n or l < 54λ) need be considered
for depth ≥ 3 in the uniform problem. If N bounds the levels with
a nonpositive coefficient in that region, 5(N+1) bounds their maximum
scale strictly. Conversely an admissible cutoff at floor two bounds
those levels. This is the equivalence in `uniform_iff_bounded`.

## Step 4, Case 1a by normalization of the recurrence

The theorem `bounded_depth` in `Shallow.lean` gives a level threshold
N for each natural K. For all n ≥ N, all positive λ and every spin l
with n = l+2L+1 and 3 ≤ L ≤ K, the coefficient at F is strictly positive.
With `bounded_strict` and `strict_extreme`, it suffices to consider
6 < λ < 5n. If no such N exists, select a sequence with n tending to
infinity and pass to a subsequence with r = (λ−1)/n tending to t in [0,5].

Use dimensions of the form 7+n(2b₀−2). Thus b = nb₀+2−2L and κ = nk
with k = 1+r. Write B for the limit of b₀ and k₀ = 1+t.
In `ScaledRows.lean` scale hₚ to uₚ = hₚ/n^⌊p/d⌋ for d = 1 or 2.
Let x = 1/n. The recurrence is now
4p(b₀+x(p+1−2L))uₚ = Σ_{g<p} A_{p,g}u_g.
The function `scaledEntry` gives A, continuous at x = 0.
For d = 2 this normalization requires 3k² = 2b₀ to cancel a potentially
singular term at odd p and g = p−1. By `scaled_limit` each fixed row
converges to the solution at x = 0 when B > 0 and the initial row is
constant. The theorem `normalized_solution` in `Fixed.lean` connects
these normalized rows to partial waves via `project_series`.

* Outside 1/2 ≤ t ≤ 2/3 take b₀ = 1+19r/4. The dimension is (19λ−5)/2,
  eventually below Dₙ since 3k₀²−2B > 0. Use d = 1. The limiting solution
  is ((3k₀²−2B)/(12B))^p/p! by `ordinary_rows`.
* Inside the closed interval take b₀ = 3k²/2, giving Dₙ, and d = 2.
  Here 3 ≤ B ≤ 5. Write m = (2B−5)/45 and j = (10B−21)/945.
  In `LimitRows.lean`, the limit E_q at p = 2q is (m/(8B))^q/q!.
  At p = 2q+1 it is E_q times
  (L−1)/(3B)+q(−2(B+1)/(9B)+2j/(3m)).
  The even recurrence retains the step of length two with weight m.
  The odd recurrence also has a step of length one with weight
  4(L−1−2q(B+1))/3 and, for q ≥ 1, a step of length three with weight j.
  Theorem `pair_rows` checks this solution and `pair_positive` gives the
  required sign at p = L for L ≥ 2.

In either case `fixed_aux` gives eventual positivity at the auxiliary
dimension for each fixed L ≥ 2. Take the intersection for 2 ≤ L ≤ K.
Theorem `fixed_sequence` uses `level_transfer` to obtain the sign at F
for 3 ≤ L ≤ K. This contradicts the selected sequence.
Theorem `depth_criterion` now gives an equivalent form of the
uniform assertion. It suffices and is necessary that some K work for
strict positivity at F for every λ > 0, l ≥ 0 and L ≥ K, n = l+2L+1.

## Step 4, exclusion of small parameter to level ratios

Here λ > 6, n = l+2L+1 and D = F(λ). Write t = λ−1 and e = D−1−6λ.
The cost bound gives 0 ≤ e ≤ 7t/2. The identity `weight_split` separates
a spin quadratic, an increment depending on the length k = p−g of a
recurrence step, and a nonnegative term with factor L−1−g when g < p ≤ L.
Using the special estimate for k = 2 in `increment_bound`, `weight_window`
gives positive weights when (l−√3 t)² ≥ 30Lt. Thus `strict_window` proves
strict positivity there. In the complementary range, 1000t ≤ n implies
l² ≤ 36nt, the spin estimate used below.

Set J(k) = 4ᵏ/(2k)!, x = t/(100n), T = L−2t. Divide (19) by its diagonal
to write hₚ as a sum of W(p,g)h_g over g < p. The exact normalization
uses `jump_ratio` and `rowFactor`. For l² ≤ 36nt and 1000t ≤ n,
`row_estimates` proves T ≥ 10 and the following bounds for g < p ≤ L.

* For k ≥ 10, W(p,g) ≥ 2x J(k), by `long_gain` and `gain_div`.
* For p < T, W(p,g) > 0 by `weight_positive`.
* For p ≥ T−10, the absolute value of W(p,g) is at most 10⁶ x J(k),
  by `end_row_bound` and `bound_div`.

For sufficiently small x > 0, `cone_threshold` concludes h_L > 0.
Its induction uses the additional lower bound hₚ ≥ x Dₚ, where
Dₚ = ∑_{g+10 ≤ p} J(p−g)h_g. To control the last nine terms at
p ≥ T, take p−9 ≤ q < p. For g ≤ p−10, put k = p−g and j = q−g.
By `jump_threshold` with ε = 10⁻¹⁵, either x J(j) ≤ ε J(k) or
k ≥ 20 and J(j) ≤ ε J(10) J(k−10). In the second case the induction
bound and `distant_term` give h_{g+10} ≥ x J(10)h_g. Charging the
two sums to Dₚ at indices g and g+10 gives
x ∑_{g+10 ≤ p} J(q−g)h_g ≤ 2ε Dₚ (`shift_comparison`).
For the remaining indices g < q, use J(q−g) ≤ 2. Summing the bounds
on h_q gives 2·10⁶ ∑_{p−9 ≤ q < p} h_q ≤ Dₚ by `local_control`.
Thus short steps can lose at most x Dₚ, leaving the claimed lower
bound. For p ≥ T the term with g = 0 ensures Dₚ > 0.

Theorem `small_ratio` applies this argument to the series in `wave_rows`
and uses `project_series` and `project_extract` for the sign transfer.
It excludes Case 3 without sector asymptotics. Theorem `parameter_criterion`
combines the resulting bounded-interval cutoff with `uniform_iff_bounded`.

From failure of the uniform assertion, `depth_criterion` gives failures
at arbitrarily large depths. Theorem `obstruction` chooses those depths
tending to infinity and takes a converging subsequence of (t/n,L/n).
The limiting pair (u,v) satisfies 0 < u ≤ 5 and 0 ≤ v ≤ 1/2 by
`small_ratio`, `strict_extreme` and n = l+2L+1. The spin estimate
passes to (1−2v−√3 u)² ≤ 30vu via `limit_window`. In particular
if v = 0 then √3 u = 1.

## Step 4, Case 1b by a triangular recurrence

Write X for the squared contour variable. Let P be the hypergeometric
series with parameters κ and b, let S be the hyperbolic sine series in X
and put H = P/Sⁿ. For R = P′/P, the equation of P gives

    b R₀ = κ²/4,    (b+j+1) R_{j+1} = −[Xʲ]R².

Theorem `log_equation` obtains this in formal series. For b > 0 and
|R₀| ≤ b, `log_bound` uses the Catalan recursion to bound |Rⱼ| by
b times the jth Catalan number and hence by b·4ʲ. The same calculation
for S uses b = 3/2 and κ = 1. Put Z = X H′/H. For 0 < b ≤ 4n and
r = κ²/(4b) ≤ b, `wave_log` gives |Zⱼ| ≤ (3/2)n·4ʲ, Z₀ = 0 and

    Z₁ = r − n/6,
    Z₂ = n/90 − r²/(b+1),
    Z₃ = 2r³/((b+1)(b+2)) − n/945.

Set a = 2/25, A = 1+aX and yₚ = [Xᵖ]Aᵖ H A⁻ᴸ. Then y₀ = 1 and
y_L is exactly the desired coefficient. Theorem `tilted_product`
expands [Xᵖ]Aᵖ⁺¹ FG as the convolution of the diagonals
[Xⁱ]Aⁱ F and [Xʲ]Aʲ G. Applying this identity to the differentiated
series gives `diagonal_rows`

    p yₚ = ∑_{i=0}^{p−1} wᵢ y_{p−1−i},
    wᵢ = [Xⁱ⁺¹]Aⁱ⁺¹ Z − (L−1)aⁱ⁺¹.

In `thin_positive` assume L ≥ 2, 10²⁴ L ≤ n, 3.73n ≤ b,
b+2 ≤ 3.74n, 0 < κ ≤ 1.578n and Z₁ ≥ n(L−1)/(3b). Then
`thin_terms` gives r ≤ b, Z₁ ≥ (L−1)/12, Z₂ ≥ 3n/1000 and
Z₃ ≥ −n/2000. Thus w₀ > 0 and w₁,w₂ ≥ n/10⁵ by `tilt_start`.
Theorems `tilt_bound` and `tilt_tail` give wᵢ ≥ −n·16ⁱ⁺¹. With
U(p) = ∑_{i=0}^{p−1} 16ⁱ y_{p−1−i}, the proof of `three_term_dominance`
establishes yₚ > 0 and yₚ ≥ 10¹² U(p−1) for 1 ≤ p ≤ L by induction.
The theorem concludes y_L > 0. At p = q+3
the terms with i ≥ 3 contribute at least −n·16⁴ U(q) by
`buffer_lower`. The bound at q+1 absorbs this loss into w₁ y_{q+1}.

Take D = F(λ), λ > 6, L ≥ 3, n = l+2L+1 and 10²⁴ L ≤ n.
When 0.57734 ≤ (λ−1)/n ≤ 0.57736, `small_depth_strict` checks
these hypotheses using `first_lower`, `candidate_le` and
`planar_error_bounds`. Theorem `confined_ratio` puts us in that
interval if λ−1 ≤ 5n and (l−√3(λ−1))² < 30L(λ−1).
The cases outside it follow from `strict_extreme` or `strict_window`.
Together with `bounded_strict` for 0 < λ ≤ 6, this proves
`proportional_depth` for every positive λ.

## Real saddle in Case 2

Now let t be the limit of (λ−1)/n and v the limit of L/n along
the sequence in `interior_obstruction`. Put α = 3+√3, K = 1+t
and B = 1−2v+αt. Here 0 < t ≤ 5 and 0 < v ≤ 1/2. Theorem
`real_saddle` solves

    ψ(x) = √(B²+K²x²) − x cosh x / sinh x − αt = 0

between (1+αt−B)/K and (1+αt)/t by applying the intermediate
value theorem to ψ(x) sinh x.

For x > 0 write s = sinh x and c = cosh x. Successive derivative
tests in `hyperbolic_gap`, `hyperbolic_second`, `hyperbolic_first`
and `hyperbolic_slope` give

    xc−s > x³/3,    α(sc−x) < 2xs² + 2√3 x³/3.

For t ≥ 0, subtract (xc/s+αt)(sc−x) from K²xs² and multiply by s².
Using c²−s² = 1 and s ≥ x, the result strictly exceeds
x(ts²−√3 x²/3)². This proves `phase_numerator` and gives ψ′(x) > 0
at every positive root by `positive_saddle_slope`. Finally
`taylor_obstruction` combines the limiting ratios and this saddle
with `planar_taylor_sign`. The recurrence argument below excludes the underlying sequence
directly, so it does not require a saddle expansion.

## Step 4, Case 2 by triangular elimination

Suppose the uniform conclusion fails. By `interior_obstruction` we have a
sequence with λ > 6, n = l+2L+1 tending to infinity and c_l ≤ 0 at F.
The ratios (λ−1)/n and L/n tend to t and v with 0 < t ≤ 5 and
0 < v ≤ 1/2. Write d = 1−2v and α = 3+√3. The spin ratio tends to d,
and `dimension_limit` gives the limit αt for (F−1)/(2n).

Use the formal series H with constant term one in `wave_equation`.
Write its operator as V−Tθ−Wθ², where θ = 2X∂, W = S²,
V(0) = 0 and W(0) = 1. Fix
a ≥ 0 and A = 1+aX. Eliminate successive leading terms with the
polynomials X^g A^(L−1−g), 0 ≤ g < L. Each has leading term X^g
at zero and contributes nothing to degree L. For each row 1 ≤ p ≤ L,
allow a multiplier B with positive constant term. If the coefficient
of degree p after applying the operator and multiplying by B is positive
on every column g < p, then the next coefficient eliminated is positive.
Indeed, the diagonal entry is −B(0)(2p T(0)+4p²), with T(0) ≥ 0.
This gives `triangular_positive`, including positivity at degree L.

For a given row take B = A^(−(L−p+k+2)) P A², where P has
degree at most k, nonnegative coefficients and positive constant term.
The identity `column_action` clears the two powers of A from differentiation.
Write r = 1/n, q = 2(L−p)/n, j = p−g and Q = q+2(j−1)r.
Use finite ratios t' = (λ−1)/n, D = (F−1)/(2n), d' = l/n.
By `norm_column_eq`, the cleared column divided by n² is
N(Q) = `normColumn a t' D d' Q r`.
The following finite conditions suffice when 5r ≤ D ≤ 5t'.

* For 1 ≤ j ≤ k+2 require [X^j] A^(−(k+3−j)) P N(Q) > 0.
* For k+3 ≤ j ≤ k+7 require [X^j] P N(q) > 0.

For jumps j = p−g with 0 ≤ g < p ≤ L one has 0 ≤ q ≤ Q ≤ 1. In the second range `column_mono` allows
replacement of q by Q. Beyond it, `column_high` gives positivity of
all needed column coefficients at indices ≥ 8. Thus `row_high`
gives the sign for every index ≥ k+3. Multiplication by
A^(j−k−3) for longer jumps preserves the required sign, as proved
in `multiplier_entry`. Theorems `tested_quotient` and `tested_spin`
apply these tests to the series and to the spin coefficient.

### Checking the limit

At r = 0, use t, αt, d and any q ≥ 0 with q+d ≤ 1. The following
eight intervals specify a common a = h/1000 for all rows within
each interval. Either choice works at a shared endpoint.

| Range of t | h | Degree bound k |
| --- | --- | --- |
| (0,0.05] | 120 | 20 |
| [0.05,0.1] | 110 | 16 |
| [0.1,0.2] | 100 | 12 |
| [0.2,0.4] | 90 | 11 |
| [0.4,0.55] | 80 | 10 |
| [0.55,0.6] | 80 | 9 |
| [0.6,1] | 80 | 8 |
| [1,5] | 80 | 6 |

Within each interval the polynomial P can vary by box. The 239
`Stencil.verify_*` declarations give explicit integer coefficients in
y = aX. Linear programming guided the search for these lists.
Only the lists enter the kernel calculations.

To see what is checked, set J_i = 2·4^i/(a^i(2i+2)!),
R = i+1, and e = R(2R−1)/2 for i > 0, with e = 0 at i = 0.
Define U, V₁ and V₂ by their coefficients in y,

    U_i  = J_i (t(2+t)e − 2αtR + d(d+2αt) − 1_{i=0}),
    V₁_i = J_i (R+αt),
    V₂_i = J_i.

The normalized limiting column in y is

    (1+y)² U + 2q(1+y) V₁ − q² V₂.

The identities through k+7 use the common positive integer scale
(2(k+8))! h^(k+7) in `Stencil.factor_eq` and `Stencil.raw_eq`.
Theorem `Stencil.convolve_eq` accounts for P. The short jumps also
use the negative binomial coefficients in `Stencil.inv_tilt_coeff`
and `Stencil.test_eq`. Each resulting expression is a linear form
in 1, d(d+2αt), t(2+t)/2, αt, q, αtq and q². In some jump-one
tests we subtract a nonnegative multiple of (1−√3 t)² before
checking the sign.

Box endpoints have denominator 10¹². For a quadratic in a variable
on [l,u], the three tests substitute (l,l²), ((l+u)/2,lu), (u,u²)
for the variable and its square. These are the Bernstein coefficients
used by `Stencil.quad_interp`. Apply this to t and q, use both
endpoints of d by monotonicity of d(d+2αt), and bound α by adjacent
multiples of 10⁻²¹ via `Stencil.alpha_bounds`. The dependence on α
is affine after expanding the subtracted square using (√3)² = 3.
The tests allow zero for the t pairs containing zero and at d = 1.
Theorems `Stencil.along_q`, `Stencil.along_t`, `Stencil.along_d` and
`Stencil.box_pos` recover strict positivity at t > 0 and 0 ≤ d < 1.
Theorem `Stencil.check_spec` gives the row conditions. The subdivision
proofs in the eight band modules omit only boxes with q+d > 1
throughout, by `Stencil.vacant`. This proves `cover_all`.

### Returning to finite levels

For the chosen limit t,d take the common tilt given by `cover_all`.
Eventually 5r < D < 5t' since 0 < α < 5 and t > 0.
A nonpositive spin coefficient would force a failed row test
for some q in [0,1] with q+d' ≤ 1, by `tested_spin`.
Pass to a convergent subsequence of these q values. At its limit
the cover provides one k and P. The finitely many strict inequalities
persist by `norm_column_limit` and `checks_stable`, contradicting
failure along the subsequence. This proves `uniform_of_cover` under
the cover hypothesis and completes the first conjunct of
`planar_uniform_positivity_and_gap` using `cover_all`.
