# Critical dimension of planar string amplitudes

Lean 4 formalization of the [companion paper](https://mathdiscoveries.org/results/critical-dimension-of-planar-string-amplitudes) by Tyler B. Hughes.

For real λ > 0, the good dimensions are those D > 3 at which the monic
residues have nonnegative Gegenbauer coefficients at every level n ≥ 1
and every dimension in (3,D]. Their supremum is the critical dimension.
The library proves that this supremum belongs to the set, is nondecreasing
in λ and satisfies

```
3λ + 5 ≤ D_c(λ) ≤ F(λ) = 1 + 6λ + min_{M ∈ ℤ, M ≥ 3} (M + 3(λ−1)²/M).
```

At any minimizing level M the spin M−3 coefficient is zero at F(λ)
and negative above it. For every λ > 0 at F(λ), the coefficient of spin
n−5 at each level n ≥ 5 is positive except for the zero at λ = 2 and
n = 5 (`depth_two` in `DepthTwo.lean`). Equality in the upper bound is equivalent to
nonnegativity at F(λ) alone, for every level. By `endpoint_deep` it suffices
to test n = l+2L+1 with L ≥ 3.

The paper includes an earlier calculation in this project through parameter six. For 0 < λ ≤ 3, `quadratic_strict` and `classification` give equality
and the endpoint zero classification. The proof checks integer
polynomials for up to six recurrence rows using `decide +kernel`.
On 3 < λ < 6, a linear upper estimate for F and separate calculations at
levels 7, 8 and 9 allow another integer polynomial proof. See
`bounded_strict` and `bounded_dimension` for the combined result through
λ = 6. At λ = 6 a twelve-row calculation gives D_c(6) = 163/3. Monotonicity
then gives D_c(λ) ≥ max(163/3, 3λ+5) for all λ ≥ 6 (`gap_lower`).

The upper bound is attained for 0 < λ ≤ 6 and for all sufficiently
large λ. The proof produces no numerical threshold Λ. On 6 < λ < Λ
equality remains open. A finite set of levels suffices to decide
equality there, with no explicit bound on its size.

## Proofs

The library proves all twelve statements in `Challenge.lean`.
The names below are in `CriticalDimensionCheungHillmanRemmenPlanar`.

| Declaration | File | Subject |
| --- | --- | --- |
| `planar_critical_dimension_large` | Completion | Global upper bound and equality in the two ranges above |
| `planar_expansion` | Expansion | Positive normalization, unique expansion on the spin range and parity |
| `planar_minimizers` | Minimum | Attainment and possible ties |
| `planar_global_bounds` | Main | Bounds, monotonicity, endpoint criterion and depth-one signs |
| `planar_uniform_positivity_and_gap` | Completion | Uniform cutoff for every parameter floor above one, endpoint signs in the equality ranges and finite reduction in the gap |
| `planar_extra_zero` | Exceptional | The scalar zero at level five for λ = 2 and D = 17 |
| `planar_quadratic_range` | Quadratic | For λ > 0, D_c(λ) = (λ+2)²+1 exactly when λ ≤ 3, with values 10 at λ = 1 and 26 at λ = 3 |
| `planar_error_bounds` | Error | Error of F from its affine asymptote for λ ≥ 1+√2 |
| `planar_error_small` | Error | Effect of M ≥ 3 for 1 < λ < 1+√2 and transition of the unrestricted minimum |
| `planar_error_sharp` | Sharp | Exact failure interval of the strict reciprocal bound for λ > 1 |
| `planar_taylor_sign` | Sign | Positive proportionality to a Taylor coefficient for λ > 0, D > 3 and n = l+2L+1 |
| `planar_circle_estimate` | Semicircle | Strict integral comparison for fixed L ≥ 2, C₀ > 0, sufficiently large λ, all minimizing levels and 0 < R ≤ C₀/√λ, including the least positive stationary point for a suitable C₀ |

## Uniform positivity

Lean proves the gap conclusions given any admissible cutoff at parameter
floor two (`gap_consequences`). For every fixed K, `bounded_depth` proves strict
positivity at F for all λ > 0 and all depths 3 ≤ L ≤ K at sufficiently
large levels n = l+2L+1, with a threshold depending on K.
For λ > 6, `small_ratio` proves strict positivity at F for all spins of the
allowed parity whenever (λ−1)/n is sufficiently small, uniformly in n and λ.
Consequently, on each interval (6,B) with real B > 6, testing equality
needs only finitely many levels (`compact_cutoff` and `finite_reduction`).
The subset where equality fails is a finite union of intervals, allowing
singletons and the empty union (`compact_gap`).

For every λ > 0 and n = l+2L+1, `proportional_depth` proves strict
positivity at F(λ) when L ≥ 3 and 10²⁴ L ≤ n. The proof uses a
triangular change of variable and a Catalan bound on a logarithmic
derivative. Theorem `taylor_obstruction` reduces a possible failure of
uniform positivity to Taylor coefficients with nonpositive real parts along a sequence
where both L/n and (λ−1)/n have positive limits.

To exclude such a sequence, `uniform_of_cover` uses a different
multiplier for each row of the power series recurrence. Its limiting
inequalities are strict on the required domain. Theorem `cover_all`
establishes these inequalities with 239 rational boxes and integer
polynomials of degree at most 20. The kernel checks the integer tests,
and a compactness argument transfers them to the sequence. This
replaces the complex contour argument for the interior range.
See [BARRIERS.md](BARRIERS.md) for the scope of the result.

## Layout

The toolchain and Mathlib are both v4.35.0. The root imports the proof
modules and `Sanity.lean`. `Solution.lean` imports this root.
`Verify.lean` reports axioms for each declaration explicitly listed there.
`comparator.json` lists the twelve compared declarations.
`Challenge.lean` is a separate statement file with placeholder
proofs.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
Released under the Apache License 2.0.

## Prior Work and Antecedents

- **Clifford Cheung, Aaron Hillman, and Grant N. Remmen**, *"Uniqueness Criteria for the Virasoro-Shapiro Amplitude"* (`https://arxiv.org/abs/2408.03362`) — Defines the family used in planar_expansion. DOI 10.1103/PhysRevD.111.086034.
- **Gareth Mansfield and Marcus Spradlin** (2025), *"On Unitarity of the Hypergeometric Amplitude"* (`https://arxiv.org/abs/2409.09561`) — The depth-one upper bound follows by substitution. Lean proves planar_upper_bound by comparing polynomial coefficients directly. DOI 10.1007/JHEP02(2025)145.
- **Qi Chen and Yuan Yin**, *"Exact All-Level Positivity of the Bosonic Veneziano Amplitude"* (`https://arxiv.org/abs/2608.25183`) — The section on finitely many end rows adapts the recurrence method to the small-parameter range of planar_uniform_positivity_and_gap. The M = 3 certificate contributes to planar_quadratic_range. For 3 < λ < 6, middle_strict uses alternative recurrence certificates and dimension transfer. The function waveH in planar_taylor_sign and planar_circle_estimate extends the paper's generating-function representation at λ = 3, D = 26 (equations (10) and (11)) to all λ > 0 and D > 3.
- **Nima Arkani-Hamed, Lorenz Eberhardt, Yu-tin Huang, and Sebastian Mizera**, *"On Unitarity of Tree-Level String Amplitudes"* (`arXiv:2201.11575`) — The four-point positivity range through D = 6 at λ = 1 is included in the recurrence proof of planar_uniform_positivity_and_gap. DOI 10.1007/JHEP02(2022)197.
- **Clifford Cheung and Grant N. Remmen**, *"Stringy Dynamics from an Amplitudes Bootstrap"* (`arXiv:2302.12263`) — Numerical unitarity regions for a related bootstrap family. DOI 10.1103/PhysRevD.108.026011.
- **Konstantinos C. Rigatos**, *"On the positivity of the hypergeometric Veneziano amplitude"* (`arXiv:2310.12207`) — The upper bound D ≤ 26 at the common point λ = 3 follows here from planar_upper_bound and the M = 3 cost. DOI 10.1103/PhysRevD.109.086008.
- **Bo Wang**, *"Positivity of the Hypergeometric Coon Amplitude"* (`arXiv:2403.00906`) — Unitarity conditions for a related Coon deformation. DOI 10.1007/JHEP04(2024)143.
- **Clifford Cheung, Aaron Hillman, and Grant N. Remmen**, *"Bootstrap Principle for the Spectrum and Scattering of Strings"* (`arXiv:2406.02665`) — Bootstrap construction of string amplitudes. DOI 10.1103/PhysRevLett.133.251601.
- **N. Emil J. Bjerrum-Bohr and Christian Baadsgaard Jepsen**, *"Scattering on the Worldvolume: Amplitude Relations in Brower-Goddard String Models"* (`arXiv:2406.10176`) — Amplitude relations for worldvolume models. DOI 10.1103/PhysRevD.110.L081902.
- **Gareth Mansfield**, *"Positivity of the Veneziano Amplitude in Ten Dimensions"* (`arXiv:2502.20372`) — The four-point positivity result through D = 10 is recovered at λ = 1 by the recurrence proof of planar_uniform_positivity_and_gap. See also planar_quadratic_range. DOI 10.1007/JHEP07(2025)179.
- **Shota Komatsu and Pronobesh Maity**, *"Worldsheet for Generalized Veneziano Amplitudes"* (`arXiv:2511.16280`) — Worldsheet realizations of generalized amplitudes. DOI 10.1103/bplf-h1vx.
- **Jeffrey V. Backus**, *"Half-ladder partial waves for all $n,d$ with applications to string theory"* (`arXiv:2609.28617`) — Multiparticle partial waves with variable intercept.
- **Shi-Lin Wan, Ji-Yang Wang, and Shuang-Yong Zhou**, *"IR extremality and UV softness in string bootstrap"* (`arXiv:2610.27084`) — Extremality in string bootstrap problems.
- **Baptiste Guilleminot and Piotr Tourkine**, *Regge residues and a limit curve of zeros in meromorphic scattering amplitudes* (`arXiv:2612.21148`) — Large-order behavior of residues and their zeros.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
