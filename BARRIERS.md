# Scope of the proof

All twelve compared statements have unconditional proofs. The library
uses no assumed sector expansion or floating-point error bound.
The limiting recurrence proof of uniform positivity uses compactness
twice, first for level and spin ratios and then for a row parameter.
It gives no numerical value of the cutoff C at parameter floor two.

For any such C, put Λ = max(6,C). On 6 < λ < Λ the proof gives

    max(163/3, 3λ+5) ≤ D_c(λ) ≤ F(λ).

Equality with F(λ) there is equivalent to nonnegativity at F(λ) for
levels 1 ≤ n < Λ and spins l ≥ 0 with l+5 ≤ n. The set of parameters
in the gap where equality fails is a finite union of intervals,
allowing points and the empty union. Whether it is empty remains open.
