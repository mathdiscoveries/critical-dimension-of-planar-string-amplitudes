module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Triangular

/-!
# Column tests for a polynomial multiplier
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem high_tilt {a : ℝ} (ha : 0 ≤ a) {F : PowerSeries ℝ} {k : ℕ}
    (h : ∀ j : ℕ, k+3 ≤ j → 0 < coeff j F) (i : ℕ) (j : ℕ) (hj : k+3+i ≤ j) :
    0 < coeff j (tilt a^i*F) := by
  induction i generalizing j with
  | zero => rw [pow_zero,one_mul]; exact h _ (by omega)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ',mul_assoc,tilted_succ]
      exact add_pos_of_pos_of_nonneg (ih _ (by omega)) (mul_nonneg ha (ih _ (by omega)).le)

theorem multiplier_entry {V T W P : PowerSeries ℝ} {a : ℝ} (ha : 0 ≤ a)
    {p g L : ℕ} (hp : p ≤ L) (hg : g < p) (k : ℕ)
    (hs : p-g ≤ k+2 → 0 < coeff (p-g)
      ((tilt a)⁻¹^(k+3-(p-g))*(P*column V T W a g (L-1-g))))
    (hl : k+2 < p-g → ∀ j : ℕ, k+3 ≤ j → 0 < coeff j (P*column V T W a g (L-1-g))) :
    0 < coeff p (((tilt a)⁻¹^(L-p+k+2)*P*tilt a^2)*
      action V T W (X^g*tilt a^(L-1-g))) := by
  let A := tilt a
  have hu : A⁻¹*A=1 := PowerSeries.inv_mul_cancel A (tilt_nonzero _)
  rw [mul_assoc _ (tilt a^2),column_action,
    show (A⁻¹^(L-p+k+2)*P)*(X^g*A^(L-1-g)*column V T W a g (L-1-g)) =
      (A⁻¹^(L-p+k+2)*A^(L-1-g)*(P*column V T W a g (L-1-g)))*X^g by ring,
    coeff_mul_X_pow',ite_eq_left hg.le]
  by_cases h : p-g ≤ k+2
  · rw [show L-p+k+2=(k+3-(p-g))+(L-1-g) by omega,pow_add,mul_assoc _ (A⁻¹^(L-1-g)),
      ← mul_pow,hu,one_pow,mul_one]
    exact hs h
  rw [show A^(L-1-g)=A^(L-p+k+2)*A^(p-g-(k+3)) by rw [← pow_add]; congr 1; omega,
    ← mul_assoc (A⁻¹^(L-p+k+2)),
    ← mul_pow,hu,one_pow,one_mul]
  exact high_tilt ha (hl (by omega)) _ _ (by omega)

end CriticalDimensionCheungHillmanRemmenPlanar
