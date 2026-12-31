module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Basis

/-!
# Pairing the outer roots of the monic planar product
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

/-- Degree m with the scale d independent of m, so peeling a pair preserves d. -/
def residue (d : ℝ) (m : ℕ) : ℝ[X] :=
  ∏ k ∈ range m, (X + C ((2 * ((k : ℝ) + 1) - (m + 1 : ℝ)) / d))

theorem residue_eval (lam x : ℝ) (m : ℕ) :
    (residue (m+lam) m).eval x = planarP lam (m+1) x := by
  simp [residue, eval_prod, planarP]

theorem pair_roots (d : ℝ) (m : ℕ) :
    residue d (m+2) = residue d m * X^2 - residue d m * C (((m:ℝ)+1)^2/d^2) := by
  rw [residue, prod_range_succ, prod_range_succ']
  have h (k : ℕ) : (2 * ((↑(k+1:ℕ) : ℝ) + 1) - (↑(m+2:ℕ) + 1 : ℝ)) / d =
      (2 * ((k : ℝ) + 1) - (m + 1 : ℝ)) / d := by push_cast; ring
  simp only [h]
  change (residue d m * _ * _) = _
  push_cast
  rw [show 2 * ((m:ℝ) + 1) - (m + 1) = m + 1 by ring,
    show 2 * ((0:ℝ) + 1) - (m + 2 + 1) = -(m + 1) by ring, neg_div, map_neg,
    ← div_pow, map_pow]
  ring

theorem residue_shape (d : ℝ) (m : ℕ) :
    (residue d m).coeff m = 1 ∧ (∀ j, m < j → (residue d m).coeff j = 0) ∧
    (∀ x, (residue d m).eval (-x) = (-1)^m * (residue d m).eval x) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [residue, coeff_one]; omega
  | one =>
    have he : residue d 1 = X := by norm_num [residue]
    rw [he]
    simp [coeff_X]
    omega
  | more m ih _ =>
    rw [pair_roots]
    refine ⟨?_, ?_, ?_⟩
    · rw [coeff_sub, coeff_mul_X_pow, coeff_mul_C, ih.1, ih.2.1 _ (by omega)]
      ring
    · intro j hj
      rw [coeff_sub, coeff_mul_X_pow', coeff_mul_C, ite_eq_left (by omega),
        ih.2.1 _ (by omega), ih.2.1 _ (by omega)]
      ring
    · intro x
      simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, ih.2.2, pow_add]
      ring

theorem residue_second (d : ℝ) (m : ℕ) :
    (residue d (m+2)).coeff m = -((m+3:ℝ)*(m+2)*(m+1)/6)/d^2 := by
  induction m using Nat.twoStepInduction with
  | zero | one =>
    rw [pair_roots, coeff_sub, coeff_mul_X_pow', coeff_mul_C, (residue_shape _ _).1]
    norm_num
    ring
  | more m ih _ =>
    rw [pair_roots d (m+2), coeff_sub, coeff_mul_X_pow, coeff_mul_C,
      (residue_shape _ _).1, ih]
    push_cast
    ring

theorem expansion_identity {lam D : ℝ} {m : ℕ} {c : ℕ → ℝ} :
    IsCoeffs lam D (m+1) c ↔ residue (m+lam) m =
      ∑ i ∈ range (m+1), C (c i) * basisPoly ((D-3)/2) i := by
  constructor
  · intro h
    apply Polynomial.funext
    intro x
    simpa only [residue_eval, eval_finsetSum, eval_mul, eval_C, basis_eval] using h x
  · intro h x
    rw [← residue_eval, h, eval_finsetSum]
    simp only [eval_mul, eval_C, basis_eval]

end CriticalDimensionCheungHillmanRemmenPlanar
