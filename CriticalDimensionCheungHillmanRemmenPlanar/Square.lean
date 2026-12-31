module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Euler

/-!
# Coefficients of the squared hyperbolic sine factor
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem square_coeff {S A : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (h₃ : A^2 = 1 + X*S^2) (j : ℕ) :
    coeff j (S*A) = (j+1:ℝ)*coeff j (S^2) ∧
    coeff j (X*S^2) = ((j:ℝ)+1)*(2*(j+1)-1)/2*coeff j (S^2) -
      coeff j (1 : PowerSeries ℝ)/2 ∧
    coeff j (S^2) = 2^(2*(j+1)-1) / (Nat.factorial (2*(j+1)) : ℝ) := by
  have hw (i : ℕ) : coeff i (S*A) = ((i:ℝ)+1)*coeff i (S^2) := by
    have h : euler (S^2) = (S*A-S^2)+(S*A-S^2) := by
      rw [sq,euler_mul,h₁]
      ring
    apply_fun coeff i at h
    simp only [euler_coeff, map_add, map_sub] at h
    linarith
  have ht (i : ℕ) : coeff i (X*S^2) = ((i:ℝ)+1)*(2*(i+1)-1)/2*coeff i (S^2) -
      coeff i (1 : PowerSeries ℝ)/2 := by
    have h : euler (S*A) = 1 + X*S^2 + X*S^2 - S*A := by
      rw [euler_mul,h₁,h₂]
      linear_combination h₃
    apply_fun coeff i at h
    simp only [euler_coeff, map_add, map_sub, hw] at h
    linarith
  refine ⟨hw j, ht j, ?_⟩
  induction j with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,hs]
    norm_num
  | succ j ih =>
    have h := ht (j+1)
    rw [coeff_succ_X_mul,ih,coeff_one,ite_eq_right (by omega)] at h
    rw [show 2*(j+1+1)-1 = (2*(j+1)-1)+1+1 by omega, pow_succ (2:ℝ),pow_succ (2:ℝ),
      show 2*(j+1+1) = 2*(j+1)+1+1 by omega,Nat.factorial_succ,
      Nat.factorial_succ (2*(j+1))]
    push_cast at h ⊢
    field_simp at h ⊢
    linarith

end CriticalDimensionCheungHillmanRemmenPlanar
