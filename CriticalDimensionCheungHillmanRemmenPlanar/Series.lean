module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Residue
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Tactic.LinearCombination

/-!
# Residue extraction by formal differentiation
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

theorem scaled_exp_coeff (x : ℝ) (k : ℕ) :
    coeff k (rescale x (exp ℝ)) = x^k / (Nat.factorial k : ℝ) := by
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

theorem scaled_exp_deriv (x : ℝ) :
    derivative (rescale x (exp ℝ)) = C x * rescale x (exp ℝ) := by
  ext k
  rw [coeff_derivative, coeff_C_mul, scaled_exp_coeff, scaled_exp_coeff, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- S is the formal series for sinh z / z in the variable v = z². -/
theorem sinh_formal {S : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ)) :
    let T := expand 2 (by decide) S
    X * derivative T + T + X*T = rescale 1 (exp ℝ) := by
  dsimp only
  ext k
  rw [map_add,map_add, scaled_exp_coeff, one_pow]
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, coeff_zero_X_mul, zero_add, add_zero, show 0 = 2*0 by rfl, coeff_expand_mul, hs]
    norm_num
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k = 2*j by omega, coeff_expand_mul, hs,
        coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2*j+1)]
      ring
    · rw [show k+1 = 2*(j+1) by omega, coeff_expand_mul, hs,
        coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ k), Nat.factorial_succ]
      have hk : (k:ℝ)+1 = 2*((j:ℝ)+1) := by exact_mod_cast (by omega : k+1=2*(j+1))
      push_cast
      rw [hk]
      field_simp
      ring

theorem reciprocal_rule {T U : PowerSeries ℝ} (hu : T*U = 1)
    (ht : X * derivative T + T + X*T = rescale 1 (exp ℝ)) :
    X * derivative U = U + X*U - rescale 1 (exp ℝ)*U^2 := by
  have hd := congrArg (fun a : PowerSeries ℝ => derivative a) hu
  simp only [Derivation.leibniz, smul_eq_mul, derivative_one] at hd
  rw [← ht]
  linear_combination X*U * hd - (X * derivative U - U - X*U) * hu

theorem extraction_step {U : PowerSeries ℝ}
    (hu : X * derivative U = U + X*U - rescale 1 (exp ℝ)*U^2)
    (x : ℝ) (m : ℕ) :
    ((m:ℝ)+1) * coeff (m+1) (rescale x (exp ℝ)*U^(m+2)) =
    (x+m) * coeff m (rescale (x-1) (exp ℝ)*U^(m+1)) := by
  let A := rescale (x-1) (exp ℝ)
  have hA : A * rescale 1 (exp ℝ) = rescale x (exp ℝ) := by
    unfold A
    rw [exp_mul_exp_eq_exp_add, sub_add_cancel]
  have he : X * derivative (A*U^(m+1)) =
      C ((m:ℝ)+1) * (A*U^(m+1)) + C (x+m) * (X*(A*U^(m+1))) -
      C ((m:ℝ)+1) * (rescale x (exp ℝ)*U^(m+2)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_pow,
      show derivative A = C (x-1)*A from scaled_exp_deriv _, ← hA, Nat.add_sub_cancel]
    push_cast
    simp only [map_add, map_sub, map_one, map_natCast]
    linear_combination A*((m:PowerSeries ℝ)+1)*U^m * hu
  apply_fun coeff (m+1) at he
  rw [coeff_succ_X_mul, coeff_derivative, map_sub, map_add, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_succ_X_mul] at he
  change _ = _ * coeff m (A*U^(m+1))
  linarith

theorem extract_product {U : PowerSeries ℝ} (h0 : constantCoeff U = 1)
    (hu : X * derivative U = U + X*U - rescale 1 (exp ℝ)*U^2)
    (m : ℕ) (x : ℝ) :
    (Nat.factorial m : ℝ) * coeff m (rescale x (exp ℝ)*U^(m+1)) =
      ∏ k ∈ range m, (x + (2*((k:ℝ)+1)-(m+1:ℝ))) := by
  induction m generalizing x with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, h0,
      ← coeff_zero_eq_constantCoeff_apply, scaled_exp_coeff]
    simp
  | succ m ih =>
    rw [Nat.factorial_succ, prod_range_succ]
    push_cast
    have hh (k : ℕ) : x+(2*((k:ℝ)+1)-(m+1+1:ℝ)) =
        (x-1)+(2*((k:ℝ)+1)-(m+1:ℝ)) := by ring
    simp_rw [hh]
    rw [← ih]
    linear_combination (Nat.factorial m : ℝ) * extraction_step hu x m

end CriticalDimensionCheungHillmanRemmenPlanar
