module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Catalan majorant for the logarithmic derivative of the hypergeometric factor
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

/-- Remove the factor X from the logarithmic derivative before taking
the coefficient convolution. -/
theorem log_equation {P : PowerSeries ℝ} {b k : ℝ}
    (h0 : constantCoeff P = 1)
    (he : euler (euler P) + C (2*b-2)*euler P = C (k^2)*(X*P)) :
    ∃ R : PowerSeries ℝ, euler P = 2*(X*R)*P ∧
      b*coeff 0 R = k^2/4 ∧ ∀ j : ℕ, (b+j+1)*coeff (j+1) R = -coeff j (R*R) := by
  let R := derivative P * P⁻¹
  have hP : P ≠ 0 := fun h => by simp [h] at h0
  have hd : euler P = 2*(X*R)*P := by
    unfold euler R
    rw [mul_assoc _ _ P,mul_assoc X,mul_assoc (derivative P),mul_comm _ P,
      PowerSeries.mul_inv_cancel P (by simp [h0]),mul_one]
    ring
  have hr : euler R + 2*C b*R + 2*X*(R*R) = C (k^2/2) := by
    apply mul_left_cancel₀ (show 2*X*P ≠ (0:PowerSeries ℝ) from
      mul_ne_zero (mul_ne_zero (by intro h; rw [show (2:PowerSeries ℝ)=1+1 by norm_num] at h; apply_fun constantCoeff at h; rw [map_add,map_one,map_zero] at h; norm_num at h) X_ne_zero) hP)
    have hdd : euler (euler P) =
        2*(2*X*R+X*euler R)*P+2*(X*R)*(2*(X*R)*P) := by
      rw [hd,euler_mul,euler_mul (2:PowerSeries ℝ),euler_mul X,euler_X,
        show euler 2 = 0 by simpa using euler_nat 2,hd]
      ring
    rw [hdd,hd,map_sub,map_mul C 2 b,map_ofNat] at he
    rw [show k^2/2=(k^2)*(1/2) by ring,map_mul]
    have h2 : 2*C ((1:ℝ)/2) = (1:PowerSeries ℝ) := by
      rw [← map_ofNat C 2,← map_mul]; norm_num
    linear_combination he - X*P*C (k^2)*h2
  refine ⟨R,hd,?_,?_⟩
  · apply_fun coeff 0 at hr
    rw [map_add,map_add,euler_coeff,mul_assoc (2:PowerSeries ℝ) (C b),two_mul (C b*R),map_add,coeff_C_mul,
      mul_assoc (2:PowerSeries ℝ) X,two_mul (X*(R*R)),map_add,coeff_zero_eq_constantCoeff_apply (X*_),
      coeff_zero_eq_constantCoeff_apply (C _)] at hr
    simp at hr
    rw [coeff_zero_eq_constantCoeff_apply]
    linarith
  intro j
  apply_fun coeff (j+1) at hr
  rw [map_add,map_add,euler_coeff,mul_assoc (2:PowerSeries ℝ) (C b),two_mul (C b*R),map_add,coeff_C_mul,
    mul_assoc (2:PowerSeries ℝ) X,two_mul (X*(R*R)),map_add,coeff_succ_X_mul,coeff_C,ite_eq_right (by omega)] at hr
  push_cast at hr
  linarith

theorem log_bound {R : PowerSeries ℝ} {b : ℝ} (hb : 0 < b) (h0 : |coeff 0 R| ≤ b)
    (h : ∀ j : ℕ, (b+j+1)*coeff (j+1) R = -coeff j (R*R)) (j : ℕ) :
    |coeff j R| ≤ b*4^j := by
  refine le_trans (b := b*(catalan j:ℝ)) ?_ ?_
  swap
  ·
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact_mod_cast (show catalan j ≤ 4^j by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow _))
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain _|j := j
    · simpa using h0
    apply le_of_mul_le_mul_left _ hb
    calc
      _ ≤ (b+j+1)*|coeff (j+1) R| :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (abs_nonneg _)
      _ = |coeff j (R*R)| := by rw [← abs_of_pos (show 0 < b+j+1 by positivity),← abs_mul,h,abs_neg]
      _ ≤ _ := by
        rw [coeff_mul,catalan_succ']
        push_cast
        rw [mul_sum,mul_sum]
        apply le_trans (abs_sum_le_sum_abs _ _)
        apply sum_le_sum
        rintro ⟨i,k⟩ hk
        have hh : i+k=j := mem_antidiagonal.mp hk
        rw [abs_mul]
        exact (mul_le_mul (ih i (by omega)) (ih k (by omega)) (abs_nonneg _)
          (by positivity)).trans (le_of_eq (by ring))

end CriticalDimensionCheungHillmanRemmenPlanar
