module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Riccati

/-!
# Logarithmic coefficients of the wave quotient
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem log_terms {R : PowerSeries ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ j : ℕ, (b+j+1)*coeff (j+1) R = -coeff j (R*R)) :
    coeff 1 R = -(coeff 0 R)^2/(b+1) ∧
    coeff 2 R = 2*(coeff 0 R)^3/((b+1)*(b+2)) := by
  have hu := h 0
  have hv := h 1
  rw [coeff_zero_eq_constantCoeff_apply (R*R),map_mul,← coeff_zero_eq_constantCoeff_apply] at hu
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
  norm_num [Finset.sum_range_succ] at hu hv
  rw [coeff_zero_eq_constantCoeff_apply]
  constructor
  · field_simp
    linarith
  field_simp
  linear_combination (b+1)*hv - 2*constantCoeff R*hu

set_option maxHeartbeats 800000 in
theorem wave_log {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    {n : ℕ} (hb' : b ≤ 4*n) (hκ : κ^2/(4*b) ≤ b) :
    let r := κ^2/(4*b)
    ∃ Z : PowerSeries ℝ, euler (P*S⁻¹^n) = 2*Z*(P*S⁻¹^n) ∧
      constantCoeff Z = 0 ∧ coeff 1 Z = r-n/6 ∧
      coeff 2 Z = n/90-r^2/(b+1) ∧ coeff 3 Z = 2*r^3/((b+1)*(b+2))-n/945 ∧
      ∀ j : ℕ, |coeff j Z| ≤ (3/2)*n*4^j := by
  intro r
  have hs0 : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
  have hp0 : constantCoeff P = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hp]; simp [rise]
  obtain ⟨A,hA,hA',_⟩ := sinh_pair hs
  have hs' : euler (euler S)+C (2*(3/2:ℝ)-2)*euler S = C ((1:ℝ)^2)*(X*S) := by
    rw [hA,euler_sub,hA',hA,show 2*(3/2:ℝ)-2=1 by norm_num,one_pow,map_one]
    ring
  obtain ⟨R,hr,hr0,hr'⟩ := log_equation hp0 (phi_ode hb hp)
  obtain ⟨T,ht,ht0,ht'⟩ := log_equation hs0 hs'
  have hrz : coeff 0 R = r := by unfold r; field_simp; linarith
  have htz : coeff 0 T = 1/6 := by linarith
  obtain ⟨hr1,hr2⟩ := log_terms hb hr'
  obtain ⟨ht1,ht2⟩ := log_terms (by norm_num : (0:ℝ)<3/2) ht'
  refine ⟨X*(R-C (n:ℝ)*T),?_,by simp,?_,?_,?_,?_⟩
  · let H := P*S⁻¹^n
    have hS : S ≠ 0 := fun h => by simp [h] at hs0
    have he : H*S^n=P := by
      unfold H
      rw [mul_assoc,← mul_pow,mul_comm S⁻¹,PowerSeries.mul_inv_cancel S (by simp [hs0]),one_pow,mul_one]
    have hf := euler_pow S n
    rw [ht] at hf
    have hg := congrArg euler he
    rw [euler_mul,hr,← he] at hg
    change euler H = _ * H
    rw [map_natCast]
    apply mul_left_cancel₀ (mul_ne_zero hS (pow_ne_zero n hS))
    linear_combination S*hg - H*hf
  · rw [coeff_succ_X_mul,map_sub,coeff_C_mul,hrz,htz]; ring
  · rw [coeff_succ_X_mul,map_sub,coeff_C_mul,hr1,ht1,hrz,htz]; ring
  · rw [coeff_succ_X_mul,map_sub,coeff_C_mul,hr2,ht2,hrz,htz]; ring
  intro j
  cases j with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply]
    simp
  | succ j =>
    have hR := log_bound (R:=R) hb (by rw [hrz,abs_of_nonneg (by unfold r; positivity)]; exact hκ) hr' j
    have hT := log_bound (R:=T) (by norm_num : (0:ℝ)<3/2) (by rw [htz]; norm_num) ht' j
    rw [coeff_succ_X_mul,map_sub,coeff_C_mul,pow_succ]
    apply le_trans (abs_sub_le _ 0 _)
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    linarith [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_right hb' (show (0:ℝ) ≤ 4^j by positivity),
      show (0:ℝ) ≤ n*4^j by positivity]

end CriticalDimensionCheungHillmanRemmenPlanar
