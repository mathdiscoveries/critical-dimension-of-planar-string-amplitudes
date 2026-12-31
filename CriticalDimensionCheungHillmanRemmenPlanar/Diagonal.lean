module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First

/-!
# A triangular change of variable for the logarithmic derivative
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

/-- Linear factor used in the coordinate w = X / (1 + aX). -/
def tilt (a : ℝ) : PowerSeries ℝ := 1 + C a*X

theorem tilt_nonzero (a : ℝ) : constantCoeff (tilt a) ≠ 0 := by simp [tilt]

theorem tilted_succ (a : ℝ) (F : PowerSeries ℝ) (j : ℕ) :
    coeff (j+1) (tilt a*F) = coeff (j+1) F + a*coeff j F := by
  rw [tilt,add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul]

theorem tilt_high (a : ℝ) (m j : ℕ) (h : m < j) : coeff j (tilt a^m) = 0 := by
  induction m generalizing j with
  | zero => simp [show j ≠ 0 by omega]
  | succ m ih =>
    obtain _|j := j
    · omega
    rw [pow_succ',tilted_succ,ih (j+1) (by omega),ih j (by omega)]
    ring

theorem tilt_top (a : ℝ) (j : ℕ) : coeff j (tilt a^j) = a^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',tilted_succ,tilt_high a j (j+1) (Nat.lt_succ_self _),ih,pow_succ]; ring

/-- Remove the constant term in the new coordinate. -/
theorem tilt_split (a : ℝ) (F : PowerSeries ℝ) :
    ∃ G : PowerSeries ℝ, tilt a*F = C (constantCoeff F) + X*G := by
  have h : X ∣ tilt a*F - C (constantCoeff F) := X_dvd_iff.mpr (by simp [tilt])
  obtain ⟨G,hG⟩ := h
  exact ⟨G,by rw [← hG]; ring⟩

theorem tilted_product (a : ℝ) (F G : PowerSeries ℝ) (p : ℕ) :
    coeff p (tilt a^(p+1)*(F*G)) = ∑ i ∈ range (p+1),
      coeff i (tilt a^i*F)*coeff (p-i) (tilt a^(p-i)*G) := by
  induction p generalizing F with
  | zero => simp [tilt,coeff_zero_eq_constantCoeff_apply]
  | succ p ih =>
    obtain ⟨R,hR⟩ := tilt_split a F
    have he (j) : coeff (j+1) (tilt a^(j+1)*F) = coeff j (tilt a^j*R) := by
      rw [pow_succ,mul_assoc,hR,mul_add,map_add,mul_comm _ (C _),coeff_C_mul,
        tilt_high _ _ _ (Nat.lt_succ_self _),mul_zero,zero_add,mul_left_comm,coeff_succ_X_mul]
    rw [show tilt a^(p+1+1)*(F*G) =
        C (constantCoeff F)*(tilt a^(p+1)*G) + X*(tilt a^(p+1)*(R*G)) by
          rw [pow_succ,mul_assoc,← mul_assoc (tilt a) F,hR]; ring,
      map_add,coeff_C_mul,coeff_succ_X_mul,sum_range_succ',ih R,Nat.sub_zero,pow_zero,
      one_mul,coeff_zero_eq_constantCoeff_apply,add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [he,Nat.succ_sub_succ_eq_sub]

/-- The triangular change leaves the requested coefficient unchanged. -/
theorem diagonal_rows (a : ℝ) (H Z : PowerSeries ℝ) (hZ : euler H = 2*Z*H)
    (h0 : constantCoeff H = 1) (hz : constantCoeff Z = 0) (L : ℕ) :
    ∃ y : ℕ → ℝ, y 0 = 1 ∧ y L = coeff L H ∧
      ∀ p : ℕ, (p:ℝ)*y p = ∑ i ∈ range p,
        (coeff (i+1) (tilt a^(i+1)*Z) - (L-1:ℝ)*a^(i+1))*y (p-1-i) := by
  let A := tilt a
  let U := A⁻¹
  let G := H*U^L
  let F := Z-C ((L-1:ℝ)*a)*(X*U)
  have hu : A*U=1 := PowerSeries.mul_inv_cancel A (tilt_nonzero _)
  have hG : G*A^L=H := by unfold G; rw [mul_assoc,← mul_pow,mul_comm U,hu,one_pow,mul_one]
  have ha : euler A = 2*C a*X := by simp [A,tilt,euler]; ring
  have hd : A*euler G = 2*A*F*G-2*C a*X*G := by
    have he := congrArg euler hG
    rw [euler_mul,hZ,← hG] at he
    have hf := euler_pow A L
    rw [ha] at hf
    apply mul_left_cancel₀ (pow_ne_zero L (show A ≠ 0 from
      fun h => by rw [h,zero_mul] at hu; exact zero_ne_one hu))
    unfold F
    rw [map_mul,map_sub,map_natCast,map_one]
    linear_combination A*he - G*hf + 2*((L:PowerSeries ℝ)-1)*C a*X*G*A^L*hu
  refine ⟨fun p => coeff p (A^p*G),?_,?_,?_⟩
  · simp [G,U,A,tilt,coeff_zero_eq_constantCoeff_apply,h0]
  · dsimp only; rw [mul_comm,hG]
  intro p
  have he : euler (A^(p+1)*G) =
      2*A^(p+1)*(F*G) + C (2*(p:ℝ)*a)*X*(A^p*G) := by
    rw [euler_mul,pow_succ,show A^p*A*euler G=A^p*(A*euler G) by ring,hd]
    have hf := euler_pow A (p+1)
    rw [ha,Nat.cast_add,Nat.cast_one] at hf
    have hfp : euler (A^(p+1)) = ((p:PowerSeries ℝ)+1)*A^p*(2*C a*X) := by
      apply mul_left_cancel₀ (show A ≠ 0 from fun h => by rw [h,zero_mul] at hu; exact zero_ne_one hu)
      linear_combination hf
    rw [← pow_succ,hfp,map_mul,map_mul,map_natCast,map_ofNat]
    ring
  cases p with
  | zero => simp
  | succ p =>
    apply_fun coeff (p+1) at he
    rw [euler_coeff,show A^(p+1+1)*G=tilt a*(A^(p+1)*G) by rw [pow_succ',mul_assoc],
      tilted_succ,map_add,mul_assoc (2:PowerSeries ℝ),two_mul (A^(p+1+1)*(F*G)),map_add,← two_mul (coeff (p+1) _),tilted_product a F G (p+1),
      mul_assoc (C _),coeff_C_mul,coeff_succ_X_mul] at he
    have hf (i : ℕ) : coeff (i+1) (A^(i+1)*F) =
        coeff (i+1) (A^(i+1)*Z) - (L-1:ℝ)*a^(i+1) := by
      unfold F
      rw [mul_sub,map_sub,show A^(i+1)*(C ((L-1:ℝ)*a)*(X*U)) =
        C ((L-1:ℝ)*a)*(X*A^i) by rw [pow_succ]; linear_combination C ((L-1:ℝ)*a)*X*A^i*hu,
        coeff_C_mul,coeff_succ_X_mul,tilt_top,pow_succ]
      ring
    have hF : constantCoeff F = 0 := by simp [F,hz]
    rw [sum_range_succ',pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,hF,zero_mul,add_zero] at he
    simp only [Nat.succ_sub_succ_eq_sub,← show A = tilt a from rfl,hf,Nat.sub_zero] at he ⊢
    linarith

end CriticalDimensionCheungHillmanRemmenPlanar
