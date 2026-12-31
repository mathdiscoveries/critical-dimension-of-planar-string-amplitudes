module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Columns

/-!
# Positivity from a different multiplier at each row
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem euler_shift (p : ℕ) (F : PowerSeries ℝ) :
    euler (X^p*F) = X^p*(C (2*(p:ℝ))*F + euler F) := by
  rw [euler_mul,euler_monomial,map_mul,map_ofNat,map_natCast]
  ring

theorem action_lead (V T W B F : PowerSeries ℝ) (p : ℕ)
    (hv : constantCoeff V = 0) (hw : constantCoeff W = 1) :
    coeff p (B * action V T W (X^p*F)) =
      -(constantCoeff B)*(constantCoeff T*2*p+(2*(p:ℝ))^2)*constantCoeff F := by
  let R := C (2*(p:ℝ))*F + euler F
  have he (G : PowerSeries ℝ) : constantCoeff (euler G) = 0 := by simp [euler]
  rw [action,euler_shift,euler_shift,show
    B*(V*(X^p*F)-T*(X^p*R)-W*(X^p*(C (2*(p:ℝ))*R+euler R))) =
    (B*(V*F-T*R-W*(C (2*(p:ℝ))*R+euler R)))*X^p by ring]
  conv_lhs => arg 1; rw [← Nat.zero_add p]
  rw [coeff_mul_X_pow,coeff_zero_eq_constantCoeff_apply]
  simp only [R,map_mul,map_sub,map_add,hv,hw,he,constantCoeff_C]
  ring

/-- At stage p only the signs of the remaining rows are stored.
Their multipliers B need not agree. -/
theorem triangular_positive {V T W H : PowerSeries ℝ} {a : ℝ} {L : ℕ}
    (hv : constantCoeff V = 0) (ht : 0 ≤ constantCoeff T) (hw : constantCoeff W = 1)
    (h0 : constantCoeff H = 1) (hh : action V T W H = 0)
    (hB : ∀ p, 1 ≤ p → p ≤ L → ∃ B : PowerSeries ℝ, 0 < constantCoeff B ∧
      ∀ g : ℕ, g < p →
      0 < coeff p (B*action V T W (X^g*tilt a^(L-1-g)))) :
    0 < coeff L H := by
  have aux (p : ℕ) (hp : p ≤ L) : ∃ F : PowerSeries ℝ,
      coeff L (X^p*F) = coeff L H ∧ 0 < constantCoeff F ∧
      ∀ j : ℕ, p < j → j ≤ L → ∀ B : PowerSeries ℝ,
      (∀ g : ℕ, g < j → 0 < coeff j (B*action V T W (X^g*tilt a^(L-1-g)))) →
      coeff j (B*action V T W (X^p*F)) ≤ 0 := by
    induction p with
    | zero =>
      refine ⟨H,by simp,by rw [h0]; norm_num,?_⟩
      intros
      simp [hh]
    | succ p ih =>
      obtain ⟨F,hF,hf,hi⟩ := ih (by omega)
      let c := constantCoeff F
      have hdiv : X ∣ F-C c*tilt a^(L-1-p) := by
        rw [X_dvd_iff]
        simp [c,tilt]
      obtain ⟨G,hG⟩ := hdiv
      have he : X^p*F = C c*(X^p*tilt a^(L-1-p)) + X^(p+1)*G := by
        rw [pow_succ]
        linear_combination X^p*hG
      have hd (j : ℕ) (hj : p < j) (hj' : j ≤ L) (B : PowerSeries ℝ)
          (hb : ∀ g : ℕ, g < j → 0 < coeff j (B*action V T W (X^g*tilt a^(L-1-g)))) :
          coeff j (B*action V T W (X^(p+1)*G)) < 0 := by
        have h := hi j hj hj' B hb
        rw [he,action_add,action_const,mul_add,mul_left_comm B (C _),map_add,coeff_C_mul] at h
        linarith only [h,mul_pos (show 0 < c from hf) (hb p hj)]
      refine ⟨G,?_,?_,fun j hj hj' B hb => (hd j (by omega) hj' B hb).le⟩
      · rw [he,map_add,coeff_C_mul,mul_comm (X^p),coeff_mul_X_pow',ite_eq_left (by omega),
          tilt_high a _ _ (by omega),mul_zero,zero_add] at hF
        exact hF
      obtain ⟨B,hb,hb'⟩ := hB (p+1) (by omega) hp
      have h := hd _ (by omega) hp B hb'
      rw [action_lead V T W B G _ hv hw,neg_mul,neg_mul,neg_lt_zero] at h
      exact pos_of_mul_pos_right h (by positivity)
  obtain ⟨F,hF,hf,_⟩ := aux L le_rfl
  rw [← hF,mul_comm,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  exact hf

end CriticalDimensionCheungHillmanRemmenPlanar
