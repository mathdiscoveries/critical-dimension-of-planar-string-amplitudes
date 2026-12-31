module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Square
public import CriticalDimensionCheungHillmanRemmenPlanar.Equation
public import CriticalDimensionCheungHillmanRemmenPlanar.Recurrence

/-!
# Extraction of the triangular recurrence for the formal quotient
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

theorem wave_rows {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    (n p : ℕ) :
    let H := P*S⁻¹^n
    4*p*(p+b-1)*coeff p H = ∑ g ∈ range p,
      (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
        recWeight n b κ g (p+1-(g:ℝ)) * coeff g H := by
  intro H
  obtain ⟨A,h₁,h₂,h₃⟩ := sinh_pair hs
  have h₄ : constantCoeff S ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hs]
    norm_num
  have hq : H*S^n = P := by
    rw [show H = P*S⁻¹^n from rfl, mul_assoc, ← mul_pow, mul_comm S⁻¹,
      PowerSeries.mul_inv_cancel S h₄, one_pow, mul_one]
  have he := wave_equation h₁ h₂ h₃ (fun h => h₄ (by rw [h,map_zero])) hq (phi_ode hb hp)
  apply_fun coeff p at he
  rw [map_add,map_add,map_zero,coeff_mul,coeff_mul p (euler H),coeff_mul p H] at he
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_add_distrib, euler_coeff,
    map_add (coeff _), map_sub (coeff _), coeff_C_mul] at he
  rw [sum_range_succ,Nat.sub_self] at he
  have hz := square_coeff hs h₁ h₂ h₃ 0
  have hw : coeff 0 (S^2) = 1 := by rw [hz.2.2]; norm_num
  rw [hz.1,hw,coeff_zero_X_mul,coeff_one,ite_eq_left rfl] at he
  rw [add_comm,add_eq_zero_iff_eq_neg] at he
  rw [← Finset.sum_neg_distrib] at he
  refine Eq.trans ?_ (Eq.trans he ?_)
  · simp only [Nat.cast_zero]
    ring
  · apply sum_congr rfl
    intro g hg
    have h := mem_range.mp hg
    obtain ⟨ha,hx,hw'⟩ := square_coeff hs h₁ h₂ h₃ (p-g)
    rw [ha,hx,hw',coeff_one,ite_eq_right (by omega),show p-g+1 = p+1-g by omega,
      Nat.cast_sub (by omega : g ≤ p)]
    unfold recWeight
    ring

end CriticalDimensionCheungHillmanRemmenPlanar
