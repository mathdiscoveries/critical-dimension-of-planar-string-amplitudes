module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Series
public import CriticalDimensionCheungHillmanRemmenPlanar.Connection

/-!
# From the formal generating series to a spin coefficient
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

theorem extract_scaled {U : PowerSeries ℝ} (h0 : constantCoeff U = 1)
    (hu : X * derivative U = U + X*U - rescale 1 (exp ℝ)*U^2)
    {κ : ℝ} (hk : 0 < κ) (m : ℕ) :
    Polynomial.C (κ^m) * residue κ m =
    ∑ k ∈ range (m+1), Polynomial.C ((Nat.factorial m : ℝ) *
      (κ^k / (Nat.factorial k : ℝ) * coeff (m-k) (U^(m+1)))) * Polynomial.X^k := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, residue, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_pow]
  have hh : κ^m = ∏ _ ∈ range m, κ := by simp
  rw [hh, ← prod_mul_distrib]
  have hprod (k : ℕ) : κ*(x+(2*((k:ℝ)+1)-(m+1:ℝ))/κ) =
      κ*x+(2*((k:ℝ)+1)-(m+1:ℝ)) := by field_simp
  simp_rw [hprod]
  rw [← extract_product h0 hu, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  apply sum_congr rfl
  intro i _
  rw [scaled_exp_coeff, mul_pow]
  ring

theorem extract_coeff {S : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ : ℝ} (hk : 0 < κ) (l L p : ℕ) (hp : p ≤ L) :
    let m := l+2*L
    κ^m * (residue κ m).coeff (l+2*p) =
      (Nat.factorial m : ℝ) * (κ^(l+2*p) / (Nat.factorial (l+2*p) : ℝ) *
        coeff (L-p) (S⁻¹^(m+1))) := by
  have hc : constantCoeff S = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hs]
    simp
  let e := expand 2 (by decide) (R := ℝ)
  have he : e S * e (S⁻¹) = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel S (by simp [hc]), map_one]
  have h0 : constantCoeff (e (S⁻¹)) = 1 := by simp [e,constantCoeff_inv,hc]
  have ht := extract_scaled h0 (reciprocal_rule he (sinh_formal hs)) hk (l+2*L)
  dsimp only
  rw [← Polynomial.coeff_C_mul, ht, Polynomial.finsetSum_coeff, sum_eq_single (l+2*p)]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, ← map_pow,
      show l+2*L-(l+2*p) = 2*(L-p) by omega]
    simp only [e, coeff_expand_mul]
  · intro k _ hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · exact fun h => False.elim (h (mem_range.mpr (by omega)))

theorem project_series {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ : ℝ} (hk : 0 < κ) (μ : ℝ) (hμ : 0 < μ) (l L : ℕ)
    (hP : ∀ j, coeff j P = (κ^2/4)^j / (rise (μ+l+1) j * (Nat.factorial j : ℝ))) :
    let m := l+2*L
    κ^m * project μ 1 l m (residue κ m) =
      ((Nat.factorial m : ℝ) * κ^l / 2^l) * coeff L (P * S⁻¹^(m+1)) := by
  dsimp only
  rw [project, ← sum_subset (range_mono (by omega : L+1 ≤ l+2*L+1)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, mul_sum]
  · apply sum_congr rfl
    intro p hp
    have he := extract_coeff hs hk l L p (by simpa using hp)
    dsimp only at he
    rw [one_pow, mul_one, ← mul_div_assoc, ← mul_assoc, he, hP, pow_add,
      pow_mul, pow_add (2:ℝ) l, pow_mul, div_pow, show (2:ℝ)^2 = 4 by norm_num]
    dsimp only
    have hf : (Nat.factorial (l+2*p) : ℝ) ≠ 0 := by positivity
    have hr := rise_pos (by positivity : 0 < μ+l+1) p
    field_simp
  · intro p _ hp
    rw [(residue_shape κ _).2.1 (l+2*p) (by simp at hp; omega)]
    simp

end CriticalDimensionCheungHillmanRemmenPlanar
