module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Interpolation

/-!
# Factorial normalization and evaluation of each column
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

open PowerSeries Real Finset

theorem value_plus (x y : Form) (t q d : ℝ) :
    value (plus x y) t q d = value x t q d + value y t q d := by
  dsimp [value,plus]
  push_cast
  ring

theorem value_times (s : ℤ) (x : Form) (t q d : ℝ) :
    value (times s x) t q d = s * value x t q d := by
  dsimp [value,times]
  push_cast
  ring

theorem value_accumulate (f : ℕ → Form) (n : ℕ) (t q d : ℝ) :
    value (accumulate f n) t q d = ∑ i ∈ range n, value (f i) t q d := by
  induction n with
  | zero => simp [value,accumulate,zeroForm]
  | succ n ih => rw [accumulate,value_plus,ih,sum_range_succ]

def slope (h : ℕ) : ℝ := h/1000

theorem factor_eq {h k j : ℕ} (_hh : 0 < h) (hj : j ≤ k+7) :
    slope h ^ j * (factor h k j : ℝ) = mass h k * waveFactor j := by
  have hd : h^j*(2*(j+1)).factorial ∣ mass h k * 2 * 4000^j := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    unfold mass
    rw [mul_comm _ (h^_)]
    exact mul_dvd_mul (pow_dvd_pow h hj) (Nat.factorial_dvd_factorial (by omega))
  have he : (factor h k j : ℝ) * ((h:ℝ)^j*(2*(j+1)).factorial) =
      mass h k * 2 * (4000:ℝ)^j := by
    unfold factor
    exact_mod_cast Nat.div_mul_cancel hd
  unfold slope waveFactor
  rw [show 2*(j+1)-1=2*j+1 by omega,pow_succ,pow_mul,div_pow]
  rw [show (4000:ℝ)=1000*2^2 by norm_num,mul_pow] at he
  field_simp
  linarith only [he]

theorem base_eq (h k j : ℕ) (t q d : ℝ) :
    value (base h k j) t q d = factor h k j * entry t ((3+√3)*t) d 0 0 j := by
  dsimp [base,value,entry]
  split <;> push_cast
  · subst j
    push_cast
    ring
  ring

theorem outer_eq (h k j : ℕ) (t q d : ℝ) :
    value (outer h k j) t q d = factor h k j * entry t ((3+√3)*t) d q 0 j := by
  dsimp only [outer]
  rw [value_plus,base_eq]
  dsimp [value,entry]
  push_cast
  ring

theorem middle_eq (h k j : ℕ) (t q d : ℝ) :
    value (middle h k j) t q d = factor h k j * (entry t ((3+√3)*t) d q 0 j +
      entry t ((3+√3)*t) d 0 0 j + q*(q-2*0)) := by
  dsimp only [middle]
  rw [value_plus,value_times,base_eq]
  dsimp [value,entry]
  push_cast
  ring

theorem raw_eq {h k j : ℕ} (hh : 0 < h) (hj : j ≤ k+7) (t q d : ℝ) :
    slope h ^ j * value (raw h k j) t q d =
      mass h k * coeff j (normColumn (slope h) t ((3+√3)*t) d q 0) := by
  have hz : value zeroForm t q d = 0 := by simp [zeroForm,value]
  match j with
  | 0 =>
    simp only [raw,value_plus,outer_eq,show ¬1 ≤ 0 by decide, show ¬2 ≤ 0 by decide,
      ite_false,hz,add_zero,← mul_assoc,factor_eq hh hj]
    dsimp only [normColumn,normSymbol]
    rw [map_add (coeff _),map_add (coeff _),mul_assoc (C _) X,coeff_C_mul,coeff_zero_X_mul,
      mul_pow,← map_pow,mul_assoc (C (_^2)),coeff_C_mul,sq X,mul_assoc X,coeff_zero_X_mul,
      coeff_mk]
    ring
  | 1 =>
    simp only [raw,value_plus,outer_eq,show 1 ≤ 1 by decide, show ¬2 ≤ 1 by decide,
      ite_false,ite_true,hz,add_zero,middle_eq,Nat.sub_self,mul_add,← mul_assoc,
      factor_eq hh hj]
    have he := factor_eq (k:=k) hh (show 0 ≤ k+7 by omega)
    rw [pow_zero,one_mul] at he
    dsimp only [normColumn,normSymbol]
    rw [map_add (coeff _),map_add (coeff _),mul_assoc (C _) X,coeff_C_mul,
      coeff_succ_X_mul,mul_pow,← map_pow,mul_assoc (C (_^2)),coeff_C_mul,sq X,
      mul_assoc X,coeff_succ_X_mul,coeff_zero_X_mul]
    simp only [map_add (coeff _),coeff_C_mul,coeff_mk,he]
    ring
  | i+2 =>
    rw [raw,value_plus,value_plus,ite_eq_left (by omega),ite_eq_left (by omega),
      show i+2-1=i+1 by omega,Nat.add_sub_cancel,outer_eq,middle_eq,base_eq,
      normColumn_succ]
    have he := factor_eq (k:=k) hh (show i+1 ≤ k+7 by omega)
    have he' := factor_eq (k:=k) hh (show i ≤ k+7 by omega)
    rw [mul_add,← mul_assoc,factor_eq hh hj,mul_add,← mul_assoc _ (factor h k (i+1) : ℝ),
      ← mul_assoc _ (factor h k i : ℝ),pow_succ,mul_right_comm _ _ (factor h k (i+1) : ℝ),he,
      pow_succ,mul_right_comm _ _ (factor h k i : ℝ),mul_right_comm _ (slope h) (factor h k i : ℝ),he']
    ring

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
