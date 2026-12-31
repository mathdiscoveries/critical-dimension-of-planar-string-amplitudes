module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Diagonal
public import CriticalDimensionCheungHillmanRemmenPlanar.Dominance

/-!
# Bounds for the transformed logarithmic coefficients
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem tilt_bound {Z : PowerSeries ℝ} {n : ℝ} (_hn : 0 < n)
    (hZ : ∀ j : ℕ, |coeff j Z| ≤ (3/2)*n*4^j) (m j : ℕ) :
    |coeff j (tilt (2/25)^m*Z)| ≤ (3/2)*n*4^j*2^m := by
  induction m generalizing j with
  | zero => simpa using hZ j
  | succ m ih =>
    rw [pow_succ',mul_assoc,pow_succ (2:ℝ)]
    cases j with
    | zero =>
      have h := ih 0
      simp only [coeff_zero_eq_constantCoeff_apply,map_mul,show constantCoeff (tilt (2/25))=1 by
        simp [tilt],one_mul] at h ⊢
      linarith [abs_nonneg (constantCoeff ((tilt (2/25))^m)*constantCoeff Z)]
    | succ j =>
      rw [tilted_succ]
      apply le_trans (abs_add_le _ _)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/25)]
      have h := ih (j+1)
      rw [pow_succ] at h ⊢
      linarith [ih j,abs_nonneg (coeff j (tilt (2/25)^m*Z))]

theorem tilt_tail {Z : PowerSeries ℝ} {n d : ℝ} (hn : 0 < n) (hd : d ≤ n)
    (hZ : ∀ j : ℕ, |coeff j Z| ≤ (3/2)*n*4^j) (i : ℕ) :
    -n*16^(i+1) ≤ coeff (i+1) (tilt (2/25)^(i+1)*Z) - d*(2/25)^(i+1) := by
  have h := (abs_le.mp (tilt_bound hn hZ (i+1) (i+1))).1
  rw [mul_assoc _ ((4:ℝ)^(i+1)),← mul_pow,show (4:ℝ)*2=8 by norm_num] at h
  have he : 2*8^(i+1) ≤ (16:ℝ)^(i+1) := by
    rw [show (16:ℝ)=2*8 by norm_num,mul_pow]
    gcongr
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ i+1 by omega))
  have he' : (2/25:ℝ)^(i+1) ≤ 8^(i+1)/2 := by
    have h1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/25) (by norm_num) (n:=i+1)
    have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show 1 ≤ i+1 by omega)
    linarith
  linarith only [h,mul_le_mul_of_nonneg_left he hn.le,mul_le_mul_of_nonneg_left he' hn.le,
    mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ (2/25)^(i+1))]

theorem tilt_start {Z : PowerSeries ℝ} {n d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (h0 : constantCoeff Z = 0) (h1 : d/12 ≤ coeff 1 Z)
    (h2 : n*3/1000 ≤ coeff 2 Z) (h3 : -n/2000 ≤ coeff 3 Z) :
    let w := fun i : ℕ => coeff (i+1) (tilt (2/25)^(i+1)*Z)-d*(2/25)^(i+1)
    0 < w 0 ∧ n/10^5 ≤ w 1 ∧ n/10^5 ≤ w 2 := by
  dsimp only
  norm_num [pow_succ' (tilt _),mul_assoc,tilted_succ,coeff_zero_eq_constantCoeff_apply,h0,tilt_nonzero]
  constructor
  · linarith
  constructor <;> linarith

end CriticalDimensionCheungHillmanRemmenPlanar
