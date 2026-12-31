module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.LineTest
public import CriticalDimensionCheungHillmanRemmenPlanar.Evaluate

/-!
# Interval certificates for the remaining small depths
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

theorem eval_affine {w d : ℕ} {x y z t : ℝ} (k : ℕ) (X U A L R : Cert w d) :
    (affine constant k X U A L R).val x y z t =
      affine Nat.cast k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
        (R.val x y z t) := by
  unfold affine
  apply eval_numerator
  intros
  rfl

theorem affine_test {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {w d k : ℕ} {X U A L R : Cert w d}
    (hp : (affine constant k X U A L R - 1).passes) :
    0 < affine Nat.cast k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
      (R.val x y z t) := by
  have h := Cert.sound _ hx hy hz ht hp
  change 0 ≤ (affine constant k X U A L R).val x y z t - ((1:ℕ):ℝ) at h
  rw [eval_affine,Nat.cast_one] at h
  exact zero_lt_one.trans_le (sub_nonneg.mp h)

theorem eval_point {w d : ℕ} {x y z t : ℝ} (m k : ℕ) (X U A L R : Cert w d) :
    (point constant m k X U A L R).val x y z t =
      point Nat.cast m k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
        (R.val x y z t) := by
  unfold point
  apply eval_numerator
  intros
  rfl

theorem point_test {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {w d m k : ℕ} {X U A L R : Cert w d}
    (hp : (point constant m k X U A L R - 1).passes) :
    0 < point Nat.cast m k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
      (R.val x y z t) := by
  have h := Cert.sound _ hx hy hz ht hp
  change 0 ≤ (point constant m k X U A L R).val x y z t - ((1:ℕ):ℝ) at h
  rw [eval_point,Nat.cast_one] at h
  exact zero_lt_one.trans_le (sub_nonneg.mp h)

variable {w d : ℕ} {x y z t : ℝ}

private theorem add_val (A B : Cert w d) :
    (A+B).val x y z t = A.val x y z t+B.val x y z t := rfl

private theorem mul_val (A B : Cert w d) :
    (A*B).val x y z t = A.val x y z t*B.val x y z t := rfl
private theorem val0 : (0 : Cert w d).val x y z t = (0:ℝ) := by
  change ((0:ℕ):ℝ) = 0
  norm_num

private theorem val1 : (1 : Cert w d).val x y z t = (1:ℝ) := by
  change ((1:ℕ):ℝ) = 1
  norm_num

private theorem val2 : (2 : Cert w d).val x y z t = (2:ℝ) := by
  change ((2:ℕ):ℝ) = 2
  norm_num

private theorem val3 : (3 : Cert w d).val x y z t = (3:ℝ) := by
  change ((3:ℕ):ℝ) = 3
  norm_num

private theorem val4 : (4 : Cert w d).val x y z t = (4:ℝ) := by
  change ((4:ℕ):ℝ) = 4
  norm_num

private theorem val5 : (5 : Cert w d).val x y z t = (5:ℝ) := by
  change ((5:ℕ):ℝ) = 5
  norm_num

private theorem val6 : (6 : Cert w d).val x y z t = (6:ℝ) := by
  change ((6:ℕ):ℝ) = 6
  norm_num


private theorem val7 : (7 : Cert w d).val x y z t = (7:ℝ) := by
  change ((7:ℕ):ℝ) = 7
  norm_num

private theorem val8 : (8 : Cert w d).val x y z t = (8:ℝ) := by
  change ((8:ℕ):ℝ) = 8
  norm_num

private theorem val9 : (9 : Cert w d).val x y z t = (9:ℝ) := by
  change ((9:ℕ):ℝ) = 9
  norm_num

private theorem val10 : (10 : Cert w d).val x y z t = (10:ℝ) := by
  change ((10:ℕ):ℝ) = 10
  norm_num

private theorem val11 : (11 : Cert w d).val x y z t = (11:ℝ) := by
  change ((11:ℕ):ℝ) = 11
  norm_num

private theorem val12 : (12 : Cert w d).val x y z t = (12:ℝ) := by
  change ((12:ℕ):ℝ) = 12
  norm_num

private theorem region {a lo hi : ℝ} (hl : lo ≤ a) (hu : a < hi) :
    ∃ y : ℝ, 0 ≤ y ∧ a*(1+y) = lo+hi*y := by
  let y := (a-lo)/(hi-a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have he : y*(hi-a) = a-lo := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  exact ⟨y,hy,by linarith⟩

theorem affine_high {a l L R : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (hl : 0 ≤ l)
    (hL : 12 ≤ L) (hr : 12 ≤ R) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 12 l U (a*U) L R := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  have h := affine_test hl hy (sub_nonneg.mpr hL) (sub_nonneg.mpr hr) affine_wide
  simpa only [add_val,mul_val,varY,varX,varZ,varT,val1,val2,val5,val12,
    show 12+(L-12) = L by ring,show 12+(R-12) = R by ring] using h

private theorem affine_2_0_2 :
    (affine constant 2 (0 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_1_2 :
    (affine constant 2 (1 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_2_2 :
    (affine constant 2 (2 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_3_2 :
    (affine constant 2 (3 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_4_2 :
    (affine constant 2 (4 : Cert 639 5) (1+varY) (2+4*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_4_4 :
    (affine constant 2 (4 : Cert 639 5) (1+varY) (4+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_5_2 :
    (affine constant 2 (5 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_6_2 :
    (affine constant 2 (6 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_7_2 :
    (affine constant 2 (7 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_8_2 :
    (affine constant 2 (8 : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

private theorem affine_2_9_2 :
    (affine constant 2 (9+varX : Cert 639 5) (1+varY) (2+5*varY) 2 2 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_2 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 2 (l:ℝ) U (a*U) 2 2 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 9
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_2_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_3_2
    · by_cases hu : a < 4
      · obtain ⟨z,hz,ez⟩ := region ha hu
        refine ⟨1+z,by positivity,?_⟩
        rw [ez]
        simpa only [add_val,mul_val,varY,Nat.cast_ofNat,val1,val2,val4] using
          affine_test (le_refl 0) hz (le_refl 0) (le_refl 0) affine_2_4_2
      obtain ⟨z,hz,ez⟩ := region (le_of_not_gt hu) ha'
      refine ⟨1+z,by positivity,?_⟩
      rw [ez]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,val1,val2,val4,val5] using
        affine_test (le_refl 0) hz (le_refl 0) (le_refl 0) affine_2_4_4
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_5_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_6_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val7] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_7_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val8] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_2_8_2
  have hj : (9:ℝ) ≤ l := by exact_mod_cast (by omega : 9 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val5,val9,show 9+((l:ℝ)-9) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_2_9_2

private theorem affine_3_0_2 :
    (affine constant 3 (0 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_1_2 :
    (affine constant 3 (1 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_2_2 :
    (affine constant 3 (2 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_3_2 :
    (affine constant 3 (3 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_4_2 :
    (affine constant 3 (4 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_5_2 :
    (affine constant 3 (5 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_6_2 :
    (affine constant 3 (6 : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

private theorem affine_3_7_2 :
    (affine constant 3 (7+varX : Cert 639 7) (1+varY) (2+5*varY) 3 3 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_3 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 3 (l:ℝ) U (a*U) 3 3 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 7
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_2_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_3_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_4_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_5_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_3_6_2
  have hj : (7:ℝ) ≤ l := by exact_mod_cast (by omega : 7 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val3,val5,val7,show 7+((l:ℝ)-7) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_3_7_2

private theorem affine_4_0_2 :
    (affine constant 4 (0 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_1_2 :
    (affine constant 4 (1 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_2_2 :
    (affine constant 4 (2 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_3_2 :
    (affine constant 4 (3 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_4_2 :
    (affine constant 4 (4 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_5_2 :
    (affine constant 4 (5 : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

private theorem affine_4_6_2 :
    (affine constant 4 (6+varX : Cert 639 9) (1+varY) (2+5*varY) 4 4 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_4 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 4 (l:ℝ) U (a*U) 4 4 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 6
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_2_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_3_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_4_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_4_5_2
  have hj : (6:ℝ) ≤ l := by exact_mod_cast (by omega : 6 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val4,val5,val6,show 6+((l:ℝ)-6) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_4_6_2

private theorem affine_5_0_2 :
    (affine constant 5 (0 : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

private theorem affine_5_1_2 :
    (affine constant 5 (1 : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

private theorem affine_5_2_2 :
    (affine constant 5 (2 : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

private theorem affine_5_3_2 :
    (affine constant 5 (3 : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

private theorem affine_5_4_2 :
    (affine constant 5 (4 : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

private theorem affine_5_5_2 :
    (affine constant 5 (5+varX : Cert 639 11) (1+varY) (2+5*varY) 5 5 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_5 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 5 (l:ℝ) U (a*U) 5 5 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 5
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_5_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_5_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_5_2_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_5_3_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val4,val5] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_5_4_2
  have hj : (5:ℝ) ≤ l := by exact_mod_cast (by omega : 5 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val5,show 5+((l:ℝ)-5) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_5_5_2

private theorem affine_6_0_2 :
    (affine constant 6 (0 : Cert 639 13) (1+varY) (2+5*varY) 6 6 - 1).passes := by
  decide +kernel

private theorem affine_6_1_2 :
    (affine constant 6 (1 : Cert 639 13) (1+varY) (2+5*varY) 6 6 - 1).passes := by
  decide +kernel

private theorem affine_6_2_2 :
    (affine constant 6 (2 : Cert 639 13) (1+varY) (2+5*varY) 6 6 - 1).passes := by
  decide +kernel

private theorem affine_6_3_2 :
    (affine constant 6 (3 : Cert 639 13) (1+varY) (2+5*varY) 6 6 - 1).passes := by
  decide +kernel

private theorem affine_6_4_2 :
    (affine constant 6 (4+varX : Cert 639 13) (1+varY) (2+5*varY) 6 6 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_6 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 6 (l:ℝ) U (a*U) 6 6 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 4
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_6_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_6_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_6_2_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val3,val5,val6] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_6_3_2
  have hj : (4:ℝ) ≤ l := by exact_mod_cast (by omega : 4 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val4,val5,val6,show 4+((l:ℝ)-4) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_6_4_2

private theorem affine_7_0_2 :
    (affine constant 7 (0 : Cert 639 15) (1+varY) (2+5*varY) 7 7 - 1).passes := by
  decide +kernel

private theorem affine_7_1_2 :
    (affine constant 7 (1 : Cert 639 15) (1+varY) (2+5*varY) 7 7 - 1).passes := by
  decide +kernel

private theorem affine_7_2_2 :
    (affine constant 7 (2 : Cert 639 15) (1+varY) (2+5*varY) 7 7 - 1).passes := by
  decide +kernel

private theorem affine_7_3_2 :
    (affine constant 7 (3+varX : Cert 639 15) (1+varY) (2+5*varY) 7 7 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_7 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 7 (l:ℝ) U (a*U) 7 7 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 3
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val5,val7] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_7_0_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val7] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_7_1_2
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val1,val2,val5,val7] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_7_2_2
  have hj : (3:ℝ) ≤ l := by exact_mod_cast (by omega : 3 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val3,val5,val7,show 3+((l:ℝ)-3) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_7_3_2

private theorem affine_8_0_2 :
    (affine constant 8 (0 : Cert 639 17) (1+varY) (2+5*varY) 8 8 - 1).passes := by
  decide +kernel

private theorem affine_8_1_2 :
    (affine constant 8 (1+varX : Cert 639 17) (1+varY) (2+5*varY) 8 8 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_8 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 8 (l:ℝ) U (a*U) 8 8 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  by_cases h : l < 1
  · interval_cases l
    · refine ⟨1+y,by positivity,?_⟩
      rw [he]
      simpa only [add_val,mul_val,varY,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,val0,val1,val2,val5,val8] using
        affine_test (le_refl 0) hy (le_refl 0) (le_refl 0) affine_8_0_2
  have hj : (1:ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val1,val2,val5,val8,show 1+((l:ℝ)-1) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_8_1_2

private theorem affine_9_0_2 :
    (affine constant 9 (0+varX : Cert 639 19) (1+varY) (2+5*varY) 9 9 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_9 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 9 (l:ℝ) U (a*U) 9 9 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val0,val1,val2,val5,val9,show 0+((l:ℝ)-0) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_9_0_2

private theorem affine_10_0_2 :
    (affine constant 10 (0+varX : Cert 639 21) (1+varY) (2+5*varY) 10 10 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_10 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 10 (l:ℝ) U (a*U) 10 10 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val0,val1,val2,val5,val10,show 0+((l:ℝ)-0) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_10_0_2

private theorem affine_11_0_2 :
    (affine constant 11 (0+varX : Cert 639 23) (1+varY) (2+5*varY) 11 11 - 1).passes := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem affine_low_11 {a : ℝ} (ha : 2 ≤ a) (ha' : a < 5) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast 11 (l:ℝ) U (a*U) 11 11 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varX,varY,val0,val1,val2,val5,val11,show 0+((l:ℝ)-0) = l by ring] using
    affine_test (sub_nonneg.mpr hj) hy (le_refl 0) (le_refl 0) affine_11_0_2

private theorem point_7_2 :
    (point constant 7 2 (2 : Cert 639 5) (1+varY) (3+5*varY) 2 2 - 1).passes := by
  decide +kernel

theorem point_low_7_2 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 7 2 (2:ℝ) U (a*U) 2 2 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val1,val2,val3,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_7_2

private theorem point_7_3 :
    (point constant 7 3 (0 : Cert 639 7) (1+varY) (3+5*varY) 3 3 - 1).passes := by
  decide +kernel

theorem point_low_7_3 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 7 3 (0:ℝ) U (a*U) 3 3 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val0,val1,val3,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_7_3

private theorem point_8_2 :
    (point constant 8 2 (3 : Cert 639 5) (1+varY) (3+5*varY) 2 2 - 1).passes := by
  decide +kernel

theorem point_low_8_2 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 8 2 (3:ℝ) U (a*U) 2 2 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val1,val2,val3,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_8_2

private theorem point_8_3 :
    (point constant 8 3 (1 : Cert 639 7) (1+varY) (3+5*varY) 3 3 - 1).passes := by
  decide +kernel

theorem point_low_8_3 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 8 3 (1:ℝ) U (a*U) 3 3 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val1,val3,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_8_3

private theorem point_9_2 :
    (point constant 9 2 (4 : Cert 639 5) (1+varY) (3+5*varY) 2 2 - 1).passes := by
  decide +kernel

theorem point_low_9_2 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 9 2 (4:ℝ) U (a*U) 2 2 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val1,val2,val3,val4,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_9_2

private theorem point_9_3 :
    (point constant 9 3 (2 : Cert 639 7) (1+varY) (3+5*varY) 3 3 - 1).passes := by
  decide +kernel

theorem point_low_9_3 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 9 3 (2:ℝ) U (a*U) 3 3 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val1,val2,val3,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_9_3

private theorem point_9_4 :
    (point constant 9 4 (0 : Cert 639 9) (1+varY) (3+5*varY) 4 4 - 1).passes := by
  decide +kernel

theorem point_low_9_4 {a : ℝ} (ha : 3 ≤ a) (ha' : a < 5) :
    ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast 9 4 (0:ℝ) U (a*U) 4 4 := by
  obtain ⟨y,hy,he⟩ := region ha ha'
  refine ⟨1+y,by positivity,?_⟩
  rw [he]
  simpa only [add_val,mul_val,varY,val0,val1,val3,val4,val5] using
    point_test (le_refl 0) hy (le_refl 0) (le_refl 0) point_9_4

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
