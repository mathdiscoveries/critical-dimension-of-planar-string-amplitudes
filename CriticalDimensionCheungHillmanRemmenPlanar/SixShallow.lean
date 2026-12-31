module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.SixTest
public import CriticalDimensionCheungHillmanRemmenPlanar.Evaluate

/-!
# The shallow first-exit polynomials at λ = 6
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

theorem eval_six {w d : ℕ} (x y z t : ℝ) (k : ℕ) (X L R : Cert w d) :
    (six constant k X L R).val x y z t =
      six Nat.cast k (X.val x y z t) (L.val x y z t) (R.val x y z t) := by
  unfold six
  apply eval_numerator
  intros
  rfl

theorem six_test {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    {w d k : ℕ} {X L R : Cert w d}
    (hp : (six constant k X L R - 1).passes) :
    0 < six Nat.cast k (X.val x y z 0) (L.val x y z 0) (R.val x y z 0) := by
  have h := Cert.sound _ hx hy hz (le_refl 0) hp
  change 0 ≤ (six constant k X L R).val x y z 0 - ((1:ℕ):ℝ) at h
  rw [eval_six,Nat.cast_one] at h
  exact zero_lt_one.trans_le (sub_nonneg.mp h)

variable {w d : ℕ} {x y z t : ℝ}

private theorem six_val_add (A B : Cert w d) :
    (A+B).val x y z t = A.val x y z t+B.val x y z t := rfl

private theorem six_val0 : (0 : Cert w d).val x y z t = (0:ℝ) := by
  change ((0:ℕ):ℝ) = 0
  norm_num

private theorem six_val1 : (1 : Cert w d).val x y z t = (1:ℝ) := by
  change ((1:ℕ):ℝ) = 1
  norm_num

private theorem six_val2 : (2 : Cert w d).val x y z t = (2:ℝ) := by
  change ((2:ℕ):ℝ) = 2
  norm_num

private theorem six_val3 : (3 : Cert w d).val x y z t = (3:ℝ) := by
  change ((3:ℕ):ℝ) = 3
  norm_num

private theorem six_val4 : (4 : Cert w d).val x y z t = (4:ℝ) := by
  change ((4:ℕ):ℝ) = 4
  norm_num

private theorem six_val5 : (5 : Cert w d).val x y z t = (5:ℝ) := by
  change ((5:ℕ):ℝ) = 5
  norm_num

private theorem six_val6 : (6 : Cert w d).val x y z t = (6:ℝ) := by
  change ((6:ℕ):ℝ) = 6
  norm_num

private theorem six_val7 : (7 : Cert w d).val x y z t = (7:ℝ) := by
  change ((7:ℕ):ℝ) = 7
  norm_num

private theorem six_val8 : (8 : Cert w d).val x y z t = (8:ℝ) := by
  change ((8:ℕ):ℝ) = 8
  norm_num

private theorem six_val9 : (9 : Cert w d).val x y z t = (9:ℝ) := by
  change ((9:ℕ):ℝ) = 9
  norm_num

private theorem six_val10 : (10 : Cert w d).val x y z t = (10:ℝ) := by
  change ((10:ℕ):ℝ) = 10
  norm_num

private theorem six_val11 : (11 : Cert w d).val x y z t = (11:ℝ) := by
  change ((11:ℕ):ℝ) = 11
  norm_num

private theorem six_val12 : (12 : Cert w d).val x y z t = (12:ℝ) := by
  change ((12:ℕ):ℝ) = 12
  norm_num

theorem six_high {l L R : ℝ} (hl : 0 ≤ l) (hr : 12 ≤ R) (hu : R ≤ L) :
    0 < six Nat.cast 12 l L R := by
  have h := six_test (sub_nonneg.mpr hr) hl (sub_nonneg.mpr hu) six_wide
  simpa only [six_val_add,varY,varX,varZ,six_val12,show 12+(R-12) = R by ring,
    show R+(L-R) = L by ring] using h

private theorem six_3_0 :
    (six constant 3 (0 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_1 :
    (six constant 3 (1 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_2 :
    (six constant 3 (2 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_3 :
    (six constant 3 (3 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_4 :
    (six constant 3 (4 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_5 :
    (six constant 3 (5 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_6 :
    (six constant 3 (6 : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

private theorem six_3_7 :
    (six constant 3 (7+varX : Cert 639 7) 3 3 - 1).passes := by
  decide +kernel

theorem six_low_3 (l : ℕ) : 0 < six Nat.cast 3 (l:ℝ) 3 3 := by
  by_cases h : l < 7
  · interval_cases l
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val0,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_0
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val1,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_1
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val2,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_2
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val3,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_3
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val4,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_4
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val5,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_5
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val6,six_val3] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_3_6
  have hj : (7:ℝ) ≤ l := by exact_mod_cast (by omega : 7 ≤ l)
  simpa only [six_val_add,six_val7,six_val3,varX,show 7+((l:ℝ)-7) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_3_7

private theorem six_4_0 :
    (six constant 4 (0 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_1 :
    (six constant 4 (1 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_2 :
    (six constant 4 (2 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_3 :
    (six constant 4 (3 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_4 :
    (six constant 4 (4 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_5 :
    (six constant 4 (5 : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

private theorem six_4_6 :
    (six constant 4 (6+varX : Cert 639 9) 4 4 - 1).passes := by
  decide +kernel

theorem six_low_4 (l : ℕ) : 0 < six Nat.cast 4 (l:ℝ) 4 4 := by
  by_cases h : l < 6
  · interval_cases l
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val0,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_0
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val1,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_1
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val2,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_2
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val3,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_3
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val4,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_4
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val5,six_val4] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_4_5
  have hj : (6:ℝ) ≤ l := by exact_mod_cast (by omega : 6 ≤ l)
  simpa only [six_val_add,six_val6,six_val4,varX,show 6+((l:ℝ)-6) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_4_6

private theorem six_5_0 :
    (six constant 5 (0 : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

private theorem six_5_1 :
    (six constant 5 (1 : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

private theorem six_5_2 :
    (six constant 5 (2 : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

private theorem six_5_3 :
    (six constant 5 (3 : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

private theorem six_5_4 :
    (six constant 5 (4 : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

private theorem six_5_5 :
    (six constant 5 (5+varX : Cert 639 11) 5 5 - 1).passes := by
  decide +kernel

theorem six_low_5 (l : ℕ) : 0 < six Nat.cast 5 (l:ℝ) 5 5 := by
  by_cases h : l < 5
  · interval_cases l
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val0,six_val5] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_5_0
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val1,six_val5] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_5_1
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val2,six_val5] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_5_2
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val3,six_val5] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_5_3
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val4,six_val5] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_5_4
  have hj : (5:ℝ) ≤ l := by exact_mod_cast (by omega : 5 ≤ l)
  simpa only [six_val_add,six_val5,six_val5,varX,show 5+((l:ℝ)-5) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_5_5

private theorem six_6_0 :
    (six constant 6 (0 : Cert 639 13) 6 6 - 1).passes := by
  decide +kernel

private theorem six_6_1 :
    (six constant 6 (1 : Cert 639 13) 6 6 - 1).passes := by
  decide +kernel

private theorem six_6_2 :
    (six constant 6 (2 : Cert 639 13) 6 6 - 1).passes := by
  decide +kernel

private theorem six_6_3 :
    (six constant 6 (3+varX : Cert 639 13) 6 6 - 1).passes := by
  decide +kernel

theorem six_low_6 (l : ℕ) : 0 < six Nat.cast 6 (l:ℝ) 6 6 := by
  by_cases h : l < 3
  · interval_cases l
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val0,six_val6] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_6_0
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val1,six_val6] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_6_1
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val2,six_val6] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_6_2
  have hj : (3:ℝ) ≤ l := by exact_mod_cast (by omega : 3 ≤ l)
  simpa only [six_val_add,six_val3,six_val6,varX,show 3+((l:ℝ)-3) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_6_3

private theorem six_7_0 :
    (six constant 7 (0 : Cert 639 15) 7 7 - 1).passes := by
  decide +kernel

private theorem six_7_1 :
    (six constant 7 (1 : Cert 639 15) 7 7 - 1).passes := by
  decide +kernel

private theorem six_7_2 :
    (six constant 7 (2+varX : Cert 639 15) 7 7 - 1).passes := by
  decide +kernel

theorem six_low_7 (l : ℕ) : 0 < six Nat.cast 7 (l:ℝ) 7 7 := by
  by_cases h : l < 2
  · interval_cases l
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val0,six_val7] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_7_0
    · simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,six_val1,six_val7] using
        six_test (le_refl 0) (le_refl 0) (le_refl 0) six_7_1
  have hj : (2:ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
  simpa only [six_val_add,six_val2,six_val7,varX,show 2+((l:ℝ)-2) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_7_2

private theorem six_8_0 :
    (six constant 8 (0+varX : Cert 639 17) 8 8 - 1).passes := by
  decide +kernel

theorem six_low_8 (l : ℕ) : 0 < six Nat.cast 8 (l:ℝ) 8 8 := by
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  simpa only [six_val_add,six_val0,six_val8,varX,show 0+((l:ℝ)-0) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_8_0

private theorem six_9_0 :
    (six constant 9 (0+varX : Cert 639 19) 9 9 - 1).passes := by
  decide +kernel

theorem six_low_9 (l : ℕ) : 0 < six Nat.cast 9 (l:ℝ) 9 9 := by
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  simpa only [six_val_add,six_val0,six_val9,varX,show 0+((l:ℝ)-0) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_9_0

private theorem six_10_0 :
    (six constant 10 (0+varX : Cert 639 21) 10 10 - 1).passes := by
  decide +kernel

theorem six_low_10 (l : ℕ) : 0 < six Nat.cast 10 (l:ℝ) 10 10 := by
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  simpa only [six_val_add,six_val0,six_val10,varX,show 0+((l:ℝ)-0) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_10_0

private theorem six_11_0 :
    (six constant 11 (0+varX : Cert 639 23) 11 11 - 1).passes := by
  decide +kernel

theorem six_low_11 (l : ℕ) : 0 < six Nat.cast 11 (l:ℝ) 11 11 := by
  have hj : (0:ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
  simpa only [six_val_add,six_val0,six_val11,varX,show 0+((l:ℝ)-0) = l by ring] using
    six_test (sub_nonneg.mpr hj) (le_refl 0) (le_refl 0) six_11_0

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
