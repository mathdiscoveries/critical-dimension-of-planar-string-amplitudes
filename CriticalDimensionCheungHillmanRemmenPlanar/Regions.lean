module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Evaluate
public import CriticalDimensionCheungHillmanRemmenPlanar.Wide
public import CriticalDimensionCheungHillmanRemmenPlanar.Tests

/-!
# From nonnegative coordinates to the entire quadratic interval
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

theorem quad_test {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    {w d k : ℕ} {X U A L R : Cert w d}
    (hp : (quad constant k X U A L R - 1).passes) :
    0 < quad Nat.cast k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
      (R.val x y z t) := by
  have h := Cert.sound _ hx hy hz ht hp
  change 0 ≤ (quad constant k X U A L R).val x y z t - ((1:ℕ):ℝ) at h
  rw [eval_quad,Nat.cast_one] at h
  exact zero_lt_one.trans_le (sub_nonneg.mp h)

theorem quad_region {a lo hi x L R : ℝ} {k : ℕ}
    (hl : lo ≤ 2*a) (hu : 2*a ≤ hi)
    (ht : ∀ y : ℝ, 0 ≤ y → 0 < quad Nat.cast k x (2*(1+y)) (lo+hi*y) L R)
    (he : 0 < quad Nat.cast k x 2 hi L R) :
    ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast k x U (a*U) L R := by
  rcases hu.eq_or_lt with h|h
  · exact ⟨2,by norm_num,by rw [show a*2 = hi by linarith]; exact he⟩
  let y := (2*a-lo)/(hi-2*a)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  have he' : y*(hi-2*a) = 2*a-lo := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  refine ⟨2*(1+y),by positivity,?_⟩
  rw [show a*(2*(1+y)) = lo+hi*y by linarith]
  exact ht y hy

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


theorem quad_wide {a x L R : ℝ} (ha : 0 < a) (hu : a ≤ 3) (hx : 0 ≤ x)
    (hr : 6 ≤ R) (hl : R ≤ L) :
    ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast 6 x U (a*U) L R := by
  have h (y : ℝ) (hy : 0 ≤ y) :
      0 < quad Nat.cast 6 x (1+y) (3*y) L R ∧ 0 < quad Nat.cast 6 x 1 3 L R := by
    have hz := sub_nonneg.mpr hl
    have ht := sub_nonneg.mpr hr
    have hi := quad_test hx hy hz ht wide_interior
    have he := quad_test hx hy hz ht wide_end
    simp only [add_val,mul_val,varX,varY,varZ,varT,val1,val3,val6, show 6+(R-6) = R by ring,show R+(L-R) = L by ring] at hi he
    exact ⟨hi,he⟩
  rcases hu.eq_or_lt with h'|h'
  · refine ⟨1,zero_lt_one,?_⟩
    rw [mul_one,h']
    exact (h 0 le_rfl).2
  let y := a/(3-a)
  have hy : 0 ≤ y := div_nonneg ha.le (sub_nonneg.mpr hu)
  have he : y*(3-a) = a := div_mul_cancel₀ _ (sub_pos.mpr h').ne'
  refine ⟨1+y,by positivity,?_⟩
  rw [show a*(1+y) = 3*y by linarith]
  exact (h y hy).1

theorem quad_3 {a : ℝ} (ha : 0 < a) (hu : a ≤ 3) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast 3 (l:ℝ) U (a*U) 3 3 := by
  cases l with
  | zero =>
    rw [Nat.cast_zero]
    by_cases h : 2*a ≤ 3
    ·
      apply quad_region (lo:=0) (hi:=3) (by linarith) (by linarith)
      · intro y hy
        simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
          quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_3_0_3_in
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_3_0_3_end
    by_cases h' : 2*a ≤ 4
    ·
      apply quad_region (lo:=3) (hi:=4) (by linarith) (by linarith)
      · intro y hy
        simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
          quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_3_3_4_in
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_3_3_4_end
    apply quad_region (lo:=4) (hi:=6) (by linarith) (by linarith)
    · intro y hy
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_3_4_6_in
    simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
      quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_3_4_6_end
  | succ j =>
    rw [Nat.cast_succ,add_comm (j:ℝ)]
    apply quad_region (lo:=0) (hi:=6) (by linarith) (by linarith)
    · intro y hy
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (Nat.cast_nonneg (α:=ℝ) j) hy (le_refl 0) (le_refl 0) test_3_0_6_in
    simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
      quad_test (Nat.cast_nonneg (α:=ℝ) j) (le_refl 0) (le_refl 0) (le_refl 0) test_3_0_6_end

theorem quad_4 {a : ℝ} (ha : 0 < a) (hu : a ≤ 3) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast 4 (l:ℝ) U (a*U) 4 4 := by
  cases l with
  | zero =>
    rw [Nat.cast_zero]
    by_cases h : 2*a ≤ 3
    ·
      apply quad_region (lo:=0) (hi:=3) (by linarith) (by linarith)
      · intro y hy
        simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
          quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_4_0_3_in
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_4_0_3_end
    by_cases h' : 2*a ≤ 4
    ·
      apply quad_region (lo:=3) (hi:=4) (by linarith) (by linarith)
      · intro y hy
        simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
          quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_4_3_4_in
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_4_3_4_end
    apply quad_region (lo:=4) (hi:=6) (by linarith) (by linarith)
    · intro y hy
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (le_refl 0) hy (le_refl 0) (le_refl 0) test_4_4_6_in
    simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
      quad_test (le_refl 0) (le_refl 0) (le_refl 0) (le_refl 0) test_4_4_6_end
  | succ j =>
    rw [Nat.cast_succ,add_comm (j:ℝ)]
    apply quad_region (lo:=0) (hi:=6) (by linarith) (by linarith)
    · intro y hy
      simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
        quad_test (Nat.cast_nonneg (α:=ℝ) j) hy (le_refl 0) (le_refl 0) test_4_0_6_in
    simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
      quad_test (Nat.cast_nonneg (α:=ℝ) j) (le_refl 0) (le_refl 0) (le_refl 0) test_4_0_6_end

theorem quad_5 {a : ℝ} (ha : 0 < a) (hu : a ≤ 3) (l : ℕ) :
    ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast 5 (l:ℝ) U (a*U) 5 5 := by
  apply quad_region (lo:=0) (hi:=6) (by linarith) (by linarith)
  · intro y hy
    simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
      quad_test (Nat.cast_nonneg (α:=ℝ) l) hy (le_refl 0) (le_refl 0) test_5_0_6_in
  simpa only [add_val,mul_val,varX,varY,varZ,varT,val0,val1,val2,val3,val4,val5,val6,zero_add] using
    quad_test (Nat.cast_nonneg (α:=ℝ) l) (le_refl 0) (le_refl 0) (le_refl 0) test_5_0_6_end

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
