module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic inequalities for the limiting real saddle
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Real Set

theorem rise_from_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → 0 < deriv f x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hf.continuousOn
      (by rw [interior_Ici]; exact hd)
  exact h0 ▸ hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx.le hx

theorem hyperbolic_gap {x : ℝ} (hx : 0 < x) :
    x^3/3 < x*cosh x-sinh x := by
  apply sub_pos.mp
  refine rise_from_zero (f:=fun y => y*cosh y-sinh y-y^3/3) (by fun_prop) (by norm_num) ?_ hx
  intro y hy
  have h := (((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).sub
    (((hasDerivAt_id' y).pow 3).div_const 3)
  apply lt_of_lt_of_eq _ h.deriv.symm
  nlinarith [self_lt_sinh_iff.mpr hy]

theorem hyperbolic_second {x : ℝ} (hx : 0 < x) :
    0 < 2*x*(cosh x^2+sinh x^2)-2*(1+√3)*sinh x*cosh x+2*√3*x := by
  refine rise_from_zero (f:=fun y => 2*y*(cosh y^2+sinh y^2)-
    2*(1+√3)*sinh y*cosh y+2*√3*y) (by fun_prop) (by simp) ?_ hx
  intro y hy
  have s := hasDerivAt_sinh y
  have c := hasDerivAt_cosh y
  have i := hasDerivAt_id' y
  have h := (((i.const_mul 2).mul ((c.pow 2).add (s.pow 2))).sub
    ((s.const_mul (2*(1+√3))).mul c)).add (i.const_mul (2*√3))
  apply lt_of_lt_of_eq _ h.deriv.symm
  have h1 : sinh y < y*cosh y := by linarith [hyperbolic_gap hy,show 0 < y^3 by positivity]
  have h2 : √3 < 2 := by norm_num [Real.sqrt_lt' (by norm_num : (0:ℝ)<2)]
  have hs := sinh_pos_iff.mpr hy
  norm_num only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  linarith only [mul_lt_mul_of_pos_right h1 hs, mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hs),
    congrArg (fun a : ℝ => √3*a) (cosh_sq_sub_sinh_sq y)]

theorem hyperbolic_first {x : ℝ} (hx : 0 < x) :
    0 < 2*x*sinh x*cosh x-(2+√3)*sinh x^2+√3*x^2 := by
  refine rise_from_zero (f:=fun y => 2*y*sinh y*cosh y-(2+√3)*sinh y^2+√3*y^2)
    (by fun_prop) (by simp) ?_ hx
  intro y hy
  have s := hasDerivAt_sinh y
  have c := hasDerivAt_cosh y
  have i := hasDerivAt_id' y
  have h := ((((i.const_mul 2).mul s).mul c).sub
    ((s.pow 2).const_mul (2+√3))).add ((i.pow 2).const_mul (√3))
  apply lt_of_lt_of_eq _ h.deriv.symm
  norm_num only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  linarith only [hyperbolic_second hy]

theorem hyperbolic_slope {x : ℝ} (hx : 0 < x) :
    (3+√3)*(sinh x*cosh x-x) < 2*x*sinh x^2+2*√3*x^3/3 := by
  apply sub_pos.mp
  refine rise_from_zero (f:=fun y => 2*y*sinh y^2+2*√3*y^3/3-
    (3+√3)*(sinh y*cosh y-y)) (by fun_prop) (by simp) ?_ hx
  intro y hy
  have s := hasDerivAt_sinh y
  have c := hasDerivAt_cosh y
  have i := hasDerivAt_id' y
  have h := (((i.const_mul 2).mul (s.pow 2)).add
    (((i.pow 3).const_mul (2*√3)).div_const 3)).sub (((s.mul c).sub i).const_mul (3+√3))
  apply lt_of_lt_of_eq _ h.deriv.symm
  norm_num only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
  linarith only [hyperbolic_first hy,
    congrArg (fun a : ℝ => (3+√3)*a) (cosh_sq_sub_sinh_sq y)]

end CriticalDimensionCheungHillmanRemmenPlanar
