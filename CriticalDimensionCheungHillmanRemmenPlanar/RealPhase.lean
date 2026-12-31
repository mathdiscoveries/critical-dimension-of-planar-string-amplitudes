module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Curvature
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Existence and nondegeneracy of the limiting real saddle in the interior regime
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Real

/-- The numerator governing the slope at a root of the saddle equation.
Completing a square avoids a numerical test near the critical ratio. -/
theorem phase_numerator {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (x*cosh x/sinh x+(3+√3)*t)*(sinh x*cosh x-x) < (1+t)^2*x*sinh x^2 := by
  have hs := sinh_pos_iff.mpr hx
  have h1 := mul_lt_mul_of_pos_left (hyperbolic_gap hx) hs
  have h2 := mul_le_mul_of_nonneg_left (self_lt_sinh_iff.mpr hx).le
    (show 0 ≤ x^3/3 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hyperbolic_slope hx).le
    (show 0 ≤ t*sinh x^2 by positivity)
  have h4 := sq_nonneg (t*sinh x^2-√3*x^2/3)
  have h6 : x*(x*cosh x/sinh x-1) =
      x*sinh x^2-(x*cosh x/sinh x)*(sinh x*cosh x-x) := by
    field_simp
    linear_combination sinh x*(cosh_sq_sub_sinh_sq x)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (sinh x))
  have h7 := mul_nonneg hx.le h4
  have h8 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h9 : x^5/3 < x*(x*cosh x/sinh x-1)*sinh x^2 := by
    field_simp
    linarith only [h1,h2]
  rw [h6] at h9
  linarith only [h9,h3,h7,congrArg (fun z : ℝ => x^5*z) h8]

/-- Equation (7) after division by the level and multiplication by x.
The derivative is positive at every positive solution of the limiting equation. -/
theorem positive_saddle_slope {B t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x)
    (he : √(B^2+(1+t)^2*x^2) = x*cosh x/sinh x+(3+√3)*t) :
    0 < deriv (fun r : ℝ => √(B^2+(1+t)^2*r^2)-r*cosh r/sinh r-(3+√3)*t) x := by
  have hs := sinh_pos_iff.mpr hx
  have hr : 0 < B^2+(1+t)^2*x^2 := by positivity
  have h1 := ((((hasDerivAt_id' x).pow 2).const_mul ((1+t)^2)).const_add (B^2)).sqrt hr.ne'
  have h2 := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) hs.ne'
  apply lt_of_lt_of_eq _ ((h1.sub h2).sub_const ((3+√3)*t)).deriv.symm
  norm_num only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
  have h : 0 < √(B^2+(1+t)^2*x^2) := sqrt_pos_of_pos hr
  have hg := phase_numerator hx ht
  rw [← he] at hg
  rw [show (cosh x+x*sinh x)*sinh x-x*cosh x*cosh x=sinh x*cosh x-x by
    linear_combination -x*(cosh_sq_sub_sinh_sq x)]
  field_simp
  linarith

theorem real_saddle {B t : ℝ} (ht : 0 < t) (hb : 0 ≤ B) (hb' : B < 1+(3+√3)*t) :
    ∃ x : ℝ, 0 < x ∧ √(B^2+(1+t)^2*x^2) = x*cosh x/sinh x+(3+√3)*t := by
  let a := (3+√3)*t
  let u := (1+a-B)/(1+t)
  let v := (a+1)/t
  have hp : 0 < 1+t := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hu : 0 < u := div_pos (by unfold a; linarith) hp
  have hv : 0 < v := by unfold v; positivity
  have hu' : (1+t)*u = 1+a-B := by unfold u; field_simp
  have hv' : t*v = a+1 := by unfold v; field_simp
  have huv : u ≤ v := by nlinarith
  let g := fun x : ℝ => (√(B^2+(1+t)^2*x^2)-a)*sinh x-x*cosh x
  have glu : g u ≤ 0 := by
    have hh : √(B^2+(1+t)^2*u^2) ≤ B+(1+t)*u := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by nlinarith [show 0 ≤ B*((1+t)*u) by positivity]⟩
    have he : √(B^2+(1+t)^2*u^2)-a ≤ 1 := by linarith
    unfold g
    linarith [mul_le_mul_of_nonneg_right he (sinh_pos_iff.mpr hu).le,hyperbolic_gap hu,
      show 0 < u^3 by positivity]
  have gmv : 0 ≤ g v := by
    have hh : (1+t)*v ≤ √(B^2+(1+t)^2*v^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg B]
    have he : v+1 ≤ √(B^2+(1+t)^2*v^2)-a := by linarith
    have hs : cosh v-sinh v ≤ 1 := by rw [cosh_sub_sinh,Real.exp_le_one_iff]; linarith
    unfold g
    linarith [mul_le_mul_of_nonneg_right he (sinh_pos_iff.mpr hv).le,
      mul_le_mul_of_nonneg_left hs hv.le,self_lt_sinh_iff.mpr hv]
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc huv
    (show Continuous g by unfold g; fun_prop).continuousOn (show (0:ℝ) ∈ Set.Icc (g u) (g v) from ⟨glu,gmv⟩)
  have hpos := hu.trans_le hx.1
  refine ⟨x,hpos,?_⟩
  rw [← sub_eq_iff_eq_add,eq_div_iff (sinh_pos_iff.mpr hpos).ne']
  exact sub_eq_zero.mp hg

end CriticalDimensionCheungHillmanRemmenPlanar
