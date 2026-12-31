module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Stencil

/-!
# Interpolation of quadratic row inequalities
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

open Real

/-- The strict part is needed away from t=0 and d=1. -/
def signAt (p : Prop) (x : ℝ) := 0 ≤ x ∧ (p → 0 < x)

theorem interp {f : ℝ → ℝ} {l u x : ℝ} {p : Prop} (hl : l ≤ x) (hu : x ≤ u)
    (he : (u-l)*f x = (u-x)*f l+(x-l)*f u)
    (ha : signAt p (f l)) (hb : signAt p (f u)) : signAt p (f x) := by
  rcases hl.eq_or_lt with rfl|hl'
  · exact ha
  have hh := mul_nonneg (sub_nonneg.mpr hu) ha.1
  constructor
  · exact nonneg_of_mul_nonneg_right (he.symm ▸ add_nonneg hh
      (mul_nonneg (sub_nonneg.mpr hl) hb.1)) (sub_pos.mpr (hl'.trans_le hu))
  intro hp
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hl.trans hu))
  rw [he]
  exact add_pos_of_nonneg_of_pos hh (mul_pos (sub_pos.mpr hl') (hb.2 hp))

theorem quad_interp {f : ℝ → ℝ → ℝ} {l u x : ℝ} {p : Prop}
    (hl : l ≤ x) (hu : x ≤ u)
    (he : (u-l)^2*f x x = (u-x)^2*f l l + 2*(u-x)*(x-l)*f l u+(x-l)^2*f u u)
    (ha : signAt (p ∧ x=l) (f l l)) (hm : 0 ≤ f l u) (hb : signAt p (f u u)) :
    signAt p (f x x) := by
  rcases hl.eq_or_lt with rfl|hl'
  · exact ⟨ha.1,fun hp => ha.2 ⟨hp,rfl⟩⟩
  have hh := add_nonneg (mul_nonneg (sq_nonneg (u-x)) ha.1)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hu))
      (sub_nonneg.mpr hl)) hm)
  constructor
  · apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr (hl'.trans_le hu)))
    rw [he]
    exact add_nonneg hh (mul_nonneg (sq_nonneg _) hb.1)
  intro hp
  apply pos_of_mul_pos_right _ (sq_nonneg (u-l))
  rw [he]
  exact add_pos_of_nonneg_of_pos hh (mul_pos (sq_pos_of_pos (sub_pos.mpr hl')) (hb.2 hp))

def value (x : Form) (t q d : ℝ) : ℝ :=
  let A := 3+√3
  x.c + d*(d+2*A*t)*x.b + (t*(2+t)/2)*x.e + A*t*x.f +
    q*x.g + A*t*q*x.h + q^2*x.i

def point (x : Form) (w a t u q s d : ℝ) : ℝ :=
  let T := t+u
  let Q := q+s
  4*denom*(scale:ℝ)^2*x.c + 4*d*(d*denom+a*T)*x.b + 2*denom*(T*scale+t*u)*x.e +
    2*a*T*scale*x.f + 2*denom*scale*Q*x.g + a*T*Q*x.h + 4*denom*q*s*x.i -
    4*w*(denom*(scale:ℝ)^2-(a-3*denom)*T*scale+3*t*u*denom)

def alpha : ℝ := (3+√3)*denom

theorem alpha_bounds : (low:ℝ) ≤ alpha ∧ alpha ≤ (low:ℝ)+1 := by
  norm_num [low,alpha,denom]
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]

theorem screen_pos {x : Form} {w t u q s d : ℤ}
    (hc : screen x w t u q s d = true) :
    signAt (0 < (t:ℝ) ∧ 0 < (u:ℝ) ∧ (d:ℝ) < scale) (point x w alpha t u q s d) := by
  have aux (a : ℤ)
      (h : (if 0 < t ∧ 0 < u ∧ d < scale then 1 else 0) ≤ sample x w a t u q s d) :
      signAt (0 < (t:ℝ) ∧ 0 < (u:ℝ) ∧ (d:ℝ) < scale) (point x w a t u q s d) := by
    have he : point x w a t u q s d = (sample x w a t u q s d : ℝ) := by
      unfold point sample
      push_cast
      ring
    rw [he]
    constructor
    · exact_mod_cast (show 0 ≤ sample x w a t u q s d from le_trans (by split <;> norm_num) h)
    intro hp
    rw [ite_eq_left (by exact_mod_cast hp)] at h
    exact_mod_cast (show 0 < sample x w a t u q s d from h)
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr := aux _ hc.2
  rw [Int.cast_add,Int.cast_one] at hr
  exact interp (f:=fun a => point x w a t u q s d) alpha_bounds.1 alpha_bounds.2
    (by unfold point; ring) (aux _ hc.1) hr
end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
