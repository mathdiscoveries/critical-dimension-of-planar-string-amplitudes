module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Diagonal
public import CriticalDimensionCheungHillmanRemmenPlanar.Rows

/-!
# The Euler equation on triangular basis elements
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

/-- Euler operator with multipliers ordered by differential order. -/
def action (V T W H : PowerSeries ℝ) : PowerSeries ℝ :=
  V*H-T*euler H-W*euler (euler H)

/-- Value of the operator on a monomial after removing that monomial. -/
def symbolAt (V T W : PowerSeries ℝ) (g : ℕ) : PowerSeries ℝ :=
  V - C (2*(g:ℝ))*T - C ((2*(g:ℝ))^2)*W

/-- Column for X^g (1+aX)^Q after clearing two powers of 1+aX. -/
def column (V T W : PowerSeries ℝ) (a : ℝ) (g Q : ℕ) : PowerSeries ℝ :=
  let u := symbolAt V T W g
  let v := symbolAt V T W (g+Q)
  let z := C a*X
  u + z*(u+v+C (4*(Q:ℝ)*(Q-1))*W) + z^2*v

theorem action_add (V T W F G : PowerSeries ℝ) :
    action V T W (F+G) = action V T W F + action V T W G := by
  simp only [action,euler_add]
  ring

theorem action_const (V T W F : PowerSeries ℝ) (c : ℝ) :
    action V T W (C c*F) = C c * action V T W F := by
  simp only [action,euler_mul,show euler (C c) = 0 by simp [euler],zero_mul,zero_add]
  ring

theorem euler_monomial (g : ℕ) :
    euler ((X:PowerSeries ℝ)^g) = 2*(g:PowerSeries ℝ)*X^g := by
  apply mul_left_cancel₀ (X_ne_zero (R:=ℝ))
  rw [euler_pow,euler_X]
  ring

theorem column_first (a : ℝ) (g Q : ℕ) :
    let H := (X:PowerSeries ℝ)^g*tilt a^Q
    tilt a*euler H = H*(2*(g:PowerSeries ℝ)*tilt a+2*(Q:PowerSeries ℝ)*(C a*X)) := by
  intro H
  unfold H
  rw [euler_mul,euler_monomial]
  have h := euler_pow (tilt a) Q
  rw [show euler (tilt a) = 2*(C a*X) by simp [euler,tilt]; ring] at h
  linear_combination X^g*h

theorem column_action (V T W : PowerSeries ℝ) (a : ℝ) (g Q : ℕ) :
    tilt a^2*action V T W (X^g*tilt a^Q) =
      X^g*tilt a^Q*column V T W a g Q := by
  let H := (X:PowerSeries ℝ)^g*tilt a^Q
  let z : PowerSeries ℝ := C a*X
  have hz : euler z = 2*z := by simp [z,euler]; ring
  have ha : euler (tilt a) = 2*z := by simp [tilt,z,euler]; ring
  have h : tilt a*euler H = H*(2*(g:PowerSeries ℝ)*tilt a+2*(Q:PowerSeries ℝ)*z) := column_first a g Q
  have h' := congrArg euler h
  simp only [euler_mul,euler_add,hz,ha,euler_nat,show euler (2:PowerSeries ℝ) = 0 by simpa using euler_nat 2,
    mul_zero,zero_mul,zero_add] at h'
  change tilt a^2*(V*H-T*euler H-W*euler (euler H)) = H*_
  unfold column symbolAt
  simp only [Nat.cast_add,map_mul,map_add,map_pow,map_sub,map_natCast,map_ofNat,map_one]
  change _ = H*(_ + z*_ + z^2*_)
  rw [show tilt a=1+z from rfl] at h h' ⊢
  linear_combination -W*(1+z)*h' +
    (-T*(1+z)+W*(2*z-(2*(g:PowerSeries ℝ)*(1+z)+2*(Q:PowerSeries ℝ)*z)))*h

end CriticalDimensionCheungHillmanRemmenPlanar
