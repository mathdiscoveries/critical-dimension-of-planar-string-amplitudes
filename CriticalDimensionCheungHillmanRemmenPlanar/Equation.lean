module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Euler

/-!
# The differential equation after division by the hyperbolic sine factor
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem power_second {S A : PowerSeries ℝ}
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (n : ℕ) :
    S^2 * euler (euler (S^n)) =
      S^n * ((n:PowerSeries ℝ)*((n:PowerSeries ℝ)-1)*(A-S)^2 + (n:PowerSeries ℝ)*(X*S^2-S*A+S^2)) := by
  have hf := euler_pow S n
  rw [h₁] at hf
  have hd := congrArg euler hf
  simp only [euler_mul, euler_sub, h₁,h₂,euler_nat] at hd
  linear_combination S * hd + ((n:PowerSeries ℝ)-1)*(A-S)*hf

theorem wave_equation {P H S A : PowerSeries ℝ} {b κ : ℝ} {n : ℕ}
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (h₃ : A^2 = 1 + X*S^2)
    (h₄ : S ≠ 0) (hq : H*S^n = P)
    (hp : euler (euler P) + C (2*b-2)*euler P = C (κ^2)*(X*P)) :
    euler (euler H) * S^2 +
    euler H * (C (2*(n:ℝ)) * (S*A - S^2) + C (2*b-2) * S^2) +
    H * (C (n:ℝ)*(X*S^2-S*A+S^2) +
      C ((n:ℝ)*(n-1)) * (1 + X*S^2 - (S*A + S*A) + S^2) +
      C ((2*b-2)*n) * (S*A - S^2) - C (κ^2) * (X*S^2)) = 0 := by
  subst P
  have hf := euler_pow S n
  rw [h₁] at hf
  have hd := power_second h₁ h₂ n
  rw [euler_mul,euler_add,euler_mul,euler_mul H] at hp
  rw [← h₃, map_mul C 2 (n:ℝ), map_ofNat, map_natCast, map_mul C (n:ℝ), map_sub C (n:ℝ), map_one,
    map_mul C (2*b-2), map_natCast]
  apply mul_left_cancel₀ (pow_ne_zero n h₄)
  linear_combination S^2 * hp - H * hd - S*(2*euler H + C (2*b-2)*H)*hf

end CriticalDimensionCheungHillmanRemmenPlanar
