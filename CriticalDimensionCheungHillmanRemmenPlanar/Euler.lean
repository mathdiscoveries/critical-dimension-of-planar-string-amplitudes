module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sign

/-!
# Euler differentiation in the squared variable
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

/-- The operation z∂z on series in v = z². -/
def euler (f : PowerSeries ℝ) := 2 * X * derivative f

theorem euler_coeff (f : PowerSeries ℝ) (j : ℕ) :
    coeff j (euler f) = 2*j*coeff j f := by
  rw [euler, mul_assoc, two_mul, map_add]
  cases j with
  | zero => simp
  | succ i =>
    rw [coeff_succ_X_mul,coeff_derivative]
    push_cast
    ring

theorem euler_mul (f g : PowerSeries ℝ) :
    euler (f*g) = euler f*g + f*euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

theorem euler_pow (f : PowerSeries ℝ) (n : ℕ) :
    f * euler (f^n) = n * f^n * euler f := by
  cases n with
  | zero => simp [euler]
  | succ n =>
    rw [euler, derivative_pow, Nat.add_sub_cancel, pow_succ, euler]
    ring

theorem euler_sub (f g : PowerSeries ℝ) :
    euler (f-g) = euler f - euler g := by simp [euler, mul_sub]

theorem euler_add (f g : PowerSeries ℝ) :
    euler (f+g) = euler f + euler g := by simp [euler, mul_add]

theorem euler_nat (n : ℕ) : euler n = 0 := by simp [euler]

theorem euler_X : euler X = 2*X := by simp [euler]

theorem sinh_pair {S : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ)) :
    ∃ A : PowerSeries ℝ, euler S = A-S ∧ euler A = X*S ∧ A^2 = 1 + X*S^2 := by
  let A := euler S + S
  have h₁ : euler S = A-S := (add_sub_cancel_right _ _).symm
  have h₂ : euler A = X*S := by
    ext k
    rw [euler_coeff, show A = euler S+S from rfl, map_add, euler_coeff]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, hs, hs, show 2*(k+1)+1 = 2*k+1+1+1 by omega,
        Nat.factorial_succ, Nat.factorial_succ (2*k+1)]
      push_cast
      field_simp
      ring
  refine ⟨A, h₁, h₂, ?_⟩
  have h₃ : euler (A^2) = euler (X*S^2) := by
    rw [sq,sq,euler_mul,euler_mul X,euler_mul S,h₁,h₂,euler_X]
    ring
  ext j
  cases j with
  | zero =>
    have h : constantCoeff A = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show A = euler S+S from rfl, map_add,
        euler_coeff,hs]
      norm_num
    simp [coeff_zero_eq_constantCoeff_apply,h]
  | succ j =>
    apply_fun coeff (j+1) at h₃
    rw [euler_coeff, euler_coeff] at h₃
    rw [map_add, coeff_one, ite_eq_right (by omega),zero_add]
    exact mul_left_cancel₀ (by positivity : (2:ℝ)*↑(j+1) ≠ 0) h₃

theorem phi_ode {P : PowerSeries ℝ} {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ))) :
    euler (euler P) + C (2*b-2)*euler P = C (κ^2)*(X*P) := by
  ext j
  rw [map_add,coeff_C_mul,coeff_C_mul,euler_coeff,euler_coeff]
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_succ_X_mul,hp,hp,rise_succ,pow_succ,Nat.factorial_succ]
    have h := rise_pos hb j
    push_cast
    field_simp
    ring

end CriticalDimensionCheungHillmanRemmenPlanar
