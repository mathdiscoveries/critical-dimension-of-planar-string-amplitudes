module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Strip

/-!
# Clearing denominators of first-exit sums at arbitrary width
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing

variable {T : Type} [Add T] [Sub T] [Mul T]

/-- The common denominator is the product of the first j row denominators. -/
def sweep (N : ℕ → T) (D f : ℕ → T) : ℕ → T
  | 0 => N 0
  | j+1 => sweep N D f j * D j + f j

/-- The integer representing S^j times the factorial weight for a step
of length j, when the division is exact. -/
def scaledStep (S j : ℕ) : ℕ :=
  S^j * 2^(2*(j+1)-1) / Nat.factorial (2*(j+1))

/-- The paths to d, after at least d iterations, are weighted by S^d
and by the product of the first d denominators. -/
def paths (N : ℕ → T) (S : ℕ) (D : ℕ → T) (M : ℕ → T → T) : ℕ → ℕ → T
  | 0, _ => N 1
  | _+1, 0 => N 1
  | i+1, d+1 => sweep N D (fun u =>
      paths N S D M i u * N (scaledStep S (d+1-u)) * M u (N (d+1))) (d+1)

/-- Product giving the ratio of factorial weights with the powers of two cleared. -/
def factors (N : ℕ → T) (R : T) : ℕ → T
  | 0 => N 1
  | i+1 => factors N R i * (R+N 1-N i) * (N 2*R+N 1-N (2*i))

/-- Numerator of the first-exit sum with the last factorial weight factored out. -/
def numerator (N : ℕ → T) (S w : ℕ) (D : ℕ → T) (M : ℕ → T → T) (R : T) : T :=
  sweep N D (fun u => paths N S D M w u * N ((2*S)^(w-1-u)) * factors N R u * M u R) w

/-- The scaled quadratic piece for λ = A/U. L and R are absolute depths. -/
def quad (N : ℕ → T) (w : ℕ) (x U A L R : T) : T :=
  let c := x+N 2*L+N 1
  let V := U*U
  let B := N 2*x*V+(A+N 2*U)*(A+N 2*U)
  let K := (c-N 1)*U+A
  let D := fun u => N 4*(L-N u)*(N 2*(L-N u-N 1)*V+B)
  let M := fun u h =>
    let g := L-h
    let r := h-N u+N 1
    (K*K-c*c*V)*r*(N 2*r-N 1)+N 2*c*((N 2*c+N 1)*V-B)*r+N 2*c*(B-(c+N 2)*V)-
      N 4*g*((N 2*g-N 2-N 2*c+N 2*c*r)*V+B)
  numerator N 15015 w D M R

/-- Natural numbers evaluated as constant polynomials. -/
def constant {w d : ℕ} (n : ℕ) : Cert w d := OfNat.ofNat n

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
