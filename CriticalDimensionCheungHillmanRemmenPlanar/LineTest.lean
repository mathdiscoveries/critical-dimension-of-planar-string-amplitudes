module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep

/-!
# First-exit polynomials above the quadratic range
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

variable {T : Type} [Add T] [Sub T] [Mul T]

/-- Cleared numerator with δ = λ − 1 = A/U and dimension (14 + 19δ)/2. -/
def affine (N : ℕ → T) (w : ℕ) (x U A L R : T) : T :=
  let c := x+N 2*L+N 1
  let V := N 2*U*U
  let B := (N 2*x+N 6)*V+N 19*A*U
  let D := fun u => N 4*(L-N u)*(N 2*(L-N u-N 1)*V+B)
  let M := fun u h =>
    let g := L-h
    let r := h-N u+N 1
    (N 2*(N 2*c*U+A)*A)*r*(N 2*r-N 1)+N 2*c*((N 2*c+N 1)*V-B)*r+N 2*c*(B-(c+N 2)*V)-
      N 4*g*((N 2*g-N 2-N 2*c+N 2*c*r)*V+B)
  numerator N 111546435 w D M R

/-- Cleared numerator with δ = A/U and dimension 1 + 6λ + m + 3δ²/m. -/
def point (N : ℕ → T) (m w : ℕ) (x U A L R : T) : T :=
  let c := x+N 2*L+N 1
  let V := N m*U*U
  let B := (N 2*x+N 6+N m)*V+N 6*N m*A*U+N 3*A*A
  let D := fun u => N 4*(L-N u)*(N 2*(L-N u-N 1)*V+B)
  let M := fun u h =>
    let g := L-h
    let r := h-N u+N 1
    (N m*(N 2*c*U+A)*A)*r*(N 2*r-N 1)+N 2*c*((N 2*c+N 1)*V-B)*r+N 2*c*(B-(c+N 2)*V)-
      N 4*g*((N 2*g-N 2-N 2*c+N 2*c*r)*V+B)
  numerator N 111546435 w D M R

set_option maxHeartbeats 8000000 in
theorem affine_wide :
    (affine constant 12 (varX : Cert 639 25) (1+varY) (2+5*varY) (12+varZ) (12+varT) - 1).passes := by
  decide +kernel

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
