module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep

/-!
# Exit polynomials at the right endpoint λ = 6
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

/-- Scaled polynomial at λ = 6 and D = 163/3 with scale factor 6 on the rows. -/
def six {T : Type} [Add T] [Sub T] [Mul T] (N : ℕ → T) (w : ℕ) (x L R : T) : T :=
  let c := x+N 2*L+N 1
  let B := N 6*x+N 160
  let D := fun u => N 4*(L-N u)*(N 6*(L-N u-N 1)+B)
  let M := fun u h =>
    let g := L-h
    let r := h-N u+N 1
    (N 30*c+N 75)*r*(N 2*r-N 1)+N 2*c*(N 6*c+N 3-B)*r+N 2*c*(B-N 3*(c+N 2))-
      N 4*g*(N 6*g-N 6-N 6*c+N 6*c*r+B)
  numerator N 111546435 w D M R

set_option maxHeartbeats 4000000 in
theorem six_wide :
    (six constant 12 (varY : Cert 639 49) (12+varX+varZ) (12+varX) - 1).passes := by
  decide +kernel

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
