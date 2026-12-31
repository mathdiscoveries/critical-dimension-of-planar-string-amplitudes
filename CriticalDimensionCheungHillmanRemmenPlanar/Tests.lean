module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep

/-!
# Integer tests at depths three through five
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


namespace Packing
open Cert

theorem test_3_0_6_in :
    (quad constant 3 (1+varX : Cert 191 7) (2*(1+varY)) (0+6*varY) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_0_6_end :
    (quad constant 3 (1+varX : Cert 191 7) (2) (6) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_0_3_in :
    (quad constant 3 (0 : Cert 191 7) (2*(1+varY)) (0+3*varY) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_0_3_end :
    (quad constant 3 (0 : Cert 191 7) (2) (3) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_3_4_in :
    (quad constant 3 (0 : Cert 191 7) (2*(1+varY)) (3+4*varY) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_3_4_end :
    (quad constant 3 (0 : Cert 191 7) (2) (4) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_4_6_in :
    (quad constant 3 (0 : Cert 191 7) (2*(1+varY)) (4+6*varY) 3 3 - 1).passes := by
  decide +kernel

theorem test_3_4_6_end :
    (quad constant 3 (0 : Cert 191 7) (2) (6) 3 3 - 1).passes := by
  decide +kernel

theorem test_4_0_6_in :
    (quad constant 4 (1+varX : Cert 191 9) (2*(1+varY)) (0+6*varY) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_0_6_end :
    (quad constant 4 (1+varX : Cert 191 9) (2) (6) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_0_3_in :
    (quad constant 4 (0 : Cert 191 9) (2*(1+varY)) (0+3*varY) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_0_3_end :
    (quad constant 4 (0 : Cert 191 9) (2) (3) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_3_4_in :
    (quad constant 4 (0 : Cert 191 9) (2*(1+varY)) (3+4*varY) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_3_4_end :
    (quad constant 4 (0 : Cert 191 9) (2) (4) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_4_6_in :
    (quad constant 4 (0 : Cert 191 9) (2*(1+varY)) (4+6*varY) 4 4 - 1).passes := by
  decide +kernel

theorem test_4_4_6_end :
    (quad constant 4 (0 : Cert 191 9) (2) (6) 4 4 - 1).passes := by
  decide +kernel

theorem test_5_0_6_in :
    (quad constant 5 (varX : Cert 191 11) (2*(1+varY)) (0+6*varY) 5 5 - 1).passes := by
  decide +kernel

theorem test_5_0_6_end :
    (quad constant 5 (varX : Cert 191 11) (2) (6) 5 5 - 1).passes := by
  decide +kernel

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
