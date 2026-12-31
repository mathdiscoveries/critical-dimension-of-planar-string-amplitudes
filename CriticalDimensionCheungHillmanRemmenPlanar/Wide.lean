module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep

/-!
# Integer tests for the six-row exit expression
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Cert

set_option maxHeartbeats 2000000 in
theorem wide_interior :
    (quad constant 6 (varX : Cert 223 13) (1+varY) (3*varY) (6+varT+varZ) (6+varT) - 1).passes := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem wide_end :
    (quad constant 6 (varX : Cert 223 13) 1 3 (6+varT+varZ) (6+varT) - 1).passes := by
  decide +kernel

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
