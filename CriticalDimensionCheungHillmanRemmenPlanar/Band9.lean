module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test9Part0

/-!
# Box subdivision for 0.55 ≤ t ≤ 0.6
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band9 : interval 550000000000 600000000000 :=
  full (h:=80) (splitD 500000000000
    (splitQ 500000000000
      (from_test verify_9_0 (by decide) (by decide))
      (from_test verify_9_1 (by decide) (by decide)))
    (from_test verify_9_2 (by decide) (by decide)))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
