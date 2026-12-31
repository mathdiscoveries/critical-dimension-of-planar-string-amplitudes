module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test6Part0

/-!
# Box subdivision for 1 ≤ t ≤ 5
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band6 : interval 1000000000000 5000000000000 :=
  full (h:=80) (from_test verify_6_0 (by decide) (by decide))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
