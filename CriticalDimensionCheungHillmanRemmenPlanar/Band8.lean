module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test8Part0

/-!
# Box subdivision for 0.6 ≤ t ≤ 1
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band8 : interval 600000000000 1000000000000 :=
  full (h:=80) (splitT 800000000000
    (splitD 500000000000
      (splitT 700000000000
        (from_test verify_8_0 (by decide) (by decide))
        (splitD 250000000000
          (from_test verify_8_1 (by decide) (by decide))
          (splitQ 500000000000
            (from_test verify_8_2 (by decide) (by decide))
            (from_test verify_8_3 (by decide) (by decide)))))
      (splitT 700000000000
        (from_test verify_8_4 (by decide) (by decide))
        (splitD 750000000000
          (splitQ 500000000000
            (from_test verify_8_5 (by decide) (by decide))
            (from_test verify_8_6 (by decide) (by decide)))
          (from_test verify_8_7 (by decide) (by decide)))))
    (from_test verify_8_8 (by decide) (by decide)))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
