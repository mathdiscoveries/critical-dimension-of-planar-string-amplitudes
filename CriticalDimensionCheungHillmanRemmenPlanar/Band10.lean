module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test10Part0
public import CriticalDimensionCheungHillmanRemmenPlanar.Test10Part10

/-!
# Box subdivision for 0.4 ≤ t ≤ 0.55
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band10 : interval 400000000000 550000000000 :=
  full (h:=80) (splitD 500000000000
    (splitQ 500000000000
      (splitT 475000000000
        (splitD 250000000000
          (from_test verify_10_0 (by decide) (by decide))
          (splitQ 250000000000
            (from_test verify_10_1 (by decide) (by decide))
            (splitT 437500000000
              (from_test verify_10_2 (by decide) (by decide))
              (from_test verify_10_3 (by decide) (by decide)))))
        (from_test verify_10_4 (by decide) (by decide)))
      (splitT 475000000000
        (splitD 250000000000
          (splitQ 750000000000
            (splitT 437500000000
              (from_test verify_10_5 (by decide) (by decide))
              (from_test verify_10_6 (by decide) (by decide)))
            (from_test verify_10_7 (by decide) (by decide)))
          (from_test verify_10_8 (by decide) (by decide)))
        (splitD 250000000000
          (splitQ 750000000000
            (from_test verify_10_9 (by decide) (by decide))
            (from_test verify_10_10 (by decide) (by decide)))
          (from_test verify_10_11 (by decide) (by decide)))))
    (splitQ 500000000000
      (splitT 475000000000
        (splitD 750000000000
          (splitQ 250000000000
            (from_test verify_10_12 (by decide) (by decide))
            (from_test verify_10_13 (by decide) (by decide)))
          (from_test verify_10_14 (by decide) (by decide)))
        (from_test verify_10_15 (by decide) (by decide)))
      (from_test verify_10_16 (by decide) (by decide))))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
