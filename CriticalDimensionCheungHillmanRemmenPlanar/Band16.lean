module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test16Part0
public import CriticalDimensionCheungHillmanRemmenPlanar.Test16Part5
public import CriticalDimensionCheungHillmanRemmenPlanar.Test16Part10
public import CriticalDimensionCheungHillmanRemmenPlanar.Test16Part15
public import CriticalDimensionCheungHillmanRemmenPlanar.Test16Part20

/-!
# Box subdivision for 0.05 ≤ t ≤ 0.1
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band16 : interval 50000000000 100000000000 :=
  full (h:=110) (splitQ 500000000000
    (splitQ 250000000000
      (splitD 500000000000
        (splitT 75000000000
          (splitQ 125000000000
            (splitD 250000000000
              (splitT 62500000000
                (splitQ 62500000000
                  (from_test verify_16_0 (by decide) (by decide))
                  (from_test verify_16_1 (by decide) (by decide)))
                (splitQ 62500000000
                  (from_test verify_16_2 (by decide) (by decide))
                  (from_test verify_16_3 (by decide) (by decide))))
              (splitT 62500000000
                (splitQ 62500000000
                  (from_test verify_16_4 (by decide) (by decide))
                  (from_test verify_16_5 (by decide) (by decide)))
                (splitQ 62500000000
                  (from_test verify_16_6 (by decide) (by decide))
                  (from_test verify_16_7 (by decide) (by decide)))))
            (splitD 250000000000
              (splitT 62500000000
                (from_test verify_16_8 (by decide) (by decide))
                (from_test verify_16_9 (by decide) (by decide)))
              (from_test verify_16_10 (by decide) (by decide))))
          (splitQ 125000000000
            (splitD 250000000000
              (splitT 87500000000
                (from_test verify_16_11 (by decide) (by decide))
                (from_test verify_16_12 (by decide) (by decide)))
              (splitT 87500000000
                (splitQ 62500000000
                  (from_test verify_16_13 (by decide) (by decide))
                  (from_test verify_16_14 (by decide) (by decide)))
                (from_test verify_16_15 (by decide) (by decide))))
            (splitD 250000000000
              (splitT 87500000000
                (from_test verify_16_16 (by decide) (by decide))
                (from_test verify_16_17 (by decide) (by decide)))
              (from_test verify_16_18 (by decide) (by decide)))))
        (splitD 750000000000
          (splitT 75000000000
            (from_test verify_16_19 (by decide) (by decide))
            (from_test verify_16_20 (by decide) (by decide)))
          (from_test verify_16_21 (by decide) (by decide))))
      (from_test verify_16_22 (by decide) (by decide)))
    (from_test verify_16_23 (by decide) (by decide)))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
