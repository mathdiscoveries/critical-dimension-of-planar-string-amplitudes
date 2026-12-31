module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test12Part0
public import CriticalDimensionCheungHillmanRemmenPlanar.Test12Part10
public import CriticalDimensionCheungHillmanRemmenPlanar.Test12Part20
public import CriticalDimensionCheungHillmanRemmenPlanar.Test12Part30
public import CriticalDimensionCheungHillmanRemmenPlanar.Test12Part40

/-!
# Box subdivision for 0.1 ≤ t ≤ 0.2
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band12 : interval 100000000000 200000000000 :=
  full (h:=100) (splitQ 500000000000
    (splitD 500000000000
      (splitT 150000000000
        (splitQ 250000000000
          (splitT 125000000000
            (splitQ 125000000000
              (splitD 250000000000
                (from_test verify_12_0 (by decide) (by decide))
                (from_test verify_12_1 (by decide) (by decide)))
              (splitD 250000000000
                (splitT 112500000000
                  (from_test verify_12_2 (by decide) (by decide))
                  (from_test verify_12_3 (by decide) (by decide)))
                (from_test verify_12_4 (by decide) (by decide))))
            (splitD 250000000000
              (splitQ 125000000000
                (from_test verify_12_5 (by decide) (by decide))
                (from_test verify_12_6 (by decide) (by decide)))
              (splitQ 125000000000
                (from_test verify_12_7 (by decide) (by decide))
                (from_test verify_12_8 (by decide) (by decide)))))
          (splitT 125000000000
            (from_test verify_12_9 (by decide) (by decide))
            (splitD 250000000000
              (splitQ 375000000000
                (from_test verify_12_10 (by decide) (by decide))
                (from_test verify_12_11 (by decide) (by decide)))
              (from_test verify_12_12 (by decide) (by decide)))))
        (splitQ 250000000000
          (splitD 250000000000
            (splitT 175000000000
              (splitQ 125000000000
                (from_test verify_12_13 (by decide) (by decide))
                (from_test verify_12_14 (by decide) (by decide)))
              (splitQ 125000000000
                (from_test verify_12_15 (by decide) (by decide))
                (from_test verify_12_16 (by decide) (by decide))))
            (splitT 175000000000
              (splitQ 125000000000
                (from_test verify_12_17 (by decide) (by decide))
                (from_test verify_12_18 (by decide) (by decide)))
              (splitQ 125000000000
                (from_test verify_12_19 (by decide) (by decide))
                (from_test verify_12_20 (by decide) (by decide)))))
          (splitD 250000000000
            (splitT 175000000000
              (splitQ 375000000000
                (from_test verify_12_21 (by decide) (by decide))
                (from_test verify_12_22 (by decide) (by decide)))
              (splitQ 375000000000
                (from_test verify_12_23 (by decide) (by decide))
                (from_test verify_12_24 (by decide) (by decide))))
            (splitT 175000000000
              (from_test verify_12_25 (by decide) (by decide))
              (splitQ 375000000000
                (from_test verify_12_26 (by decide) (by decide))
                (from_test verify_12_27 (by decide) (by decide)))))))
      (splitT 150000000000
        (splitQ 250000000000
          (splitD 750000000000
            (splitT 125000000000
              (splitQ 125000000000
                (splitD 625000000000
                  (from_test verify_12_28 (by decide) (by decide))
                  (from_test verify_12_29 (by decide) (by decide)))
                (from_test verify_12_30 (by decide) (by decide)))
              (splitQ 125000000000
                (from_test verify_12_31 (by decide) (by decide))
                (from_test verify_12_32 (by decide) (by decide))))
            (from_test verify_12_33 (by decide) (by decide)))
          (from_test verify_12_34 (by decide) (by decide)))
        (splitQ 250000000000
          (splitD 750000000000
            (splitT 175000000000
              (splitQ 125000000000
                (from_test verify_12_35 (by decide) (by decide))
                (from_test verify_12_36 (by decide) (by decide)))
              (splitQ 125000000000
                (from_test verify_12_37 (by decide) (by decide))
                (from_test verify_12_38 (by decide) (by decide))))
            (from_test verify_12_39 (by decide) (by decide)))
          (from_test verify_12_40 (by decide) (by decide)))))
    (from_test verify_12_41 (by decide) (by decide)))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
