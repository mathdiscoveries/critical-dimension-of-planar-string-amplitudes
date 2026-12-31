module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part0
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part1
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part6
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part11
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part16
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part21
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part26
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part31
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part36
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part41
public import CriticalDimensionCheungHillmanRemmenPlanar.Test20Part46

/-!
# Box subdivision for 0 ≤ t ≤ 0.05
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band20 : interval 0 50000000000 :=
  full (h:=120) (splitQ 500000000000
    (splitQ 250000000000
      (splitD 500000000000
        (splitT 25000000000
          (splitQ 125000000000
            (splitT 12500000000
              (splitQ 62500000000
                (splitD 250000000000
                  (splitT 6250000000
                    (splitQ 31250000000
                      (splitT 3125000000
                        (splitQ 15625000000
                          (splitD 125000000000
                            (splitT 1562500000
                              (splitQ 7812500000
                                (splitT 781250000
                                  (splitQ 3906250000
                                    (splitD 62500000000
                                      (splitT 390625000
                                        (splitQ 1953125000
                                          (splitT 195312500
                                            (splitQ 976562500
                                              (splitD 31250000000
                                                (splitT 97656250
                                                  (from_test verify_20_0 (by decide) (by decide))
                                                  (from_test verify_20_1 (by decide) (by decide)))
                                                (from_test verify_20_2 (by decide) (by decide)))
                                              (from_test verify_20_3 (by decide) (by decide)))
                                            (from_test verify_20_4 (by decide) (by decide)))
                                          (from_test verify_20_5 (by decide) (by decide)))
                                        (from_test verify_20_6 (by decide) (by decide)))
                                      (from_test verify_20_7 (by decide) (by decide)))
                                    (from_test verify_20_8 (by decide) (by decide)))
                                  (from_test verify_20_9 (by decide) (by decide)))
                                (from_test verify_20_10 (by decide) (by decide)))
                              (splitQ 7812500000
                                (splitT 2343750000
                                  (from_test verify_20_11 (by decide) (by decide))
                                  (from_test verify_20_12 (by decide) (by decide)))
                                (from_test verify_20_13 (by decide) (by decide))))
                            (from_test verify_20_14 (by decide) (by decide)))
                          (from_test verify_20_15 (by decide) (by decide)))
                        (splitQ 15625000000
                          (splitD 125000000000
                            (splitT 4687500000
                              (from_test verify_20_16 (by decide) (by decide))
                              (from_test verify_20_17 (by decide) (by decide)))
                            (from_test verify_20_18 (by decide) (by decide)))
                          (from_test verify_20_19 (by decide) (by decide))))
                      (from_test verify_20_20 (by decide) (by decide)))
                    (splitQ 31250000000
                      (splitT 9375000000
                        (splitQ 15625000000
                          (from_test verify_20_21 (by decide) (by decide))
                          (from_test verify_20_22 (by decide) (by decide)))
                        (splitQ 15625000000
                          (from_test verify_20_23 (by decide) (by decide))
                          (from_test verify_20_24 (by decide) (by decide))))
                      (from_test verify_20_25 (by decide) (by decide))))
                  (from_test verify_20_26 (by decide) (by decide)))
                (from_test verify_20_27 (by decide) (by decide)))
              (splitQ 62500000000
                (splitD 250000000000
                  (splitT 18750000000
                    (splitQ 31250000000
                      (splitT 15625000000
                        (from_test verify_20_28 (by decide) (by decide))
                        (from_test verify_20_29 (by decide) (by decide)))
                      (from_test verify_20_30 (by decide) (by decide)))
                    (splitQ 31250000000
                      (from_test verify_20_31 (by decide) (by decide))
                      (from_test verify_20_32 (by decide) (by decide))))
                  (from_test verify_20_33 (by decide) (by decide)))
                (from_test verify_20_34 (by decide) (by decide))))
            (from_test verify_20_35 (by decide) (by decide)))
          (splitQ 125000000000
            (splitT 37500000000
              (splitQ 62500000000
                (splitD 250000000000
                  (splitT 31250000000
                    (splitQ 31250000000
                      (from_test verify_20_36 (by decide) (by decide))
                      (from_test verify_20_37 (by decide) (by decide)))
                    (from_test verify_20_38 (by decide) (by decide)))
                  (from_test verify_20_39 (by decide) (by decide)))
                (from_test verify_20_40 (by decide) (by decide)))
              (splitD 250000000000
                (splitQ 62500000000
                  (from_test verify_20_41 (by decide) (by decide))
                  (from_test verify_20_42 (by decide) (by decide)))
                (splitQ 62500000000
                  (from_test verify_20_43 (by decide) (by decide))
                  (from_test verify_20_44 (by decide) (by decide)))))
            (from_test verify_20_45 (by decide) (by decide))))
        (from_test verify_20_46 (by decide) (by decide)))
      (from_test verify_20_47 (by decide) (by decide)))
    (from_test verify_20_48 (by decide) (by decide)))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
