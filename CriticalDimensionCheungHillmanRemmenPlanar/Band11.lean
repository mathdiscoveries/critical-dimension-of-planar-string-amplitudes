module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Partition
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part0
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part10
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part20
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part30
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part40
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part50
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part60
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part70
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part80
public import CriticalDimensionCheungHillmanRemmenPlanar.Test11Part90

/-!
# Box subdivision for 0.2 ≤ t ≤ 0.4
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 2000000 in
theorem band11 : interval 200000000000 400000000000 :=
  full (h:=90) (splitT 300000000000
    (splitQ 500000000000
      (splitD 500000000000
        (splitT 250000000000
          (splitQ 250000000000
            (splitD 250000000000
              (splitT 225000000000
                (from_test verify_11_0 (by decide) (by decide))
                (from_test verify_11_1 (by decide) (by decide)))
              (splitT 225000000000
                (splitQ 125000000000
                  (from_test verify_11_2 (by decide) (by decide))
                  (from_test verify_11_3 (by decide) (by decide)))
                (splitQ 125000000000
                  (from_test verify_11_4 (by decide) (by decide))
                  (from_test verify_11_5 (by decide) (by decide)))))
            (splitD 250000000000
              (splitT 225000000000
                (splitQ 375000000000
                  (from_test verify_11_6 (by decide) (by decide))
                  (from_test verify_11_7 (by decide) (by decide)))
                (splitQ 375000000000
                  (from_test verify_11_8 (by decide) (by decide))
                  (from_test verify_11_9 (by decide) (by decide))))
              (splitT 225000000000
                (from_test verify_11_10 (by decide) (by decide))
                (from_test verify_11_11 (by decide) (by decide)))))
          (splitQ 250000000000
            (splitD 250000000000
              (from_test verify_11_12 (by decide) (by decide))
              (from_test verify_11_13 (by decide) (by decide)))
            (splitD 250000000000
              (splitT 275000000000
                (splitQ 375000000000
                  (from_test verify_11_14 (by decide) (by decide))
                  (from_test verify_11_15 (by decide) (by decide)))
                (splitQ 375000000000
                  (from_test verify_11_16 (by decide) (by decide))
                  (from_test verify_11_17 (by decide) (by decide))))
              (splitT 275000000000
                (splitQ 375000000000
                  (from_test verify_11_18 (by decide) (by decide))
                  (from_test verify_11_19 (by decide) (by decide)))
                (splitD 375000000000
                  (splitQ 375000000000
                    (from_test verify_11_20 (by decide) (by decide))
                    (from_test verify_11_21 (by decide) (by decide)))
                  (from_test verify_11_22 (by decide) (by decide)))))))
        (splitT 250000000000
          (splitD 750000000000
            (splitQ 250000000000
              (splitT 225000000000
                (splitD 625000000000
                  (splitQ 125000000000
                    (from_test verify_11_23 (by decide) (by decide))
                    (from_test verify_11_24 (by decide) (by decide)))
                  (splitQ 125000000000
                    (from_test verify_11_25 (by decide) (by decide))
                    (from_test verify_11_26 (by decide) (by decide))))
                (splitD 625000000000
                  (splitQ 125000000000
                    (from_test verify_11_27 (by decide) (by decide))
                    (from_test verify_11_28 (by decide) (by decide)))
                  (splitQ 125000000000
                    (from_test verify_11_29 (by decide) (by decide))
                    (from_test verify_11_30 (by decide) (by decide)))))
              (from_test verify_11_31 (by decide) (by decide)))
            (from_test verify_11_32 (by decide) (by decide)))
          (splitD 750000000000
            (splitQ 250000000000
              (splitT 275000000000
                (splitD 625000000000
                  (splitQ 125000000000
                    (from_test verify_11_33 (by decide) (by decide))
                    (from_test verify_11_34 (by decide) (by decide)))
                  (splitQ 125000000000
                    (from_test verify_11_35 (by decide) (by decide))
                    (from_test verify_11_36 (by decide) (by decide))))
                (splitD 625000000000
                  (from_test verify_11_37 (by decide) (by decide))
                  (splitQ 125000000000
                    (from_test verify_11_38 (by decide) (by decide))
                    (from_test verify_11_39 (by decide) (by decide)))))
              (from_test verify_11_40 (by decide) (by decide)))
            (splitQ 250000000000
              (splitD 875000000000
                (splitT 275000000000
                  (splitQ 125000000000
                    (from_test verify_11_41 (by decide) (by decide))
                    (from_test verify_11_42 (by decide) (by decide)))
                  (splitQ 125000000000
                    (from_test verify_11_43 (by decide) (by decide))
                    (from_test verify_11_44 (by decide) (by decide))))
                (from_test verify_11_45 (by decide) (by decide)))
              (from_test verify_11_46 (by decide) (by decide))))))
      (splitD 500000000000
        (splitT 250000000000
          (from_test verify_11_47 (by decide) (by decide))
          (from_test verify_11_48 (by decide) (by decide)))
        (from_test verify_11_49 (by decide) (by decide))))
    (splitD 500000000000
      (splitQ 500000000000
        (splitT 350000000000
          (splitD 250000000000
            (splitQ 250000000000
              (from_test verify_11_50 (by decide) (by decide))
              (splitT 325000000000
                (from_test verify_11_51 (by decide) (by decide))
                (from_test verify_11_52 (by decide) (by decide))))
            (splitQ 250000000000
              (from_test verify_11_53 (by decide) (by decide))
              (splitT 325000000000
                (splitD 375000000000
                  (from_test verify_11_54 (by decide) (by decide))
                  (splitQ 375000000000
                    (from_test verify_11_55 (by decide) (by decide))
                    (from_test verify_11_56 (by decide) (by decide))))
                (splitD 375000000000
                  (from_test verify_11_57 (by decide) (by decide))
                  (splitQ 375000000000
                    (from_test verify_11_58 (by decide) (by decide))
                    (from_test verify_11_59 (by decide) (by decide)))))))
          (splitD 250000000000
            (splitQ 250000000000
              (from_test verify_11_60 (by decide) (by decide))
              (from_test verify_11_61 (by decide) (by decide)))
            (splitQ 250000000000
              (from_test verify_11_62 (by decide) (by decide))
              (splitD 375000000000
                (from_test verify_11_63 (by decide) (by decide))
                (splitT 375000000000
                  (splitQ 375000000000
                    (from_test verify_11_64 (by decide) (by decide))
                    (from_test verify_11_65 (by decide) (by decide)))
                  (splitQ 375000000000
                    (from_test verify_11_66 (by decide) (by decide))
                    (from_test verify_11_67 (by decide) (by decide))))))))
        (splitT 350000000000
          (splitD 250000000000
            (splitQ 750000000000
              (from_test verify_11_68 (by decide) (by decide))
              (from_test verify_11_69 (by decide) (by decide)))
            (from_test verify_11_70 (by decide) (by decide)))
          (splitD 250000000000
            (splitQ 750000000000
              (splitT 375000000000
                (splitD 125000000000
                  (from_test verify_11_71 (by decide) (by decide))
                  (from_test verify_11_72 (by decide) (by decide)))
                (splitD 125000000000
                  (from_test verify_11_73 (by decide) (by decide))
                  (from_test verify_11_74 (by decide) (by decide))))
              (from_test verify_11_75 (by decide) (by decide)))
            (from_test verify_11_76 (by decide) (by decide)))))
      (splitQ 500000000000
        (splitD 750000000000
          (splitT 350000000000
            (splitQ 250000000000
              (splitD 625000000000
                (from_test verify_11_77 (by decide) (by decide))
                (splitT 325000000000
                  (splitQ 125000000000
                    (from_test verify_11_78 (by decide) (by decide))
                    (from_test verify_11_79 (by decide) (by decide)))
                  (splitQ 125000000000
                    (from_test verify_11_80 (by decide) (by decide))
                    (from_test verify_11_81 (by decide) (by decide)))))
              (from_test verify_11_82 (by decide) (by decide)))
            (splitQ 250000000000
              (from_test verify_11_83 (by decide) (by decide))
              (splitD 625000000000
                (splitT 375000000000
                  (from_test verify_11_84 (by decide) (by decide))
                  (from_test verify_11_85 (by decide) (by decide)))
                (from_test verify_11_86 (by decide) (by decide)))))
          (splitT 350000000000
            (splitQ 250000000000
              (splitD 875000000000
                (splitT 325000000000
                  (splitQ 125000000000
                    (from_test verify_11_87 (by decide) (by decide))
                    (from_test verify_11_88 (by decide) (by decide)))
                  (from_test verify_11_89 (by decide) (by decide)))
                (from_test verify_11_90 (by decide) (by decide)))
              (from_test verify_11_91 (by decide) (by decide)))
            (from_test verify_11_92 (by decide) (by decide))))
        (from_test verify_11_93 (by decide) (by decide)))))

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
