module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Stencil

/-!
# Exact row inequalities on rational boxes
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

set_option maxHeartbeats 8000000

theorem verify_6_0 :
    check 80 6 [1000000000000000000, 1854860941136909312, 445413611896415232, 593884815861890560, 445413611896413952, 178165444758569472, 29694240793094784] false 1000000000000 5000000000000 0 1000000000000 0 1000000000000 = true := by
  decide +kernel

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
