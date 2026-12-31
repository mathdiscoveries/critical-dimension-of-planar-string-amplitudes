module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Minimum

/-!
# The exceptional scalar at level five and its consequence for uniform cutoffs
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- The exceptional zero, computed in the monic normalization. -/
theorem level_five_expansion :
    IsCoeffs 2 17 5 (fun l => if l = 2 then 1 / 5040 else if l = 4 then 1 / 3360 else 0) := by
  intro x
  norm_num [planarP, gegen, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  ring


/-- The exceptional level-five zero at parameter two, where only level three minimizes. -/
theorem planar_extra_zero :
    Fcrit 2 = 17 ∧ (∀ n : ℕ, Minimizer 2 n ↔ n = 3) ∧
      ∃ c : ℕ → ℝ, IsCoeffs 2 17 5 c ∧ c 0 = 0 := by
  have h : Minimizer 2 3 := (minimizer_iff 2 le_rfl).mpr (by norm_num)
  refine ⟨by norm_num [h.2], fun n => ⟨fun hn => ?_, fun e => e.symm ▸ h⟩,
    _, level_five_expansion, by norm_num⟩
  have hg := hn.1
  have hl := minimizers_adjacent h hn
  rcases (show n = 3 ∨ n = 4 by omega) with e|e
  · exact e
  subst n
  norm_num [minimizer_iff 2 (show 3 ≤ 4 by decide)] at hn

/-- Only the strict part of the uniform estimate is needed to restrict the cutoff. -/
theorem cutoff_gt_five {lam₀ C : ℝ} (hl : lam₀ ≤ 2)
    (h : ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
      ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
        ∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) : 5 < C := by
  by_contra! he
  obtain ⟨hf, _, c, hc, hz⟩ := planar_extra_zero
  rw [← hf] at hc
  have hp := h 2 hl 5 (by decide) (by norm_num; exact he) c hc 0 (by decide)
    ⟨2,rfl⟩ (by decide)
  exact hp.ne' hz

end CriticalDimensionCheungHillmanRemmenPlanar
