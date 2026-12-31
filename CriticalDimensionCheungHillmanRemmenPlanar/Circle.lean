module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Taylor

/-!
# The spin range and regularity on disks of radius at most C₀/√λ
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem minimizing_level_large {lam : ℝ} {n : ℕ} (hn : Minimizer lam n)
    (L : ℕ) (hl : 2*(L:ℝ)+2 ≤ lam) : 2*L+1 ≤ n := by
  have h := ((minimizer_iff lam hn.1).mp hn).2
  by_contra! he
  have hle : (n:ℝ) ≤ 2*L := by exact_mod_cast (by omega : n ≤ 2*L)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h1 : (n:ℝ)+1 ≤ lam-1 := by linarith
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ (n:ℝ)+1) h1]

/-- The denominator series is independent of the level, spin and parameter. -/
theorem common_disk :
    ∃ r : ℝ, 0 < r ∧ ∀ lam D : ℝ, 3 < D → ∀ n l : ℕ, ∀ v ∈ Metric.ball (0:ℂ) r,
      AnalyticAt ℂ (waveH lam D n l) v := by
  have he := (sinh_series_entire 0).continuousAt.eventually_ne
    (show (∑' j : ℕ, (0:ℂ)^j / (Nat.factorial (2*j+1) : ℂ)) ≠ 0 by
      rw [sinh_series_origin]; exact one_ne_zero)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,hr, fun lam _ hd n l v hv => wave_analytic_of_ne lam hd n l v (hsub hv)⟩

theorem circle_continuity (L : ℕ) (C₀ : ℝ) (_hc : 0 < C₀) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧
      ∀ lam : ℝ, lam₁ ≤ lam → ∀ n : ℕ, Minimizer lam n →
        2 * L + 1 ≤ n ∧ ∀ R : ℝ, 0 < R → R ≤ C₀ / Real.sqrt lam →
          ContinuousOn (waveH lam (Fcrit lam) n (n-1-2*L)) (Metric.closedBall 0 R) := by
  obtain ⟨r,hr,ha⟩ := common_disk
  refine ⟨max (2*(L:ℝ)+2) ((C₀/r)^2+1), by positivity, ?_⟩
  intro lam hl n hn
  obtain ⟨hl,hc'⟩ := max_le_iff.mp hl
  have hp : 0 < lam := lt_of_lt_of_le (by positivity) hl
  have hlt : C₀/r < Real.sqrt lam := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg lam, show 0 < C₀/r by positivity]
  rw [div_lt_iff₀ hr, mul_comm] at hlt
  refine ⟨minimizing_level_large hn L hl, ?_⟩
  intro R _ hR v hv
  have hr' : R < r := hR.trans_lt ((div_lt_iff₀ (Real.sqrt_pos.2 hp)).mpr hlt)
  exact (ha lam _ (candidate_gt_three hp) n (n-1-2*L) v
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt hr'))).continuousAt.continuousWithinAt

end CriticalDimensionCheungHillmanRemmenPlanar
