module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Completion
public import CriticalDimensionCheungHillmanRemmenPlanar.Tail
public import CriticalDimensionCheungHillmanRemmenPlanar.Proportion
public import CriticalDimensionCheungHillmanRemmenPlanar.Horizontal
public import CriticalDimensionCheungHillmanRemmenPlanar.Extremes
public import CriticalDimensionCheungHillmanRemmenPlanar.Small
public import CriticalDimensionCheungHillmanRemmenPlanar.Semicircle
public import CriticalDimensionCheungHillmanRemmenPlanar.HelperTests
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tests of the planar definitions and witnesses for theorem hypotheses

The level-three calculation tests the dimension restriction without invoking
a general positivity theorem. The unit circle tests use opposite quadratic monomials.
-/

@[expose] public section

namespace CriticalDimensionCheungHillmanRemmenPlanar.Sanity

theorem planarP_three : planarP 1 3 0 = -1 / 9 := by
  norm_num [planarP, Finset.prod_range_succ]

theorem planarP_three_ne : planarP 1 3 0 ≠ 0 := by
  rw [planarP_three]
  norm_num

theorem gegen_two : gegen 4 2 0 = -4 := by
  norm_num [gegen, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

theorem gegen_two_ne : gegen 4 2 0 ≠ 4 := by
  rw [gegen_two]
  norm_num

theorem coeffs_one : IsCoeffs 1 10 1 (fun _ => 1) := by
  intro x
  simp [planarP, gegen]

theorem coeffs_one_wrong : ¬ IsCoeffs 1 10 1 (fun _ => 0) := by
  intro h
  simpa [planarP] using h 0

theorem nonneg_one : AllNonneg 1 10 1 :=
  ⟨_, coeffs_one, fun _ _ => zero_le_one⟩

/-- Recover the sign of the scalar coefficient from three evaluations. -/
theorem nonneg_three_fails : ¬ AllNonneg 1 11 3 := by
  rintro ⟨c, hc, hp⟩
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc (-1)
  norm_num [planarP, gegen, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial] at h₀ h₁ h₂
  linarith [hp 0 (by decide)]

theorem dims_bounded : (11 : ℝ) ∈ upperBounds (goodDims 1) := by
  intro D h
  by_contra! hlt
  exact nonneg_three_fails (h.2 11 (by norm_num) hlt.le 3 (by decide))

theorem dims_eleven : (11 : ℝ) ∉ goodDims 1 :=
  fun h => nonneg_three_fails (h.2 11 (by norm_num) le_rfl 3 (by decide))

theorem candidate_one : Fcrit 1 = 10 := by
  have h : IsLeast {y : ℝ | ∃ M : ℕ, 3 ≤ M ∧ y = M + 3 * ((1 : ℝ) - 1)^2 / M} 3 := by
    constructor
    · exact ⟨3, le_rfl, by norm_num⟩
    · rintro _ ⟨M, hM, rfl⟩
      norm_num
      exact_mod_cast hM
  rw [Fcrit, h.csInf_eq]
  norm_num

theorem candidate_one_ne : Fcrit 1 ≠ 11 := by
  rw [candidate_one]
  norm_num

theorem minimizer_three : Minimizer 1 3 := by
  norm_num [Minimizer, candidate_one]

theorem minimizer_four_fails : ¬ Minimizer 1 4 := by
  norm_num [Minimizer, candidate_one]

theorem epsilon_one : epsilon 1 = 3 := by
  rw [epsilon, candidate_one]
  ring

theorem epsilon_one_ne : epsilon 1 ≠ 0 := by
  rw [epsilon_one]
  norm_num

theorem waveH_zero : waveH 1 10 3 0 0 = 1 := by
  unfold waveH
  dsimp only
  rw [tsum_eq_single 0, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]
  · intro j hj
    simp [zero_pow hj]

theorem waveH_zero_ne : waveH 1 10 3 0 0 ≠ 0 := by
  rw [waveH_zero]
  exact one_ne_zero

theorem circle_negative_quadratic : CircleFails (fun z => -(z^2)) 2 1 := by
  simp [CircleFails, neg_mul, phase_cancel, norm_pow, smul_eq_mul]
  linarith [Real.pi_pos]

theorem circle_positive_quadratic : ¬ CircleFails (fun z => z^2) 2 1 := by
  simp [CircleFails, phase_cancel, norm_pow, smul_eq_mul]
  linarith

theorem level_five_nonnegative : AllNonneg 2 17 5 := by
  refine ⟨_, level_five_expansion, ?_⟩
  intro l _
  split_ifs <;> norm_num

/-! Input witnesses in binder order. -/

theorem planar_expansion_nonvacuous :
    ∃ (lam D : ℝ) (n : ℕ), ∃ _ : 0 < lam, ∃ _ : 3 < D, ∃ _ : 1 ≤ n, True :=
  ⟨1, 10, 3, one_pos, by norm_num, by decide, trivial⟩

theorem planar_minimizers_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 0 < lam, True :=
  ⟨1, one_pos, trivial⟩

theorem planar_global_bounds_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 0 < lam, True :=
  ⟨1, one_pos, trivial⟩

theorem planar_error_bounds_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 1 + Real.sqrt 2 ≤ lam, True :=
  ⟨1 + Real.sqrt 2, le_rfl, trivial⟩

theorem planar_taylor_sign_nonvacuous :
    ∃ (lam D : ℝ) (n l L : ℕ) (c : ℕ → ℝ), ∃ _ : 0 < lam, ∃ _ : 3 < D,
      ∃ _ : n = l + 2 * L + 1, ∃ _ : IsCoeffs lam D n c, True :=
  ⟨2, 17, 5, 0, 2, _, by norm_num, by norm_num, rfl, level_five_expansion, trivial⟩

theorem planar_circle_estimate_nonvacuous :
    ∃ L : ℕ, ∃ _ : 2 ≤ L, True :=
  ⟨2, le_rfl, trivial⟩

theorem planar_critical_dimension_large_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 0 < lam, ∃ _ : lam ≤ 6, True :=
  ⟨1, one_pos, by norm_num, trivial⟩

theorem planar_uniform_positivity_and_gap_nonvacuous :
    ∃ lam₀ : ℝ, ∃ _ : 1 < lam₀, ∃ _ : lam₀ ≤ 2, True :=
  ⟨2, by norm_num, le_rfl, trivial⟩

theorem planar_quadratic_range_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 0 < lam, True :=
  ⟨3, by norm_num, trivial⟩

theorem planar_error_small_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 1 < lam, ∃ _ : lam < 1 + Real.sqrt 2, True :=
  ⟨1 + Real.sqrt 2 / 2, by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)],
    by linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)], trivial⟩

theorem planar_error_sharp_nonvacuous :
    ∃ lam : ℝ, ∃ _ : 1 < lam, True :=
  ⟨2, by norm_num, trivial⟩

end CriticalDimensionCheungHillmanRemmenPlanar.Sanity
