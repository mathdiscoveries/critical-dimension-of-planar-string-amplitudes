module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Minimum
public import Mathlib.Tactic.IntervalCases

/-!
# The affine approximation and the lower constraint on the level
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem scale_sq (lam : ℝ) :
    (Real.sqrt 3 * (lam - 1))^2 = 3 * (lam - 1)^2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- The neighboring level tests bound the difference of the two cost terms. -/
theorem cost_square {m t : ℝ} (hm : 0 < m)
    (hl : m * (m - 1) ≤ t^2) (hu : t^2 ≤ m * (m + 1)) :
    (m + t^2/m)^2 ≤ 1 + 4*t^2 := by
  have h1 : m - 1 ≤ t^2/m := (le_div_iff₀ hm).mpr (by linarith)
  have h2 : t^2/m ≤ m + 1 := (div_le_iff₀ hm).mpr (by linarith)
  have he : (m + t^2/m)^2 = (m - t^2/m)^2 + 4*t^2 := by field_simp; ring
  rw [he]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Lemma 7 (Rounding error). The upper estimate on the error and its exact zero set. -/
theorem planar_error_bounds (lam : ℝ) (hlam : 1 + Real.sqrt 2 ≤ lam) :
    0 ≤ epsilon lam ∧
    epsilon lam ≤ Real.sqrt (1 + 12 * (lam - 1)^2) - 2 * Real.sqrt 3 * (lam - 1) ∧
    Real.sqrt (1 + 12 * (lam - 1)^2) - 2 * Real.sqrt 3 * (lam - 1) <
      1 / (4 * Real.sqrt 3 * (lam - 1)) ∧
    (epsilon lam = 0 ↔ ∃ k : ℤ, Real.sqrt 3 * (lam - 1) = (k : ℝ)) := by
  let t := Real.sqrt 3 * (lam - 1)
  have ht : t^2 = 3 * (lam - 1)^2 := scale_sq _
  have h6 : 6 ≤ t^2 := by
    rw [ht]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have ht' : 2 < t := by
    have : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg 2])
    nlinarith
  obtain ⟨k,hk⟩ := minimum_exists lam
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk.1
  have hp : (0:ℝ) < k := by linarith
  have he : epsilon lam = k + t^2/k - 2*t := by
    rw [epsilon, hk.2, ht]
    unfold t
    ring
  have hid : (k:ℝ) * epsilon lam = (k - t)^2 := by rw [he]; field_simp; ring
  have h0 : 0 ≤ epsilon lam := nonneg_of_mul_nonneg_right (hid.symm ▸ sq_nonneg _) hp
  have hs : Real.sqrt (1 + 12 * (lam - 1)^2) ^ 2 = 1 + 4*t^2 := by
    rw [Real.sq_sqrt (by positivity), ht]; ring
  rw [mul_assoc 2, mul_assoc 4]
  change _ ∧ _ ≤ _ - 2*t ∧ _ - 2*t < 1 / (4*t) ∧ _
  refine ⟨h0, ?_, ?_, ?_⟩
  · obtain ⟨hl,hu⟩ := (minimizer_iff lam hk.1).mp hk
    rw [← ht] at hl hu
    have hlo : (k:ℝ) * (k - 1 : ℝ) ≤ t^2 := by
      rcases hl with rfl|g
      · norm_num; exact h6
      exact g
    rw [he]
    apply sub_le_sub_right
    nlinarith [cost_square hp hlo hu, Real.sqrt_nonneg (1 + 12 * (lam - 1)^2)]
  · have ht0 : 0 < t := by linarith
    have heq : (2*t + 1/(4*t))^2 = 1 + 4*t^2 + (1/(4*t))^2 := by field_simp; ring
    nlinarith [show 0 < (1/(4*t))^2 by positivity, show 0 < 1/(4*t) by positivity]
  · constructor
    · intro h
      refine ⟨k, ?_⟩
      push_cast
      change t = (k:ℝ)
      nlinarith
    · rintro ⟨z,hz⟩
      change t = (z:ℝ) at hz
      have hz' : 2 < z := by exact_mod_cast (show (2:ℝ) < z by linarith)
      have hcast : (z.toNat:ℝ) = t := by rw [hz]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
      have h := candidate_le lam (show 3 ≤ z.toNat by omega)
      rw [hcast, ← ht, pow_two, mul_div_cancel_right₀ _ (by linarith : t ≠ 0)] at h
      apply le_antisymm _ h0
      unfold epsilon
      unfold t at h
      linarith

/-- Below the square-root threshold the constraint raises the minimum.
At the threshold levels two and three tie in the unrestricted problem. -/
theorem planar_error_small :
    (∀ lam : ℝ, 1 < lam → lam < 1 + Real.sqrt 2 →
      1 + 6 * lam + (2 + 3 * (lam - 1)^2 / 2) < Fcrit lam ∧
      epsilon lam = (3 - Real.sqrt 3 * (lam - 1))^2 / 3 ∧
      Real.sqrt (1 + 12 * (lam - 1)^2) - 2 * Real.sqrt 3 * (lam - 1) < epsilon lam) ∧
    (∀ X : ℝ, 2 < X → X < 12 → ∀ M : ℕ, 1 ≤ M →
      ((∀ N : ℕ, 1 ≤ N → (M : ℝ) + X / M ≤ (N : ℝ) + X / N) ↔
        (M = 2 ∧ X ≤ 6) ∨ (M = 3 ∧ 6 ≤ X))) := by
  constructor
  · intro lam hl hu
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h : (lam - 1)^2 < 2 := by nlinarith
    rw [epsilon, candidate_quadratic (by linarith) (by nlinarith)]
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith [scale_sq lam]
    · have hp := mul_pos (show 0 < 2 - (lam - 1)^2 by linarith)
        (show 0 < 4 - (lam - 1)^2 by linarith)
      have hg : Real.sqrt (1 + 12 * (lam - 1)^2) < 3 + (lam - 1)^2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 12 * (lam - 1)^2 by positivity),
          sq_nonneg (lam - 1)]
      linarith
  · intro X hl hu M hm
    rw [cost_min_iff le_rfl hm]
    by_cases h : M ≤ 3
    · interval_cases M <;> norm_num <;> intros <;> linarith
    have h4 : (4 : ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
    have hn : ¬ (M:ℝ) * (M - 1 : ℝ) ≤ X := by nlinarith
    simp [hn, show M ≠ 1 by omega, show M ≠ 2 by omega, show M ≠ 3 by omega]

end CriticalDimensionCheungHillmanRemmenPlanar
