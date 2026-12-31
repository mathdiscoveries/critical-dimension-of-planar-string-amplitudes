module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Connection

/-!
# The scalar coefficient at level five throughout the quadratic piece
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

theorem fourth_constant (d : ℝ) : (residue d 4).coeff 0 = 9/d^4 := by
  rw [pair_roots d 2, coeff_sub, coeff_mul_X_pow', coeff_mul_C, residue_second d 0]
  norm_num
  ring

theorem fourth_project {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    project μ 1 0 4 (residue d 4) =
      9/d^4 - 10/d^2/(2*(μ+1)) + 3/(4*(μ+1)*(μ+2)) := by
  have h := (residue_shape d 4).2.1
  have h2 : (residue d 4).coeff 2 = -10/d^2 := by
    rw [residue_second d 2]
    norm_num
  norm_num [project, sum_range_succ, fourth_constant, h2, (residue_shape d 4).1,
    h 6 (by decide), h 8 (by decide), rise, prod_range_succ, Nat.factorial]
  rw [show μ+1+1 = μ+2 by ring]
  field_simp
  ring

/-- Equation (22) after converting to the monic normalization. -/
theorem scalar_five {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 3) {c : ℕ → ℝ}
    (hc : IsCoeffs lam (Fcrit lam) 5 c) :
    c 0 = 2*(lam-2)^2*((lam+2)^2-1)/((lam+4)^4*(lam+2)^2*((lam+2)^2+2)) := by
  have hd := candidate_gt_three hl
  have he := project_extract (by linarith : 0 < (Fcrit lam - 3)/2) (by decide : 0 ≤ 4) c
  rw [← (expansion_identity (m := 4)).mp hc, fourth_project (by linarith) (by positivity), candidate_quadratic hl hu] at he
  simp only [rise, range_zero, prod_empty, mul_one, Nat.cast_ofNat] at he
  rw [← he, show ((lam+2)^2+1-3)/2+1 = (lam+2)^2/2 by ring,
    show ((lam+2)^2+1-3)/2+2 = ((lam+2)^2+2)/2 by ring]
  field_simp
  ring

theorem scalar_five_sign {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 3) {c : ℕ → ℝ}
    (hc : IsCoeffs lam (Fcrit lam) 5 c) :
    0 ≤ c 0 ∧ (c 0 = 0 ↔ lam = 2) := by
  rw [scalar_five hl hu hc]
  have h : 0 < (lam+2)^2-1 := by nlinarith
  refine ⟨by positivity, ?_⟩
  by_cases he : lam = 2
  · simp [he]
  have hn : lam-2 ≠ 0 := sub_ne_zero.mpr he
  exact iff_of_false (ne_of_gt (by positivity)) he

end CriticalDimensionCheungHillmanRemmenPlanar
