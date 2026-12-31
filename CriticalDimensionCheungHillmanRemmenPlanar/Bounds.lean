module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Expansion
public import Mathlib.Tactic.LinearCombination

/-!
# Leading spin, the depth-one obstruction and the universal upper bound
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

theorem leading_eq {lam D : ℝ} {m : ℕ} {c : ℕ → ℝ} (hc : IsCoeffs lam D (m+1) c) :
    c m * (basisPoly ((D-3)/2) m).coeff m = 1 := by
  rw [← basis_last, ← expansion_identity.mp hc, (residue_shape _ _).1]

theorem leading_pos {lam D : ℝ} (hD : 3 < D) {m : ℕ} {c : ℕ → ℝ}
    (hc : IsCoeffs lam D (m+1) c) : 0 < c m := by
  exact pos_of_mul_pos_left (by rw [leading_eq hc]; norm_num)
    (basis_pos (show 0 < (D-3)/2 by linarith) m).le

/-- Replace the first Taylor coefficient calculation by comparing two powers of x. -/
theorem depth_identity {lam D : ℝ} (hD : 3 < D) {m : ℕ} {c : ℕ → ℝ}
    (hc : IsCoeffs lam D (m+3) c) :
    let α := (D-3)/2
    c m * (basisPoly α m).coeff m * (4*(α+m+1)) =
      (m+2:ℝ)*(m+1) - ((m+3:ℝ)*(m+2)*(m+1)/6)/((m:ℝ)+2+lam)^2 * (4*(α+m+1)) := by
  let α := (D-3)/2
  have hz : c (m+1) = 0 := odd_zero hD hc _ (by omega) ⟨0,by omega⟩
  have ht := leading_eq hc
  have he := congrArg (fun p : ℝ[X] => p.coeff m) (expansion_identity.mp hc)
  rw [residue_second, sum_range_succ, sum_range_succ _ (m+1), coeff_add, coeff_add,
    basis_last, coeff_C_mul, hz, zero_mul, add_zero, coeff_C_mul] at he
  push_cast at he
  have hg := basis_subtwo α m
  dsimp only [α] at hg ⊢
  linear_combination -(4*((D-3)/2+m+1))*he - c (m+2)*hg + ((m:ℝ)+2)*(m+1)*ht

theorem depth_factor {lam D : ℝ} (hl : 0 < lam) (hD : 3 < D) {n : ℕ}
    (hn : 3 ≤ n) {c : ℕ → ℝ} (hc : IsCoeffs lam D n c) :
    ∃ a : ℝ, 0 < a ∧ c (n-3) * a =
      1 + 6*lam + ((n:ℝ) + 3*(lam-1)^2/n) - D := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+3 := ⟨n-3,by omega⟩
  let α := (D-3)/2
  have ha : 0 < α := by unfold α; linarith
  have hp := basis_pos ha m
  let b := 3*((m:ℝ)+2+lam)^2 / (((m:ℝ)+3)*(m+2)*(m+1))
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(basisPoly α m).coeff m * (4*(α+m+1)) * b, by positivity, ?_⟩
  rw [Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, show α = (D-3)/2 from rfl,
    depth_identity hD hc]
  unfold b
  push_cast
  field_simp
  ring

theorem depth_at_candidate {lam : ℝ} (hl : 0 < lam) {n : ℕ} (hn : 3 ≤ n)
    {c : ℕ → ℝ} (hc : IsCoeffs lam (Fcrit lam) n c) :
    0 ≤ c (n-3) ∧ (c (n-3) = 0 ↔ Minimizer lam n) := by
  obtain ⟨a,ha,he⟩ := depth_factor hl (candidate_gt_three hl) hn hc
  have h := candidate_le lam hn
  refine ⟨nonneg_of_mul_nonneg_left (by linarith) ha, ?_⟩
  rw [← mul_eq_zero_iff_right ha.ne', he, sub_eq_zero, Minimizer, and_iff_right hn, eq_comm]

theorem depth_above_candidate {lam D : ℝ} (hl : 0 < lam) {n : ℕ}
    (hn : Minimizer lam n) (hd : Fcrit lam < D) {c : ℕ → ℝ}
    (hc : IsCoeffs lam D n c) : c (n-3) < 0 := by
  obtain ⟨a,ha,he⟩ := depth_factor hl ((candidate_gt_three hl).trans hd) hn.1 hc
  by_contra! h
  linarith [mul_nonneg h ha.le, hn.2]

/-- Every positive parameter has the proposed upper bound, including in the gap. -/
theorem planar_upper_bound (lam : ℝ) (hl : 0 < lam) : Fcrit lam ∈ upperBounds (goodDims lam) := by
  intro D hD
  by_contra! h
  obtain ⟨n,hn⟩ := minimum_exists lam
  obtain ⟨c,hc,hp⟩ := hD.2 D hD.1 le_rfl n (by have := hn.1; omega)
  exact (depth_above_candidate hl hn h hc).not_ge (hp _ (by have := hn.1; omega))

theorem sup_le_candidate {lam : ℝ} (hl : 0 < lam) : sSup (goodDims lam) ≤ Fcrit lam := by
  rcases (goodDims lam).eq_empty_or_nonempty with he|hne
  · rw [he, Real.sSup_empty]
    linarith [candidate_gt_three hl]
  exact csSup_le hne (planar_upper_bound lam hl)

theorem above_quadratic_range {lam : ℝ} (hl : 3 < lam) :
    sSup (goodDims lam) < (lam + 2)^2 + 1 := by
  apply lt_of_le_of_lt (sup_le_candidate (by linarith : 0 < lam))
  apply lt_of_le_of_lt (candidate_le lam (by decide : 3 ≤ 4))
  norm_num
  nlinarith

end CriticalDimensionCheungHillmanRemmenPlanar
