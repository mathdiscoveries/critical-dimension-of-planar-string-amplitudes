module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Endpoint
public import CriticalDimensionCheungHillmanRemmenPlanar.Projection

/-!
# Changing dimension and parameter by a single projection identity
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

theorem project_sum (μ ρ α : ℝ) (i m : ℕ) (c : ℕ → ℝ) :
    project μ ρ i m (∑ j ∈ range (m+1), C (c j) * basisPoly α j) =
      ∑ j ∈ range (m+1), c j * project μ ρ i m (basisPoly α j) := by
  simp only [project, finsetSum_coeff, coeff_C_mul, sum_mul, sum_div, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  ring

theorem project_extract {μ : ℝ} (hμ : 0 < μ) {i m : ℕ} (hi : i ≤ m) (c : ℕ → ℝ) :
    project μ 1 i m (∑ j ∈ range (m+1), C (c j) * basisPoly μ j) = c i * rise μ i := by
  rw [project_sum, sum_eq_single i]
  · rw [project_diagonal hμ _ _ _ hi, ite_eq_left rfl]
  · intro j hj hne
    rw [project_diagonal hμ _ _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj)),
      ite_eq_right hne, mul_zero]
  · exact fun h => False.elim (h (mem_range.mpr (Nat.lt_succ_iff.mpr hi)))

theorem scale_coeff (P : ℝ[X]) (ρ : ℝ) (k : ℕ) :
    (P.comp (C ρ * X)).coeff k = P.coeff k * ρ^k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

theorem scale_residue (m : ℕ) {d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    (residue d m).comp (C (d'/d) * X) = C ((d'/d)^m) * residue d' m := by
  apply Polynomial.funext
  intro x
  simp only [eval_comp, eval_mul, eval_C, eval_X, residue, eval_prod, eval_add]
  have he : (d'/d)^m = ∏ _i ∈ range m, d'/d := by rw [prod_const,card_range]
  rw [he, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  field_simp

theorem project_residue (μ : ℝ) (i m : ℕ) {d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    project μ (d'/d) i m (residue d m) = (d'/d)^m * project μ 1 i m (residue d' m) := by
  rw [project, project, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← scale_coeff, scale_residue _ hd hd', coeff_C_mul, one_pow]
  ring

theorem transfer_identity {lam lam' D D' : ℝ} (hl : 0 < lam) (hl' : 0 < lam') (hd : 3 < D')
    {m : ℕ} {c b : ℕ → ℝ} (hc : IsCoeffs lam D (m+1) c) (hb : IsCoeffs lam' D' (m+1) b)
    {i : ℕ} (hi : i ≤ m) :
    let ρ := (m+lam')/(m+lam)
    let μ := (D'-3)/2
    (∑ j ∈ range (m+1), c j * project μ ρ i m (basisPoly ((D-3)/2) j)) =
      ρ^m * (b i * rise μ i) := by
  dsimp only
  rw [← project_sum, ← expansion_identity.mp hc, project_residue _ _ _
    (by positivity) (by positivity), expansion_identity.mp hb,
    project_extract (by linarith) hi]

theorem transfer_nonneg {lam lam' D D' : ℝ} (hl : 0 < lam) (hl' : lam ≤ lam')
    (hd : 3 < D') (hd' : D' ≤ D) {m : ℕ} {c b : ℕ → ℝ}
    (hc : IsCoeffs lam D (m+1) c) (hp : ∀ j, j < m+1 → 0 ≤ c j)
    (hb : IsCoeffs lam' D' (m+1) b) (i : ℕ) (hi : i < m+1) : 0 ≤ b i := by
  have hr : 1 ≤ ((m:ℝ)+lam')/(m+lam) := (one_le_div (by positivity)).mpr (by linarith)
  have hμ : 0 < (D'-3)/2 := by linarith
  have he := transfer_identity hl (hl.trans_le hl') hd hc hb (Nat.lt_succ_iff.mp hi)
  apply nonneg_of_mul_nonneg_left _ (rise_pos hμ i)
  apply nonneg_of_mul_nonneg_right _ (pow_pos (zero_lt_one.trans_le hr) m)
  rw [← he]
  apply sum_nonneg
  intro j hj
  exact mul_nonneg (hp j (mem_range.mp hj)) (project_nonneg hμ hr (by linarith) _ _ _
    (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem lower_strict {lam D D' : ℝ} (hl : 0 < lam) (hd : 3 < D') (hd' : D' < D)
    {m : ℕ} (h : AllNonneg lam D (m+1)) {b : ℕ → ℝ} (hb : IsCoeffs lam D' (m+1) b)
    (i : ℕ) (hi : i < m+1) (heven : Even (m-i)) : 0 < b i := by
  obtain ⟨c,hc,hp⟩ := h
  have hμ : 0 < (D'-3)/2 := by linarith
  have he := transfer_identity hl hl hd hc hb (Nat.lt_succ_iff.mp hi)
  have hr : 1 ≤ ((m:ℝ)+lam)/(m+lam) := le_of_eq (div_self (by positivity)).symm
  apply pos_of_mul_pos_left _ (rise_pos hμ i).le
  apply pos_of_mul_pos_right _ (pow_pos (zero_lt_one.trans_le hr) m).le
  rw [← he]
  apply sum_pos'
  · intro j hj
    exact mul_nonneg (hp j (mem_range.mp hj)) (project_nonneg hμ hr (by linarith) _ _ _
      (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  refine ⟨m,mem_range.mpr (by omega),mul_pos (leading_pos (hd.trans hd') hc) ?_⟩
  obtain ⟨n,hn⟩ := heven
  have hpos := project_pos hμ hr (show (D'-3)/2 < (D-3)/2 by linarith) i m n (by omega)
  rwa [show i+2*n=m by omega] at hpos

theorem all_transfer {lam lam' D D' : ℝ} (hl : 0 < lam) (hl' : lam ≤ lam')
    (hd : 3 < D') (hd' : D' ≤ D) {n : ℕ} (hn : 1 ≤ n) (h : AllNonneg lam D n) :
    AllNonneg lam' D' n := by
  obtain _|m := n
  · omega
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨b,hb,_⟩ := (planar_expansion lam' D' _ (hl.trans_le hl') hd hn).2
  exact ⟨b,hb,transfer_nonneg hl hl' hd hd' hc hp hb⟩

end CriticalDimensionCheungHillmanRemmenPlanar
