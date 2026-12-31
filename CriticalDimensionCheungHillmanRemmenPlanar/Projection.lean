module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Difference

/-!
# A finite spin functional and the connection coefficients
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

/-- Spin i functional for index μ, truncated at p = m. The factor ρ rescales
the variable before projection. The normalization on spin i is (μ)ᵢ. -/
def project (μ ρ : ℝ) (i m : ℕ) (P : ℝ[X]) : ℝ :=
  ∑ p ∈ range (m+1), P.coeff (i+2*p) * ρ^(i+2*p) * (Nat.factorial (i+2*p) : ℝ) /
    (2^(i+2*p) * (Nat.factorial p : ℝ) * rise (μ+i+1) p)

theorem basis_at (α : ℝ) (i n p : ℕ) (hp : p ≤ n) :
    (basisPoly α (i+2*n)).coeff (i+2*p) =
    (-1:ℝ)^(n-p) * rise α (i+n+p) * 2^(i+2*p) /
      ((Nat.factorial (n-p):ℝ) * (Nat.factorial (i+2*p):ℝ)) := by
  rw [basisPoly, finsetSum_coeff, sum_eq_single (n-p)]
  · rw [coeff_C_mul_X_pow, show i+2*n-2*(n-p) = i+2*p by omega,
      show i+2*n-(n-p) = i+n+p by omega, ite_eq_left rfl]
    rfl
  · intro j hj h
    simp only [mem_range] at hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp only [mem_range]; omega

theorem project_off {i j : ℕ} (h : ¬ ∃ n, j = i+2*n) (μ ρ α : ℝ) (m : ℕ) :
    project μ ρ i m (basisPoly α j) = 0 := by
  apply sum_eq_zero
  intro p _
  rw [basisPoly, finsetSum_coeff, sum_eq_zero, zero_mul, zero_mul, zero_div]
  intro k hk
  simp only [mem_range] at hk
  rw [coeff_C_mul_X_pow, ite_eq_right (fun he => h ⟨p+k,by omega⟩)]

theorem project_basis {μ : ℝ} (hμ : 0 < μ) (ρ α : ℝ) (i m n : ℕ) (hn : n ≤ m) :
    project μ ρ i m (basisPoly α (i+2*n)) =
    rise α (i+n) * ρ^i / (Nat.factorial n : ℝ) *
      (fwdDiff 1)^[n] (ratioSeq (α+↑(i+n)) (μ+i+1) (ρ^2)) 0 := by
  rw [project, ← sum_subset (range_mono (Nat.succ_le_succ hn)), fwdDiff_iter_eq_sum_shift, mul_sum]
  · apply sum_congr rfl
    intro p hp
    have hp' : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [basis_at α i n p hp', rise_add α (i+n) p, pow_add ρ, pow_mul,
      nsmul_one, zero_add, zsmul_eq_mul, ratioSeq]
    have hf : (n.choose p:ℝ) * Nat.factorial p * Nat.factorial (n-p) = Nat.factorial n := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp'
    have h1 := Nat.factorial_pos p
    have h2 := Nat.factorial_pos (n-p)
    have h3 := Nat.factorial_pos (i+2*p)
    have h4 := Nat.factorial_pos n
    have h5 := rise_pos (show 0 < μ+i+1 by positivity) p
    push_cast
    field_simp
    rw [← hf]
    ring
  · intro p _ hp
    simp only [mem_range] at hp
    rw [basis_above α (by omega), zero_mul, zero_mul, zero_div]

theorem project_diagonal {μ : ℝ} (hμ : 0 < μ) (i m j : ℕ) (hj : j ≤ m) :
    project μ 1 i m (basisPoly μ j) = if j = i then rise μ i else 0 := by
  by_cases h : ∃ n, j = i+2*n
  · obtain ⟨n,rfl⟩ := h
    rw [project_basis hμ _ _ _ _ _ (by omega)]
    cases n with
    | zero => simp [ratioSeq, rise]
    | succ n =>
      rw [one_pow, one_pow, diff_boundary (by positivity) n (by push_cast; ring),
        mul_zero, ite_eq_right (by omega)]
  rw [project_off h, ite_eq_right (fun he => h ⟨0,by omega⟩)]

theorem project_pos {μ ρ α : ℝ} (hμ : 0 < μ) (hr : 1 ≤ ρ) (ha : μ < α)
    (i m n : ℕ) (hn : n ≤ m) :
    0 < project μ ρ i m (basisPoly α (i+2*n)) := by
  rw [project_basis hμ _ _ _ _ _ hn]
  have hr' : 0 < ρ := by linarith
  have hp := rise_pos (hμ.trans ha) (i+n)
  have hf := Nat.factorial_pos n
  exact mul_pos (by positivity) (diff_positive (by positivity) (by nlinarith) n
    (by push_cast; linarith))

theorem project_nonneg {μ ρ α : ℝ} (hμ : 0 < μ) (hr : 1 ≤ ρ) (ha : μ ≤ α)
    (i m j : ℕ) (hj : j ≤ m) :
    0 ≤ project μ ρ i m (basisPoly α j) := by
  by_cases h : ∃ n, j = i+2*n
  · obtain ⟨n,rfl⟩ := h
    rw [project_basis hμ _ _ _ _ _ (by omega)]
    have hr' : 0 < ρ := by linarith
    have hp := rise_pos (hμ.trans_le ha) (i+n)
    exact mul_nonneg (by positivity) (diff_nonneg (by positivity) (by nlinarith) n
      (by push_cast; linarith))
  exact (project_off h _ _ _ _).ge

end CriticalDimensionCheungHillmanRemmenPlanar
