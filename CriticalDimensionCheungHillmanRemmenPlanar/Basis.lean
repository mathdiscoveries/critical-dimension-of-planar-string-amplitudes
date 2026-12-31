module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Minimum
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Triangular expansion in the Gegenbauer basis
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

/-- Polynomial realization of the finite sum defining the partial-wave basis. -/
def basisPoly (α : ℝ) (l : ℕ) : ℝ[X] :=
  ∑ j ∈ range (l / 2 + 1),
    C ((-1 : ℝ) ^ j * (∏ i ∈ range (l - j), (α + (i : ℝ))) *
      2 ^ (l - 2*j) / ((Nat.factorial j : ℝ) * (Nat.factorial (l - 2*j) : ℝ))) *
      X ^ (l - 2*j)

theorem basis_eval (α : ℝ) (l : ℕ) (x : ℝ) : (basisPoly α l).eval x = gegen α l x := by
  rw [basisPoly, eval_finsetSum, gegen]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  ring

theorem basis_above (α : ℝ) {l k : ℕ} (h : l < k) : (basisPoly α l).coeff k = 0 := by
  rw [basisPoly, finsetSum_coeff]
  apply sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem basis_top (α : ℝ) (l : ℕ) : (basisPoly α l).coeff l =
    (∏ i ∈ range l, (α + (i : ℝ))) * 2^l / (Nat.factorial l : ℝ) := by
  rw [basisPoly, finsetSum_coeff, sum_eq_single 0]
  · simp
  · intro j hj hj0
    simp only [mem_range] at hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp

theorem basis_pos {α : ℝ} (ha : 0 < α) (l : ℕ) : 0 < (basisPoly α l).coeff l := by
  rw [basis_top]
  have hp : 0 < ∏ i ∈ range l, (α + (i : ℝ)) := prod_pos fun _ _ => by positivity
  have hf := Nat.factorial_pos l
  positivity

theorem basis_subtwo (α : ℝ) (l : ℕ) :
    (basisPoly α (l+2)).coeff l * (4 * (α + l + 1)) =
    -(basisPoly α (l+2)).coeff (l+2) * (l+2:ℝ) * (l+1:ℝ) := by
  rw [basis_top, basisPoly, finsetSum_coeff, sum_eq_single 1]
  · rw [coeff_C_mul_X_pow, ite_eq_left (by omega), show l+2-1=l+1 by omega,
      show l+2-2*1=l by omega, prod_range_succ _ (l+1),
      Nat.factorial_succ (l+1), Nat.factorial_succ l, pow_add]
    norm_num
    have hf := Nat.factorial_pos l
    field_simp
    ring
  · intro j hj h
    simp only [mem_range] at hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · simp only [mem_range]; omega

theorem basis_parity (α x : ℝ) (l : ℕ) :
    gegen α l (-x) = (-1)^l * gegen α l x := by
  rw [gegen, gegen, mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have he : (-1:ℝ)^(l-2*j) = (-1:ℝ)^l := by
    conv => rhs; rw [show l = l-2*j+2*j by omega, pow_add, pow_mul]
    norm_num
  rw [show 2 * -x = -1 * (2*x) by ring, mul_pow, he]
  ring

/-- Eliminate the highest power at each stage. -/
theorem basis_span {α : ℝ} (ha : 0 < α) (n : ℕ) (p : ℝ[X])
    (hp : ∀ j, n ≤ j → p.coeff j = 0) :
    ∃ c : ℕ → ℝ, p = ∑ i ∈ range n, C (c i) * basisPoly α i := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    ext j
    simp [hp]
  | succ n ih =>
    let a := p.coeff n / (basisPoly α n).coeff n
    have hq : ∀ j, n ≤ j → (p - C a * basisPoly α n).coeff j = 0 := by
      intro j hj
      rw [coeff_sub, coeff_C_mul]
      rcases hj.eq_or_lt with rfl|h
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ (basis_pos ha _).ne').symm
      rw [hp j h, basis_above α h, mul_zero, sub_zero]
    obtain ⟨c,hc⟩ := ih _ hq
    refine ⟨fun i => if i = n then a else c i, ?_⟩
    simp only [sum_range_succ, ite_true]
    rw [← sub_eq_iff_eq_add, hc]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (mem_range.mp hi).ne]

theorem basis_last (α : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ range (n+1), C (c i) * basisPoly α i).coeff n =
      c n * (basisPoly α n).coeff n := by
  rw [finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add, coeff_C_mul]
  intro i hi
  rw [coeff_C_mul, basis_above α (mem_range.mp hi), mul_zero]

theorem basis_unique {α : ℝ} (ha : 0 < α) (n : ℕ) (c d : ℕ → ℝ)
    (he : ∀ x, (∑ i ∈ range n, c i * gegen α i x) =
      ∑ i ∈ range n, d i * gegen α i x) :
    ∀ l : ℕ, l < n → c l = d l := by
  have h : (∑ i ∈ range n, C (c i) * basisPoly α i) =
      ∑ i ∈ range n, C (d i) * basisPoly α i := by
    apply Polynomial.funext
    intro x
    simpa only [eval_finsetSum, eval_mul, eval_C, basis_eval] using he x
  clear he
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := congrArg (fun p : ℝ[X] => p.coeff n) h
    simp only [basis_last] at hn
    have hg := mul_right_cancel₀ (basis_pos ha n).ne' hn
    rw [sum_range_succ, sum_range_succ, hg] at h
    intro l hl
    rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl|g
    · exact hg
    exact ih (add_right_cancel h) l g

end CriticalDimensionCheungHillmanRemmenPlanar
