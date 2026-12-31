module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Tail
public import CriticalDimensionCheungHillmanRemmenPlanar.Band20
public import CriticalDimensionCheungHillmanRemmenPlanar.Band16
public import CriticalDimensionCheungHillmanRemmenPlanar.Band12
public import CriticalDimensionCheungHillmanRemmenPlanar.Band11
public import CriticalDimensionCheungHillmanRemmenPlanar.Band10
public import CriticalDimensionCheungHillmanRemmenPlanar.Band9
public import CriticalDimensionCheungHillmanRemmenPlanar.Band8
public import CriticalDimensionCheungHillmanRemmenPlanar.Band6

/-!
# Uniform positivity and the critical dimension law
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Stencil

/-- Combine the interval certificates before selecting a limiting failed row. -/
theorem cover_all : rowCover := by
  have hc := Stencil.join band20 (Stencil.join band16 (Stencil.join band12 (Stencil.join band11 (Stencil.join band10
    (Stencil.join band9 (Stencil.join band8 band6))))))
  intro t ht ht5
  apply hc t ht
  · rw [Int.cast_zero]
    exact mul_nonneg ht.le scale_pos.le
  · norm_num [scale]
    linarith


/-- Theorem 4 (Uniform signs and finite reduction). Uniform positivity has one cutoff for all levels, spins and
parameters above the given floor. Any such cutoff at floor two gives the
common threshold for the sign classification and the finite reduction. -/
theorem planar_uniform_positivity_and_gap :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) ∧
    (∀ lam₀ C : ℝ, 1 < lam₀ → lam₀ ≤ 2 → uniform lam₀ C → 5 < C) ∧
    ∀ C : ℝ, uniform 2 C →
      let Λ := max 6 C
      6 ≤ Λ ∧
      (∀ lam : ℝ, 0 < lam → (lam ≤ 6 ∨ Λ ≤ lam) →
        IsLUB (goodDims lam) (Fcrit lam) ∧
        (∀ D : ℝ, 3 < D → D < Fcrit lam → ∀ n : ℕ, 1 ≤ n →
          ∀ c : ℕ → ℝ, IsCoeffs lam D n c → ∀ l : ℕ, l < n →
            Even (n - 1 - l) → 0 < c l) ∧
        (∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n ∧
          ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c → ∀ l : ℕ, l < n →
            Even (n - 1 - l) → (c l = 0 ↔
              (Minimizer lam n ∧ l + 3 = n) ∨ (lam = 2 ∧ n = 5 ∧ l = 0)))) ∧
      (∀ lam : ℝ, 6 < lam → lam < Λ →
        max (163 / 3) (3 * lam + 5) ≤ sSup (goodDims lam) ∧
        sSup (goodDims lam) ≤ Fcrit lam ∧
        (sSup (goodDims lam) = Fcrit lam ↔
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) < Λ → ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
            ∀ l : ℕ, l + 5 ≤ n → 0 ≤ c l)) ∧
      ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, Set.OrdConnected I) ∧
        {lam : ℝ | 6 < lam ∧ lam < Λ ∧ sSup (goodDims lam) ≠ Fcrit lam} = ⋃₀ A := by
  exact ⟨uniform_of_cover cover_all,gap_consequences⟩

/-- The critical dimension formula for small and sufficiently large positive
parameters, with the upper bound on the entire positive axis. -/
theorem planar_critical_dimension_large :
    (∀ lam : ℝ, 0 < lam → Fcrit lam ∈ upperBounds (goodDims lam)) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 6 → IsLUB (goodDims lam) (Fcrit lam)) ∧
    ∃ Lam : ℝ, ∀ lam : ℝ, Lam ≤ lam → IsLUB (goodDims lam) (Fcrit lam) := by
  obtain ⟨C,hC⟩ := planar_uniform_positivity_and_gap.1 2 (by norm_num)
  obtain ⟨hΛ,hr,_⟩ := planar_uniform_positivity_and_gap.2.2 C hC
  obtain ⟨hu,hb,Λ,_,ht⟩ := critical_of_ranges hΛ (fun x hx hh => (hr x hx hh).1)
  exact ⟨hu,hb,Λ,ht⟩

end CriticalDimensionCheungHillmanRemmenPlanar
