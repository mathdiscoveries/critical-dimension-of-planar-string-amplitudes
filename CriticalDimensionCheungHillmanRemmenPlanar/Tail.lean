module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Bounded
public import CriticalDimensionCheungHillmanRemmenPlanar.Extremes

/-!
# Separation of the asymptotic estimate from the gap theorem
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- For an arbitrary cutoff at floor two the classification, gap criterion
and finiteness of the union do not require any larger-parameter estimate. -/
theorem gap_consequences :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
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
  intro uniform
  have h := (uniform_reduction bounded_strict)
  refine ⟨?_,?_⟩
  · intro x₀ C _ hx hu
    exact cutoff_gt_five (C:=C) hx (fun x h n hn hb c hc => (hu x h n hn hb c hc).1)
  intro C hC
  have ht : ∀ x₀ : ℝ, 1 < x₀ → ∃ K : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ l L : ℕ, 3 ≤ L → K ≤ max ((l+2*L+1:ℕ):ℝ) x →
      ∀ c, IsCoeffs x (Fcrit x) (l+2*L+1) c → 0 < c l := by
    intro x₀ hx₀
    refine ⟨C,?_⟩
    intro x hx l L hL hu c hc
    rcases le_total x 6 with h6|h6
    · exact bounded_strict x (by linarith) h6 l L hL c hc
    exact (hC x (by linarith) _ (by omega) hu c hc).1 l (by omega) ⟨L,by omega⟩ (by omega)
  exact (h ht).2.2 C hC

/-- The remaining uniform assertion is equivalent to boundedness in the
level alone, restricted to the indicated range of parameter and spin. -/
theorem uniform_iff_bounded :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) ↔
    BddAbove {m : ℕ | ∃ (a : ℝ) (l L : ℕ) (c : ℕ → ℝ),
      m = l+2*L+1 ∧ 6 < a ∧ a < 5*(m:ℝ) ∧ (2*(l:ℝ) < m ∨ (l:ℝ) < 54*a) ∧
      3 ≤ L ∧ IsCoeffs a (Fcrit a) m c ∧ c l ≤ 0} := by
  intro uniform
  constructor
  · intro h
    obtain ⟨C,hC⟩ := h 2 (by norm_num)
    obtain ⟨N,hN⟩ := exists_nat_gt C
    refine ⟨N,?_⟩
    rintro m ⟨x,l,L,c,rfl,hx,_,_,hL,hc,hz⟩
    by_contra! hn
    have hu : C ≤ max ((l+2*L+1:ℕ):ℝ) x :=
      (hN.le.trans (Nat.cast_le.mpr hn.le)).trans (le_max_left _ _)
    exact hz.not_gt ((hC x (by linarith) _ (by omega) hu c hc).1 l
      (by omega) ⟨L,by omega⟩ (by omega))
  rintro ⟨N,hN⟩
  refine (uniform_reduction bounded_strict ?_).1
  intro x₀ hx₀
  refine ⟨5*(N+1:ℝ),?_⟩
  intro x hx l L hL hu c hc
  rcases le_or_gt x 6 with h6|h6
  · exact bounded_strict x (by linarith) h6 l L hL c hc
  by_cases he : 5*((l:ℝ)+2*L+1) ≤ x ∨ ((l:ℝ)+2*L+1 ≤ 2*l ∧ 54*x ≤ l)
  · exact strict_extreme (by linarith) l L he hc
  push Not at he
  by_contra! hz
  have hn : l+2*L+1 ≤ N := by
    apply hN
    refine ⟨x,l,L,c,rfl,h6,?_,?_,hL,hc,hz⟩
    · push_cast
      exact he.1
    push_cast
    exact or_iff_not_imp_left.mpr (fun e => he.2 (le_of_not_gt e))
  have hn' : ((l+2*L+1:ℕ):ℝ) ≤ N := by exact_mod_cast hn
  push_cast at hn' hu
  rcases le_max_iff.mp hu with h|h <;> linarith [he.1,Nat.cast_nonneg (α:=ℝ) N]

end CriticalDimensionCheungHillmanRemmenPlanar
