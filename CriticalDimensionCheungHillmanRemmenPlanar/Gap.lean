module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.SignPoly
public import CriticalDimensionCheungHillmanRemmenPlanar.Cells

/-!
# Finite decomposition of the exceptional parameter set under a cutoff
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Set

/-- The bound on the minimizing index is deliberately coarse. -/
theorem bounded_minimizer {x Λ : ℝ} (hx : 6 < x) (hu : x < Λ) {M : ℕ}
    (hm : Minimizer x M) : (M:ℝ) < 4 + 3*Λ^2 := by
  rcases ((minimizer_iff x hm.1).mp hm).1 with h|h
  · rw [h]
    push_cast
    nlinarith
  have h₀ : (3:ℝ) ≤ M := by exact_mod_cast hm.1
  nlinarith [sq_lt_sq' (by linarith : -Λ < x-1) (by linarith : x-1 < Λ)]

theorem gap_cells_of_level (Λ C : ℝ)
    (hu : ∀ x : ℝ, 6 < x → x < Λ → ∀ n : ℕ, 1 ≤ n → C ≤ (n:ℝ) →
      ∀ c, IsCoeffs x (Fcrit x) n c →
      ∀ i : ℕ, i < n → Even (n-1-i) → i+3 ≠ n → 0 < c i) :
    ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, Set.OrdConnected I) ∧
      {x : ℝ | 6 < x ∧ x < Λ ∧ sSup (goodDims x) ≠ Fcrit x} = ⋃₀ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max C (4+3*Λ^2))
  let s := {t : ℕ × ℕ × ℕ | t.1 < N ∧ 2 ≤ t.2.2 ∧ ((t.2.1+2*t.2.2+1:ℕ):ℝ) < C}
  have hs : s.Finite := by
    have hf := (Finset.range N).finite_toSet
    apply (hf.prod (hf.prod hf)).subset
    rintro ⟨M,l,L⟩ ⟨hm,_,hn⟩
    have h : l+2*L+1 < N := by exact_mod_cast hn.trans ((le_max_left _ _).trans_lt hN)
    exact ⟨Finset.mem_range.mpr hm,Finset.mem_range.mpr (by change l < N; omega),Finset.mem_range.mpr (by change L < N; omega)⟩
  choose Q hQ using sign_polynomial
  let f := fun t : ℕ × ℕ × ℕ =>
    {x : ℝ | (6 < x ∧ x < Λ ∧ Minimizer x t.1) ∧ (Q t.1 t.2.1 t.2.2).eval x < 0}
  obtain ⟨A,hA,ho,he⟩ := cells_union hs f
    (fun t _ => negative_cells _ _ (minimizer_cell Λ t.1))
  refine ⟨A,hA,ho,?_⟩
  rw [← he]
  ext x
  constructor
  · rintro ⟨hx,hy,hne⟩
    have h0 : 0 < x := by linarith
    obtain ⟨M,hm⟩ := minimum_exists x
    have hM : M < N := by
      exact_mod_cast
        (bounded_minimizer hx hy hm).trans ((le_max_right _ _).trans_lt hN)
    have hbad := mt (finite_reduction h0 (hu x hx hy)).mpr hne
    push Not at hbad
    obtain ⟨n,hn,hn',c,hc,l,hl,hneg⟩ := hbad
    obtain _|m := n
    · omega
    rcases Nat.even_or_odd (m-l) with ⟨L,hL⟩|ho'
    · have h : m = l+2*L := by omega
      subst m
      apply mem_iUnion₂.mpr
      exact ⟨(M,l,L),⟨hM,by change 2 ≤ L; omega,hn'⟩, ⟨hx,hy,hm⟩,
        (hQ M l L x h0 hm c hc).mp hneg⟩
    · exact False.elim (hneg.ne (odd_zero (candidate_gt_three h0) hc l (by omega) ho'))
  · intro h
    obtain ⟨⟨M,l,L⟩,⟨_,hL,hn⟩,⟨hx,hy,hm⟩,hq⟩ := mem_iUnion₂.mp h
    change 2 ≤ L at hL
    have h0 : 0 < x := by linarith
    refine ⟨hx,hy,fun heq => ?_⟩
    obtain ⟨c,hc,hp⟩ := endpoint_necessary h0 heq (l+2*L+1) (by omega)
    exact ((hQ M l L x h0 hm c hc).mpr hq).not_ge (hp l (by omega))

theorem gap_cells (Λ : ℝ)
    (hu : ∀ x : ℝ, 6 < x → x < Λ → ∀ n : ℕ, 1 ≤ n → Λ ≤ (n:ℝ) →
      ∀ c, IsCoeffs x (Fcrit x) n c →
      ∀ i : ℕ, i < n → Even (n-1-i) → i+3 ≠ n → 0 < c i) :
    ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, Set.OrdConnected I) ∧
      {x : ℝ | 6 < x ∧ x < Λ ∧ sSup (goodDims x) ≠ Fcrit x} = ⋃₀ A :=
  gap_cells_of_level Λ Λ hu

end CriticalDimensionCheungHillmanRemmenPlanar
