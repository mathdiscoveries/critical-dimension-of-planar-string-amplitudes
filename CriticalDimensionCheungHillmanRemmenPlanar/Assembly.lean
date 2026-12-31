module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First
public import CriticalDimensionCheungHillmanRemmenPlanar.Exit
public import CriticalDimensionCheungHillmanRemmenPlanar.DepthTwo
public import CriticalDimensionCheungHillmanRemmenPlanar.Stability
public import CriticalDimensionCheungHillmanRemmenPlanar.Gap

/-!
# Reductions of the remaining dimension statements to strict positivity
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- The only endpoint estimates needed here start at depth three.
Depth two includes the exceptional scalar. -/
theorem classification {lam : ℝ} (hl : 0 < lam)
    (h : ∀ l L : ℕ, 3 ≤ L → ∀ c, IsCoeffs lam (Fcrit lam) (l+2*L+1) c → 0 < c l) :
        IsLUB (goodDims lam) (Fcrit lam) ∧
        (∀ D : ℝ, 3 < D → D < Fcrit lam → ∀ n : ℕ, 1 ≤ n →
          ∀ c : ℕ → ℝ, IsCoeffs lam D n c → ∀ l : ℕ, l < n →
            Even (n - 1 - l) → 0 < c l) ∧
        (∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n ∧
          ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c → ∀ l : ℕ, l < n →
            Even (n - 1 - l) → (c l = 0 ↔
              (Minimizer lam n ∧ l + 3 = n) ∨ (lam = 2 ∧ n = 5 ∧ l = 0))) := by
  have hd := candidate_gt_three hl
  have hs (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℝ) (hc : IsCoeffs lam (Fcrit lam) n c)
      (l : ℕ) (hi : l < n) (hev : Even (n-1-l)) :
      0 ≤ c l ∧ (c l = 0 ↔ (Minimizer lam n ∧ l + 3 = n) ∨ (lam = 2 ∧ n = 5 ∧ l = 0)) := by
    obtain ⟨L,hL⟩ := hev
    have he : n = l+2*L+1 := by omega
    subst n
    by_cases h0 : L = 0
    · subst L
      have hp : 0 < c l := leading_pos hd hc
      exact ⟨hp.le, iff_of_false hp.ne' (by omega)⟩
    by_cases h1 : L = 1
    · subst L
      have hp := depth_at_candidate hl (by omega) hc
      rw [show l+2*1+1-3 = l by omega] at hp
      exact ⟨hp.1, hp.2.trans ⟨fun h => Or.inl ⟨h,by omega⟩, fun h => h.elim And.left (by rintro ⟨_,h1',h2'⟩; omega)⟩⟩
    by_cases he : L = 2
    · subst L
      have hp := depth_two hl l hc
      refine ⟨hp.1,hp.2.trans ?_⟩
      constructor
      · rintro ⟨h,rfl⟩
        exact Or.inr ⟨h,rfl,rfl⟩
      rintro (⟨_,h⟩|⟨h,_,h'⟩)
      · omega
      exact ⟨h,h'⟩
    have hp := h l L (by omega) c hc
    refine ⟨hp.le, iff_of_false hp.ne' ?_⟩
    rintro (⟨_,hi'⟩|⟨_,h2',h3'⟩) <;> omega
  have hp (n : ℕ) (hn : 1 ≤ n) : AllNonneg lam (Fcrit lam) n := by
    obtain ⟨c,hc,_,ho⟩ := (planar_expansion lam _ n hl hd hn).2
    refine ⟨c,hc,fun i hi => ?_⟩
    rcases Nat.even_or_odd (n-1-i) with hev|hodd
    · exact (hs n hn c hc i hi hev).1
    exact (ho i hi hodd).ge
  refine ⟨endpoint_lub hl hp, ?_, fun n hn =>
    ⟨hp _ hn,fun c hc i hi hev => (hs n hn c hc i hi hev).2⟩⟩
  intro D hd' hu n hn c hc
  obtain _|m := n
  · omega
  exact lower_strict hl hd' hu (hp _ hn) hc

/-- Assemble the two ranges and the finite gap test from the two
strict estimates, using the universal depth-one and depth-two tests separately. -/
theorem uniform_reduction
    (small : ∀ x : ℝ, 0 < x → x ≤ 6 → ∀ l L : ℕ, 3 ≤ L →
      ∀ c, IsCoeffs x (Fcrit x) (l+2*L+1) c → 0 < c l)
    (large : ∀ x₀ : ℝ, 1 < x₀ → ∃ C : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∀ l L : ℕ, 3 ≤ L → C ≤ max ((l+2*L+1:ℕ):ℝ) x →
      ∀ c, IsCoeffs x (Fcrit x) (l+2*L+1) c → 0 < c l) :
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
  intro uniform
  refine ⟨?_, ?_, ?_⟩
  · intro x₀ hx₀
    obtain ⟨C,hC⟩ := large x₀ hx₀
    refine ⟨max 6 C,?_⟩
    intro x hx n hn hu c hc
    have hx' : 0 < x := by linarith
    refine ⟨?_,fun h => depth_at_candidate hx' h hc⟩
    rintro l hi ⟨L,hL⟩ he
    have en : n = l+2*L+1 := by omega
    subst n
    by_cases h0 : L = 0
    · subst L
      exact leading_pos (candidate_gt_three hx') hc
    by_cases h2 : L = 2
    · subst L
      have hp := depth_two hx' l hc
      apply lt_of_le_of_ne hp.1
      intro hz
      obtain ⟨rfl,rfl⟩ := hp.2.mp hz.symm
      have hu' := (le_max_left (6:ℝ) C).trans hu
      norm_num at hu'
    exact hC x hx l L (by omega) ((le_max_right _ _).trans hu) c hc
  · intro x₀ C _ hx hu
    exact cutoff_gt_five (C:=C) hx (fun x h n hn hb c hc => (hu x h n hn hb c hc).1)
  intro C hC Λ
  have ht (x : ℝ) (hx : 6 < x) (n : ℕ) (hn : 1 ≤ n) (hu : Λ ≤ (n:ℝ))
      (c : ℕ → ℝ) (hc : IsCoeffs x (Fcrit x) n c) :=
    (hC x (by linarith) n hn (((le_max_right 6 C).trans hu).trans (le_max_left _ _)) c hc).1
  refine ⟨le_max_left _ _, ?_, ?_, gap_cells Λ (fun x hx _ => ht x hx)⟩
  · intro x hx hr
    apply classification hx
    rcases hr with h|h
    · exact small x hx h
    have h6 : 6 ≤ x := (le_max_left _ _).trans h
    intro l L hL c hc
    exact (hC x (by linarith) _ (by omega) (((le_max_right 6 C).trans h).trans
      (le_max_right _ _)) c hc).1 l (by omega) ⟨L,by omega⟩ (by omega)
  · intro x hx _
    have h0 : 0 < x := by linarith
    have h6 := classification (by norm_num : (0:ℝ) < 6) (small 6 (by norm_num) le_rfl)
    have he := (endpoint_criterion (by norm_num : (0:ℝ) < 6)).mpr (fun n hn => (h6.2.2 n hn).1)
    rw [candidate_six] at he
    refine ⟨max_le (he ▸ sup_mono (by norm_num : (0:ℝ) < 6) hx.le)
      (planar_global_bounds x h0).2.2.2.1, sup_le_candidate h0,
      finite_reduction h0 (ht x hx)⟩

theorem critical_of_ranges {Λ : ℝ} (hΛ : 6 ≤ Λ)
    (hr : ∀ x : ℝ, 0 < x → (x ≤ 6 ∨ Λ ≤ x) → IsLUB (goodDims x) (Fcrit x)) :
    (∀ lam : ℝ, 0 < lam → Fcrit lam ∈ upperBounds (goodDims lam)) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 6 → IsLUB (goodDims lam) (Fcrit lam)) ∧
    ∃ Lam : ℝ, 6 ≤ Lam ∧ ∀ lam : ℝ, Lam ≤ lam → IsLUB (goodDims lam) (Fcrit lam) :=
  ⟨planar_upper_bound, fun _ hx hu => hr _ hx (.inl hu), Λ, hΛ,
    fun _ hl => hr _ (by linarith) (.inr hl)⟩

theorem quadratic_of_small
    (hr : ∀ x : ℝ, 0 < x → x ≤ 3 → IsLUB (goodDims x) (Fcrit x)) :
    (∀ lam : ℝ, 0 < lam → (sSup (goodDims lam) = (lam + 2)^2 + 1 ↔ lam ≤ 3)) ∧
      sSup (goodDims 1) = 10 ∧ sSup (goodDims 3) = 26 := by
  have h (x : ℝ) (hx : 0 < x) (hu : x ≤ 3) : sSup (goodDims x) = (x+2)^2+1 :=
    ((hr x hx hu).csSup_eq ⟨_,(planar_global_bounds x hx).1⟩).trans (candidate_quadratic hx hu)
  refine ⟨fun x hx => ⟨fun he => le_of_not_gt (fun hg =>
    (above_quadratic_range hg).ne he), h x hx⟩, ?_, ?_⟩
  · rw [h 1 (by norm_num) (by norm_num)]
    norm_num
  · rw [h 3 (by norm_num) le_rfl]
    norm_num

/-- The endpoint problem for arbitrary positive parameters can be
restricted to depths starting at three, even in the presence of the
exceptional scalar zero. -/
theorem endpoint_deep {a : ℝ} (ha : 0 < a) :
    sSup (goodDims a) = Fcrit a ↔
    ∀ l L : ℕ, 3 ≤ L → ∀ c, IsCoeffs a (Fcrit a) (l+2*L+1) c → 0 ≤ c l := by
  have hd := candidate_gt_three ha
  rw [endpoint_criterion ha]
  constructor
  · intro h l L _ c hc
    have hn : 1 ≤ l+2*L+1 := by omega
    obtain ⟨f,hf,hp⟩ := h _ hn
    obtain ⟨_,_,hu,_⟩ := (planar_expansion a _ _ ha hd hn).2
    rw [hu c hc l (by omega),← hu f hf l (by omega)]
    exact hp l (by omega)
  intro h n hn
  obtain ⟨c,hc,_,ho⟩ := (planar_expansion a _ n ha hd hn).2
  refine ⟨c,hc,fun l hi => ?_⟩
  rcases Nat.even_or_odd (n-1-l) with ⟨L,hL⟩|he
  · have en : n = l+2*L+1 := by omega
    subst n
    by_cases h0 : L = 0
    · subst L
      exact (leading_pos hd hc).le
    by_cases h1 : L = 1
    · subst L
      have hp := (depth_at_candidate ha (by omega) hc).1
      rwa [show l+2*1+1-3 = l by omega] at hp
    by_cases h2 : L = 2
    · subst L
      exact (depth_two ha l hc).1
    exact h l L (by omega) c hc
  exact (ho l hi he).ge

end CriticalDimensionCheungHillmanRemmenPlanar
