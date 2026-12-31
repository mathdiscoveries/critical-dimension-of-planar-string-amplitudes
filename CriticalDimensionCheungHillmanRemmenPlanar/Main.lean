module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Lower
public import CriticalDimensionCheungHillmanRemmenPlanar.Sign
public import CriticalDimensionCheungHillmanRemmenPlanar.Connection
public import CriticalDimensionCheungHillmanRemmenPlanar.Sharp
public import CriticalDimensionCheungHillmanRemmenPlanar.Exceptional
public import CriticalDimensionCheungHillmanRemmenPlanar.Circle
public import CriticalDimensionCheungHillmanRemmenPlanar.Recurrence
public import CriticalDimensionCheungHillmanRemmenPlanar.LevelFive

/-!
# The endpoint test and the finite reduction under a uniform cutoff
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem good_of_endpoint {lam D : ℝ} (hl : 0 < lam) (hd : 3 < D)
    (h : ∀ n : ℕ, 1 ≤ n → AllNonneg lam D n) : D ∈ goodDims lam :=
  ⟨hd, fun _ hd' hle n hn => all_transfer hl le_rfl hd' hle hn (h n hn)⟩

theorem endpoint_lub {lam : ℝ} (hl : 0 < lam)
    (h : ∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n) :
    IsLUB (goodDims lam) (Fcrit lam) :=
  ⟨planar_upper_bound lam hl, fun _ hu =>
    hu (good_of_endpoint hl (candidate_gt_three hl) h)⟩

theorem endpoint_criterion {lam : ℝ} (hl : 0 < lam) :
    sSup (goodDims lam) = Fcrit lam ↔ ∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n := by
  refine ⟨endpoint_necessary hl, fun h => ?_⟩
  exact (endpoint_lub hl h).csSup_eq ⟨_,good_of_endpoint hl (candidate_gt_three hl) h⟩

theorem good_mono {lam lam' : ℝ} (hl : 0 < lam) (hle : lam ≤ lam') :
    goodDims lam ⊆ goodDims lam' := by
  intro d hd
  exact ⟨hd.1, fun D hD hu n hn =>
    all_transfer hl hle hD le_rfl hn (hd.2 D hD hu n hn)⟩

theorem sup_mono {lam lam' : ℝ} (hl : 0 < lam) (hle : lam ≤ lam') :
    sSup (goodDims lam) ≤ sSup (goodDims lam') := by
  have hb : BddAbove (goodDims lam') := ⟨_,planar_upper_bound lam' (hl.trans_le hle)⟩
  rcases (goodDims lam).eq_empty_or_nonempty with he|hne
  · rw [he, Real.sSup_empty]
    rcases (goodDims lam').eq_empty_or_nonempty with he'|⟨d,hd⟩
    · rw [he', Real.sSup_empty]
    exact le_trans (by linarith [hd.1] : 0 ≤ d) (le_csSup hb hd)
  exact csSup_le_csSup hb hne (good_mono hl hle)

theorem candidate_six : Fcrit 6 = 163/3 := by
  have h := (minimizer_iff 6 (by decide : 3 ≤ 9)).mpr (by norm_num)
  norm_num [h.2]

/-- The finite test needs only the strict higher-depth part of the uniform
estimate at the parameter under consideration. -/
theorem finite_reduction {lam Λ : ℝ} (hl : 0 < lam)
    (hu : ∀ n : ℕ, 1 ≤ n → Λ ≤ (n:ℝ) → ∀ c, IsCoeffs lam (Fcrit lam) n c →
      ∀ i : ℕ, i < n → Even (n-1-i) → i+3 ≠ n → 0 < c i) :
    sSup (goodDims lam) = Fcrit lam ↔
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) < Λ → ∀ c, IsCoeffs lam (Fcrit lam) n c →
        ∀ i : ℕ, i+5 ≤ n → 0 ≤ c i := by
  have hd := candidate_gt_three hl
  rw [endpoint_criterion hl]
  constructor
  · intro h n hn _ c hc i hi
    obtain ⟨b,hb,hp⟩ := h n hn
    rw [unique_expansion hd hc hb i (by omega)]
    exact hp i (by omega)
  · intro h n hn
    obtain _|m := n
    · omega
    obtain ⟨c,hc,_⟩ := (planar_expansion lam _ _ hl hd hn).2
    refine ⟨c,hc,fun i hi => ?_⟩
    rcases Nat.even_or_odd (m-i) with hev|ho
    · by_cases he : i+3 = m+1
      · have hp := (depth_at_candidate hl (by omega) hc).1
        rwa [show m+1-3=i by omega] at hp
      rcases lt_or_ge ((m+1:ℕ):ℝ) Λ with hlt|hle
      · by_cases e : i = m
        · exact e.symm ▸ (leading_pos hd hc).le
        obtain ⟨k,hk⟩ := hev
        exact h _ hn hlt c hc i (by omega)
      exact (hu _ hn hle c hc i hi hev he).le
    exact (odd_zero hd hc i hi ho).ge

/-- For a given parameter the strict estimates away from depth one already
suffice for equality and the full endpoint zero classification there. -/
theorem equality_of_strict {lam : ℝ} (hl : 0 < lam)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ c, IsCoeffs lam (Fcrit lam) n c →
      ∀ i : ℕ, i < n → Even (n-1-i) → i+3 ≠ n → 0 < c i) :
    IsLUB (goodDims lam) (Fcrit lam) ∧
    (∀ D : ℝ, 3 < D → D < Fcrit lam → ∀ n : ℕ, 1 ≤ n →
      ∀ c, IsCoeffs lam D n c → ∀ i : ℕ, i < n → Even (n-1-i) → 0 < c i) ∧
    ∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n ∧
      ∀ c, IsCoeffs lam (Fcrit lam) n c → ∀ i : ℕ, i < n → Even (n-1-i) →
        (c i = 0 ↔ Minimizer lam n ∧ i+3=n) := by
  have he := (finite_reduction (Λ := 0) hl (fun n hn _ => h n hn)).mpr
    (fun n _ hn => False.elim ((Nat.cast_nonneg n).not_gt hn))
  have hp := endpoint_necessary hl he
  refine ⟨endpoint_lub hl hp, ?_, fun n hn => ⟨hp _ hn, ?_⟩⟩
  · intro D hd hd' n hn c hc
    obtain _|m := n
    · omega
    exact lower_strict hl hd hd' (hp _ hn) hc
  · intro c hc i hi hev
    by_cases e : i+3=n
    · have hg := (depth_at_candidate hl (by omega) hc).2
      rw [show n-3=i by omega] at hg
      exact hg.trans (and_iff_left e).symm
    simp [e, (h n hn c hc i hi hev e).ne']


/-- Bounds, monotonicity and the endpoint criterion for every positive parameter.
At each minimizing level the depth-one coefficient vanishes at the candidate
dimension and is negative above it. -/
theorem planar_global_bounds (lam : ℝ) (hlam : 0 < lam) :
    (3 * lam + 5) ∈ goodDims lam ∧
    IsLUB (goodDims lam) (sSup (goodDims lam)) ∧
    sSup (goodDims lam) ∈ goodDims lam ∧
    3 * lam + 5 ≤ sSup (goodDims lam) ∧ sSup (goodDims lam) ≤ Fcrit lam ∧
    (∀ lam' : ℝ, lam ≤ lam' → sSup (goodDims lam) ≤ sSup (goodDims lam')) ∧
    (sSup (goodDims lam) = Fcrit lam ↔ ∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
      0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n)) ∧
    (∀ M : ℕ, Minimizer lam M → ∀ D : ℝ, Fcrit lam < D →
      ∀ c : ℕ → ℝ, IsCoeffs lam D M c → c (M - 3) < 0) := by
  have lo : 3*lam+5 ∈ goodDims lam :=
    ⟨by linarith, fun _ hd hu => lower_nonneg hlam hd hu⟩
  have hn : (goodDims lam).Nonempty := ⟨_,lo⟩
  have hb : BddAbove (goodDims lam) := ⟨_,planar_upper_bound lam hlam⟩
  exact ⟨lo, isLUB_csSup hn hb, good_sup hlam hn, le_csSup hb lo, sup_le_candidate hlam,
    fun _ h => sup_mono hlam h, endpoint_criterion hlam,
    fun _ h _ hc => depth_at_candidate hlam h hc,
    fun _ hm _ hd _ hc => depth_above_candidate hlam hm hd hc⟩

end CriticalDimensionCheungHillmanRemmenPlanar
