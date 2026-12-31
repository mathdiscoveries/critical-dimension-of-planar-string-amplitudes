module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Bounds
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic.FunProp

/-!
# Continuity in dimension and attainment of a nonempty supremum
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset Filter Topology

theorem basis_continuous (i j : ℕ) :
    Continuous (fun D : ℝ => (basisPoly ((D-3)/2) i).coeff j) := by
  simp only [basisPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  apply continuous_finsetSum
  intro k _
  by_cases h : j = i - 2*k
  · simp only [h, ite_true]
    apply Continuous.div_const
    fun_prop
  simp [h]; exact continuous_const

/-- Solve the triangular system in descending order, with a nonzero diagonal
throughout the open dimension range. -/
theorem coeff_continuous {lam D : ℝ} (hD : 3 < D) {m : ℕ} {c : ℝ → ℕ → ℝ}
    (hc : ∀ d, 3 < d → IsCoeffs lam d (m+1) (c d)) (l : ℕ) (hl : l < m+1) :
    ContinuousAt (fun d => c d l) D := by
  suffices h : ∀ k i : ℕ, i ≤ m → m-i < k → ContinuousAt (fun d => c d i) D from
    h (m+1) l (by omega) (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i hi hk
    let s := (range (m+1)).erase i
    let f := fun d j => c d j * (basisPoly ((d-3)/2) j).coeff i
    have hs : ContinuousAt (fun d => ∑ j ∈ s, f d j) D := by
      unfold ContinuousAt
      apply tendsto_finsetSum
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      simp only [mem_range] at hj
      rcases lt_or_gt_of_ne hne with h|h
      · simp [f, basis_above _ h]
      exact (ih j (by omega) (by omega)).mul (basis_continuous j i).continuousAt
    have hp (d : ℝ) (hd : 3 < d) : (basisPoly ((d-3)/2) i).coeff i ≠ 0 :=
      (basis_pos (by linarith : 0 < (d-3)/2) i).ne'
    have hq : ContinuousAt (fun d =>
        ((residue (m+lam) m).coeff i - ∑ j ∈ s, f d j) /
        (basisPoly ((d-3)/2) i).coeff i) D :=
      (continuousAt_const.sub hs).div (basis_continuous i i).continuousAt (hp _ hD)
    apply hq.congr
    filter_upwards [lt_mem_nhds hD] with d hd
    have he : (residue (m+lam) m).coeff i = ∑ j ∈ range (m+1), f d j := by
      rw [expansion_identity.mp (hc d hd), finsetSum_coeff]
      simp only [f, coeff_C_mul]
    rw [he, ← add_sum_erase _ (f d) (mem_range.mpr (show i < m+1 by omega))]
    change (f d i + ∑ j ∈ s, f d j - ∑ j ∈ s, f d j) / _ = _
    rw [add_sub_cancel_right]
    exact mul_div_cancel_right₀ _ (hp d hd)

/-- The endpoint in the definition of good dimensions can be retained on taking
a supremum as soon as one good dimension exists. -/
theorem good_sup {lam : ℝ} (hl : 0 < lam) (hne : (goodDims lam).Nonempty) :
    sSup (goodDims lam) ∈ goodDims lam := by
  have hb : BddAbove (goodDims lam) := ⟨_, planar_upper_bound lam hl⟩
  obtain ⟨x,hx⟩ := hne
  refine ⟨hx.1.trans_le (le_csSup hb hx), ?_⟩
  intro D hD hu n hn
  rcases hu.eq_or_lt with rfl|h
  · obtain _|m := n
    · omega
    have he : ∀ d : ℝ, ∃ c : ℕ → ℝ, 3 < d → IsCoeffs lam d (m+1) c := by
      intro d
      by_cases hd : 3 < d
      · obtain ⟨c,hc,_⟩ := (planar_expansion lam d _ hl hd hn).2
        exact ⟨c,fun _ => hc⟩
      exact ⟨fun _ => 0, fun h => (hd h).elim⟩
    choose c hc using he
    refine ⟨_,hc _ hD,fun i hi => ?_⟩
    apply ge_of_tendsto_of_frequently (coeff_continuous hD hc i hi)
    apply (mem_closure_iff_frequently.mp (csSup_mem_closure ⟨x,hx⟩ hb)).mono
    intro d hd
    obtain ⟨b,hb',hpos⟩ := hd.2 d hd.1 le_rfl _ hn
    exact (unique_expansion hd.1 hb' (hc d hd.1) i hi) ▸ hpos i hi
  · obtain ⟨d,hd,hlt⟩ := exists_lt_of_lt_csSup (show (goodDims lam).Nonempty from ⟨x,hx⟩) h
    exact hd.2 D hD hlt.le n hn

theorem endpoint_necessary {lam : ℝ} (hl : 0 < lam)
    (he : sSup (goodDims lam) = Fcrit lam) :
    ∀ n : ℕ, 1 ≤ n → AllNonneg lam (Fcrit lam) n := by
  have hne : (goodDims lam).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at he
    linarith [candidate_gt_three hl]
  have h := good_sup hl hne
  rw [he] at h
  exact h.2 _ h.1 le_rfl

end CriticalDimensionCheungHillmanRemmenPlanar
