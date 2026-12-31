module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.LineProof
public import CriticalDimensionCheungHillmanRemmenPlanar.Error

/-!
# Critical dimension and all endpoint signs for 0 < λ ≤ 6
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem candidate_affine {a : ℝ} (ha : 3 ≤ a) : Fcrit a ≤ (19*a-5)/2 := by
  have h2 := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 2 ∧ 2 ≤ (2:ℝ)^2 by norm_num)
  have he := (planar_error_bounds a (by linarith)).2.1
  unfold epsilon at he
  have hs : Real.sqrt (1+12*(a-1)^2) ≤ 7*(a-1)/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  linarith

theorem affine_level {a : ℝ} {m : ℕ} (ha : 3 ≤ a) (hm : 7 ≤ m) (h : 2*(a-1) ≤ m) :
    (19*a-5)/2 ≤ 1+6*a+((m:ℝ)+3*(a-1)^2/m) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (m:ℝ)-3*(a-1)/2 by linarith)
  suffices (19*a-5)/2-(1+6*a)-(m:ℝ) ≤ 3*(a-1)^2/m by linarith
  rw [le_div_iff₀ hm']
  linarith

open Finset

/-- Only spins at or above the requested one contribute to the projection. -/
theorem lower_slice {lam D D' : ℝ} (hl : 0 < lam) (hd : 3 < D') (hd' : D' < D)
    {m : ℕ} {b : ℕ → ℝ} (hb : IsCoeffs lam D' (m+1) b)
    (i : ℕ) (hi : i < m+1) (heven : Even (m-i))
    (h : ∃ c, IsCoeffs lam D (m+1) c ∧ ∀ j, j < m+1 → i ≤ j → 0 ≤ c j) : 0 < b i := by
  obtain ⟨c,hc,hp⟩ := h
  have hμ : 0 < (D'-3)/2 := by linarith
  have he := transfer_identity hl hl hd hc hb (Nat.lt_succ_iff.mp hi)
  have hr : 1 ≤ ((m:ℝ)+lam)/(m+lam) := le_of_eq (div_self (by positivity)).symm
  apply pos_of_mul_pos_left _ (rise_pos hμ i).le
  apply pos_of_mul_pos_right _ (pow_pos (zero_lt_one.trans_le hr) m).le
  rw [← he]
  apply sum_pos'
  · intro j hj
    by_cases hij : i ≤ j
    · exact mul_nonneg (hp j (mem_range.mp hj) hij) (project_nonneg hμ hr (by linarith) _ _ _
        (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    rw [project_off (i:=i) (j:=j) (by rintro ⟨k,hk⟩; omega),mul_zero]
  refine ⟨m,mem_range.mpr (by omega),mul_pos (leading_pos (hd.trans hd') hc) ?_⟩
  obtain ⟨n,hn⟩ := heven
  have hpos := project_pos hμ hr (show (D'-3)/2 < (D-3)/2 by linarith) i m n (by omega)
  rwa [show i+2*n=m by omega] at hpos

/-- Transfer a spin at one level from the auxiliary dimension.
The first subleading coefficient can vanish there. -/
theorem level_transfer {a d : ℝ} (ha : 0 < a) (l L : ℕ) (hL : 3 ≤ L)
    (hd : Fcrit a ≤ d)
    (hu : d ≤ 1+6*a+(((l+2*L+1:ℕ):ℝ)+3*(a-1)^2/((l+2*L+1:ℕ):ℝ)))
    (hp : ∀ i K : ℕ, l+2*L+1 = i+2*K+1 → 2 ≤ K → K ≤ L →
      ∀ c, IsCoeffs a d (i+2*K+1) c → 0 < c i)
    (c : ℕ → ℝ) (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  rcases hd.eq_or_lt with he|he
  · rw [he] at hc
    exact hp l L rfl (by omega) le_rfl c hc
  have hd' := (candidate_gt_three ha).trans he
  refine lower_slice ha (candidate_gt_three ha) he hc l (by omega) ⟨L,by omega⟩ ?_
  obtain ⟨f,hf,_,ho⟩ := (planar_expansion a d (l+2*L+1) ha hd' (by omega)).2
  refine ⟨f,hf,fun i hi hli => ?_⟩
  rcases Nat.even_or_odd (l+2*L+1-1-i) with ⟨K,hK⟩|h
  · have he' : l+2*L+1 = i+2*K+1 := by omega
    by_cases hk : K = 0
    · rw [show i = l+2*L by omega]
      exact (leading_pos hd' hf).le
    by_cases hk' : K = 1
    · obtain ⟨u,hu',heq⟩ := depth_factor ha hd' (by omega) hf
      rw [show l+2*L+1-3 = i by omega] at heq
      exact nonneg_of_mul_nonneg_left (heq.symm ▸ sub_nonneg.mpr hu : 0 ≤ f i*u) hu'
    exact (hp i K he' (by omega) (by omega) f (he' ▸ hf)).le
  exact (ho i hi h).ge

theorem middle_strict {a : ℝ} (ha : 3 ≤ a) (hu : a < 6) (l L : ℕ) (hL : 3 ≤ L)
    (c : ℕ → ℝ) (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  have ha' : 0 < a := by linarith
  have hm : 7 ≤ l+2*L+1 := by omega
  by_cases h : 2*(a-1) ≤ ((l+2*L+1:ℕ):ℝ)
  · exact level_transfer ha' l L hL (candidate_affine ha) (affine_level ha hm h)
      (fun i K _ hK _ _ => affine_strict ha hu i K hK) c hc
  have hm' : (7:ℝ) ≤ ((l+2*L+1:ℕ):ℝ) := by exact_mod_cast hm
  have hn : l+2*L+1 ≤ 9 := by
    have h10 : ((l+2*L+1:ℕ):ℝ) < 10 := by linarith
    have : l+2*L+1 < 10 := by exact_mod_cast h10
    omega
  exact level_transfer ha' l L hL (candidate_le a (by omega : 3 ≤ l+2*L+1)) le_rfl
    (fun i K he hK _ _ => point_strict (by linarith) hu _ i K hm hn he hK) c hc

theorem bounded_strict (a : ℝ) (ha : 0 < a) (hu : a ≤ 6) (l L : ℕ) (hL : 3 ≤ L)
    (c : ℕ → ℝ) (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  rcases le_total a 3 with h|h
  · exact quadratic_strict ha h l L hL c hc
  rcases hu.eq_or_lt with rfl|hu
  · exact six_strict l L hL c hc
  exact middle_strict h hu l L hL c hc

theorem bounded_dimension (a : ℝ) (ha : 0 < a) (hu : a ≤ 6) :
    IsLUB (goodDims a) (Fcrit a) :=
  (classification ha (bounded_strict a ha hu)).1

end CriticalDimensionCheungHillmanRemmenPlanar
