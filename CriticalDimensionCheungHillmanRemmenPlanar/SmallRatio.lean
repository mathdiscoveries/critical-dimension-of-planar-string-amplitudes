module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Long
public import CriticalDimensionCheungHillmanRemmenPlanar.Gap

/-!
# Eventual strict positivity uniformly over bounded parameter intervals
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset PowerSeries

set_option maxHeartbeats 1000000 in
/-- Long jumps absorb the possibly negative weights near the last row. -/
theorem small_ratio :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, 6 < a → ∀ l L : ℕ,
      a-1 ≤ δ*((l:ℝ)+2*L+1) → ∀ c, IsCoeffs a (Fcrit a) (l+2*L+1) c → 0 < c l := by
  obtain ⟨y,hy,hcone⟩ := cone_threshold
  refine ⟨min y (1/1000),by positivity,?_⟩
  intro a ha l L hn c hc
  let n := (l:ℝ)+2*L+1
  have hn0 : 0 < n := by unfold n; positivity
  have hn1 : 1000*(a-1) ≤ n := by
    have hh := hn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le)
    change a-1 ≤ 1/1000*n at hh
    linarith
  have hx : (a-1)/(100*n) ≤ y := by
    have hh := hn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le)
    change a-1 ≤ y*n at hh
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_cases hw : 30*L*(a-1) ≤ ((l:ℝ)-Real.sqrt 3*(a-1))^2
  · exact strict_window ha l L hw hc
  have hs' : (l:ℝ)^2 ≤ 36*n*(a-1) := by
    have hm := mul_le_mul_of_nonneg_right hn1 (show 0 ≤ a-1 by linarith)
    unfold n at hm ⊢
    linarith only [hm,hw,scale_sq a,sq_nonneg ((l:ℝ)-2*(Real.sqrt 3*(a-1))),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (show 0 ≤ a-1 by linarith),sq_nonneg (a-1),ha]
  obtain ⟨hT,hG,hI,hU⟩ := row_estimates ha l L hs' hn1
  have hl : 0 < a := by linarith
  have hd := candidate_gt_three hl
  let D := Fcrit a
  let μ := (D-3)/2
  let m := l+2*L
  let κ := (m:ℝ)+a
  let b := μ+l+1
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ D; linarith
  have hb : 0 < b := by unfold b; positivity
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise b j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)) :=
    fun j => coeff_mk _ _
  let H := P*S⁻¹^(m+1)
  have hh : 0 < coeff L H := by
    refine hcone ((a-1)/(100*n)) ((L:ℝ)-2*(a-1)) L (rowFactor n (l+(Fcrit a-1)/2) (a-1)) (fun p => coeff p H)
      (div_pos (by linarith) (by positivity)) hx hT ?_ ?_ hG hI hU
    · have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
      have h₁ : constantCoeff P = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply,hp]
        simp [rise]
      simp [H,coeff_zero_eq_constantCoeff_apply,h₀,h₁]
    intro p h1 _
    have h1' : (1:ℝ) ≤ p := by exact_mod_cast h1
    have h2 : 0 < 4*(p:ℝ)*(p+b-1) := mul_pos (by positivity) (by linarith)
    apply mul_left_cancel₀ h2.ne'
    dsimp only [H]
    rw [wave_rows hs hb hp (m+1) p, mul_sum]
    refine sum_congr rfl (fun g hg => ?_)
    have hgp := mem_range.mp hg
    rw [show p+1-g=p-g+1 by omega, jump_ratio,
      show ((m+1:ℕ):ℝ) = n by unfold n m; push_cast; ring,
      show κ = n+(a-1) by unfold κ n m; push_cast; ring]
    unfold rowFactor
    rw [show (l:ℝ)+(Fcrit a-1)/2=b by unfold b μ D; ring]
    have eq (J M d h z : ℝ) (hz : z ≠ 0) :
        J/d*M*h=z*(J*M/(d*z)*h) := by
      rw [← mul_assoc z, show J*M/(d*z) = J*M/d/z from by simp only [div_eq_mul_inv, mul_inv_rev]; ring, mul_div_cancel₀ _ hz]
      ring
    exact eq _ _ _ _ _ h2.ne'
  have he := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+a) m) = _ at he
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at he
  have hpos : 0 < κ^m * (c l * rise μ l) := by
    rw [he]
    exact mul_pos (by positivity) hh
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by positivity)) (rise_pos hμ l).le

/-- On a bounded parameter interval above six one finite level cutoff
suffices for all of the endpoint tests. -/
theorem compact_cutoff (B : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, 6 < x → x < B → ∀ n : ℕ, 1 ≤ n → C ≤ (n:ℝ) →
      ∀ c, IsCoeffs x (Fcrit x) n c →
      ∀ i : ℕ, i < n → Even (n-1-i) → i+3 ≠ n → 0 < c i := by
  obtain ⟨δ,hδ,h⟩ := small_ratio
  refine ⟨B/δ,?_⟩
  rintro x hx hx' n _ hn c hc i hi ⟨L,hL⟩ _
  have he : n = i+2*L+1 := by omega
  subst n
  apply h x hx i L _ c hc
  rw [div_le_iff₀ hδ] at hn
  push_cast at hn
  linarith

theorem compact_gap (B : ℝ) :
    ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, Set.OrdConnected I) ∧
      {x : ℝ | 6 < x ∧ x < B ∧ sSup (goodDims x) ≠ Fcrit x} = ⋃₀ A := by
  obtain ⟨C,h⟩ := compact_cutoff B
  exact gap_cells_of_level B C h

/-- Only the parameter tail is needed once the bounded intervals are covered. -/
theorem parameter_criterion :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) ↔
    ∃ B : ℝ, 6 ≤ B ∧ ∀ a : ℝ, B ≤ a → ∀ l L : ℕ, 3 ≤ L →
      ∀ c, IsCoeffs a (Fcrit a) (l+2*L+1) c → 0 < c l := by
  intro uniform
  constructor
  · intro h
    obtain ⟨C,hC⟩ := h 2 (by norm_num)
    refine ⟨max 6 C,le_max_left _ _,?_⟩
    intro a ha l L hL c hc
    obtain ⟨h6,ha'⟩ := max_le_iff.mp ha
    exact (hC a (by linarith) _ (by omega) (ha'.trans (le_max_right _ _)) c hc).1
      l (by omega) ⟨L,by omega⟩ (by omega)
  rintro ⟨B,_,hB⟩
  obtain ⟨C,hC⟩ := compact_cutoff B
  obtain ⟨N,hN⟩ := exists_nat_gt C
  apply uniform_iff_bounded.mpr
  refine ⟨N,?_⟩
  rintro m ⟨a,l,L,c,rfl,ha,_,_,hL,hc,hz⟩
  by_contra! hm
  rcases le_or_gt B a with h|h
  · exact hz.not_gt (hB a h l L hL c hc)
  exact hz.not_gt (hC a ha h _ (by omega) (hN.le.trans (Nat.cast_le.mpr hm.le))
    c hc l (by omega) ⟨L,by omega⟩ (by omega))

end CriticalDimensionCheungHillmanRemmenPlanar
