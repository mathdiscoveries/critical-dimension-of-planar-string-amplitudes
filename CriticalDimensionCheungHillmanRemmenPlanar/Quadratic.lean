module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Clearing
public import CriticalDimensionCheungHillmanRemmenPlanar.Regions
public import CriticalDimensionCheungHillmanRemmenPlanar.Assembly

/-!
# The complete quadratic range and the two string dimensions
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Packing Finset

theorem path_exists (C : ℕ → ℕ → ℝ) (w : ℕ) :
    ∃ F : ℕ → ℝ, F 0 = 1 ∧ ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d := by
  induction w with
  | zero => exact ⟨fun _ => 1,rfl,fun d _ hd => by omega⟩
  | succ w ih =>
    obtain ⟨F,hf,hs⟩ := ih
    by_cases hw : w = 0
    · exact ⟨F,hf,fun d h hd => by omega⟩
    let G := fun i => if i = w then ∑ u ∈ range w, F u * C u w else F i
    refine ⟨G,by simp [G,Ne.symm hw,hf],?_⟩
    intro d hd hw'
    have he : (∑ u ∈ range d, G u * C u d) = ∑ u ∈ range d, F u * C u d := by
      apply sum_congr rfl
      intro u hu
      have := mem_range.mp hu
      simp [G,show u ≠ w by omega]
    rw [he]
    by_cases h : d = w
    · simp [G,h]
    simp only [G,ite_eq_right h]
    exact hs d hd (by omega)

theorem quad_real (w : ℕ) (x a U L R : ℝ) :
    let c := x+2*L+1
    let b := x+(a+2)^2/2
    let D := fun u : ℕ => 2*(U*U)*(4*(L-u)*(L-u+b-1))
    let M := fun (u : ℕ) (h : ℝ) => 2*(U*U)*recWeight c b (c+a-1) (L-h) (h-u+1)
    quad Nat.cast w x U (a*U) L R = numerator Nat.cast 15015 w D M R := by
  intro c b D M
  unfold quad
  simp only [Nat.cast_ofNat,Nat.cast_one]
  congr 1
  · funext u
    unfold D b
    ring
  · funext u h
    dsimp only [M,recWeight,c,b]
    ring

theorem quadratic_strict {a : ℝ} (ha : 0 < a) (hu : a ≤ 3)
    (l L : ℕ) (hL : 3 ≤ L) (c : ℕ → ℝ)
    (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  let w := min 6 L
  have hw : 3 ≤ w := le_min (by decide) hL
  have hw' : w ≤ L := min_le_right 6 L
  have hw'' : w ≤ 6 := min_le_left 6 L
  have he := candidate_quadratic ha hu
  have hd : Fcrit a ≤ 3*a+5+4*w := by
    have hw₀ : (3:ℝ) ≤ w := by exact_mod_cast hw
    rw [he]
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu)]
  have h := exit_test ha (candidate_gt_three ha) l L w (by omega) hw' (.inr hd) hc
  let b := (Fcrit a-3)/2+l+1
  let n := l+2*L+1
  let κ := ((l+2*L:ℕ):ℝ)+a
  let C := fun u R : ℕ =>
    let p := L-u
    let g := L-R
    (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
      recWeight n b κ g (p+1-(g:ℝ)) / (4*p*(p+b-1))
  obtain ⟨F,hf,hs⟩ := path_exists C w
  have hp (R : ℕ) (hr : w ≤ R) (hr' : R ≤ L) :
      0 < ∑ u ∈ range w, F u * C u R := by
    obtain ⟨U,hU,hp⟩ : ∃ U : ℝ, 0 < U ∧ 0 < quad Nat.cast w (l:ℝ) U (a*U) L R := by
      by_cases h6 : 6 ≤ L
      · rw [show w = 6 from min_eq_left h6] at hr ⊢
        exact quad_wide ha hu (Nat.cast_nonneg l) (by exact_mod_cast hr) (by exact_mod_cast hr')
      have hwL : w = L := min_eq_right (by omega)
      rw [show R = L by omega,hwL]
      interval_cases L
      · simpa only [Nat.cast_ofNat] using quad_3 ha hu l
      · simpa only [Nat.cast_ofNat] using quad_4 ha hu l
      · simpa only [Nat.cast_ofNat] using quad_5 ha hu l
    let D := fun u : ℕ => 4*((L:ℝ)-u)*((L:ℝ)-u+b-1)
    let M := fun (u : ℕ) (j : ℝ) => recWeight n b κ ((L:ℝ)-j) (j-u+1)
    have hb : b = (l:ℝ)+(a+2)^2/2 := by unfold b; rw [he]; ring
    have hD (u : ℕ) (hu' : u < w) : 0 < D u := by
      have h1 : (u:ℝ)+1 ≤ L := by exact_mod_cast (show u+1 ≤ L by omega)
      have h2 : 0 < b := by unfold b; linarith [candidate_gt_three ha,Nat.cast_nonneg (α:=ℝ) l]
      unfold D
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    refine numerator_positive (fun u => 2*(U*U)*D u) F (fun u j => 2*(U*U)*M u j)
      C w R hw'' hr (fun u h' => mul_pos (by positivity) (hD u h')) ?_ hf hs ?_
    · intro u hu' j hj hj'
      have hdu := hD u hu'
      dsimp only [C,D,M,zetaRow] at hdu ⊢
      rw [show L-u+1-(L-j) = j-u+1 by omega,
        Nat.cast_sub (by omega : u ≤ L),Nat.cast_sub (by omega : j ≤ L),
        show (L:ℝ)-u+1-((L:ℝ)-j) = (j:ℝ)-u+1 by ring]
      rw [mul_assoc (2*(U*U)),mul_div_cancel₀ _ hdu.ne']
      ring
    · rw [quad_real] at hp
      dsimp only [D,M]
      rw [hb,show (n:ℝ) = l+2*(L:ℝ)+1 by unfold n; push_cast; ring,
        show κ = (l:ℝ)+2*L+1+a-1 by unfold κ; push_cast; ring]
      exact hp
  exact h F hf hs (fun R hr hr' => (hp R hr hr').le) (hp L hw' le_rfl)

/-- Corollary 6 (Quadratic range), including the two string dimensions. -/
theorem planar_quadratic_range :
    (∀ lam : ℝ, 0 < lam → (sSup (goodDims lam) = (lam + 2)^2 + 1 ↔ lam ≤ 3)) ∧
      sSup (goodDims 1) = 10 ∧ sSup (goodDims 3) = 26 := by
  exact quadratic_of_small fun _ ha hu => (classification ha (quadratic_strict ha hu)).1

end CriticalDimensionCheungHillmanRemmenPlanar
