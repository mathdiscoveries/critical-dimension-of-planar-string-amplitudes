module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.SixShallow
public import CriticalDimensionCheungHillmanRemmenPlanar.Quadratic

/-!
# The right endpoint and the lower bound in the gap
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Packing Finset

set_option maxHeartbeats 800000 in
theorem six_step (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 11) :
    (scaledStep 111546435 j:ℝ) = (111546435:ℝ)^j * zetaRow j := by
  interval_cases j <;> norm_num [scaledStep,zetaRow,Nat.factorial]

theorem six_real (w : ℕ) (x L R : ℝ) :
    let c := x+2*L+1
    let b := x+80/3
    let D := fun u : ℕ => 6*(4*(L-u)*(L-u+b-1))
    let M := fun (u : ℕ) (h : ℝ) => 6*recWeight c b (c+6-1) (L-h) (h-u+1)
    six Nat.cast w x L R = numerator Nat.cast 111546435 w D M R := by
  intro c b D M
  unfold six
  simp only [Nat.cast_ofNat,Nat.cast_one]
  congr 1
  · funext u
    unfold D b
    ring
  · funext u h
    dsimp only [M,recWeight,c,b]
    ring

theorem six_strict (l L : ℕ) (hL : 3 ≤ L) (c : ℕ → ℝ)
    (hc : IsCoeffs 6 (Fcrit 6) (l+2*L+1) c) : 0 < c l := by
  let w := min 12 L
  have hw : 3 ≤ w := le_min (by decide) hL
  have hw' : w ≤ L := min_le_right 12 L
  have hw'' : w ≤ 12 := min_le_left 12 L
  have ha : (0:ℝ) < 6 := by norm_num
  have hd : w = L ∨ Fcrit 6 ≤ 3*6+5+4*w := by
    by_cases h : 12 ≤ L
    · right
      rw [show w = 12 from min_eq_left h,candidate_six]
      norm_num
    exact Or.inl (min_eq_right (by omega))
  have h := exit_test ha (candidate_gt_three ha) l L w (by omega) hw' hd hc
  let b := (Fcrit 6-3)/2+l+1
  let n := l+2*L+1
  let κ := ((l+2*L:ℕ):ℝ)+6
  let C := fun u R : ℕ =>
    let p := L-u
    let g := L-R
    (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
      recWeight n b κ g (p+1-(g:ℝ)) / (4*p*(p+b-1))
  obtain ⟨F,hf,hs⟩ := path_exists C w
  have hp (R : ℕ) (hr : w ≤ R) (hr' : R ≤ L) :
      0 < ∑ u ∈ range w, F u * C u R := by
    have hp : 0 < six Nat.cast w (l:ℝ) L R := by
      by_cases h12 : 12 ≤ L
      · rw [show w = 12 from min_eq_left h12] at hr ⊢
        exact six_high (Nat.cast_nonneg l) (by exact_mod_cast hr) (by exact_mod_cast hr')
      have hwL : w = L := min_eq_right (by omega)
      rw [show R = L by omega,hwL]
      interval_cases L
      · simpa only [Nat.cast_ofNat] using six_low_3 l
      · simpa only [Nat.cast_ofNat] using six_low_4 l
      · simpa only [Nat.cast_ofNat] using six_low_5 l
      · simpa only [Nat.cast_ofNat] using six_low_6 l
      · simpa only [Nat.cast_ofNat] using six_low_7 l
      · simpa only [Nat.cast_ofNat] using six_low_8 l
      · simpa only [Nat.cast_ofNat] using six_low_9 l
      · simpa only [Nat.cast_ofNat] using six_low_10 l
      · simpa only [Nat.cast_ofNat] using six_low_11 l
    let D := fun u : ℕ => 4*((L:ℝ)-u)*((L:ℝ)-u+b-1)
    let M := fun (u : ℕ) (j : ℝ) => recWeight n b κ ((L:ℝ)-j) (j-u+1)
    have hb : b = (l:ℝ)+80/3 := by unfold b; rw [candidate_six]; ring
    have hD (u : ℕ) (hu' : u < w) : 0 < D u := by
      have h1 : (u:ℝ)+1 ≤ L := by exact_mod_cast (show u+1 ≤ L by omega)
      have h2 : 0 < b := by unfold b; linarith [candidate_gt_three ha,Nat.cast_nonneg (α:=ℝ) l]
      unfold D
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    refine numerator_scaled (by decide : 0 < 111546435) (fun u => 6*D u) F (fun u j => 6*M u j)
      C w R (fun j hj hj' => six_step j hj (by omega)) hr
      (fun u h' => mul_pos (by positivity) (hD u h')) ?_ hf hs ?_
    · intro u hu' j hj hj'
      have hdu := hD u hu'
      dsimp only [C,D,M,zetaRow] at hdu ⊢
      rw [show L-u+1-(L-j) = j-u+1 by omega,
        Nat.cast_sub (by omega : u ≤ L),Nat.cast_sub (by omega : j ≤ L),
        show (L:ℝ)-u+1-((L:ℝ)-j) = (j:ℝ)-u+1 by ring]
      rw [mul_assoc 6,mul_div_cancel₀ _ hdu.ne']
      ring
    · rw [six_real] at hp
      dsimp only [D,M]
      rw [hb,show (n:ℝ) = l+2*(L:ℝ)+1 by unfold n; push_cast; ring,
        show κ = (l:ℝ)+2*L+1+6-1 by unfold κ; push_cast; ring]
      exact hp
  exact h F hf hs (fun R hr hr' => (hp R hr hr').le) (hp L hw' le_rfl)

theorem six_dimension : sSup (goodDims 6) = 163/3 :=
  ((classification (by norm_num : (0:ℝ) < 6) six_strict).1.csSup_eq
    ⟨_,(planar_global_bounds 6 (by norm_num)).1⟩).trans candidate_six

theorem gap_lower {a : ℝ} (ha : 6 ≤ a) :
    max (163/3) (3*a+5) ≤ sSup (goodDims a) := by
  rw [← six_dimension]
  exact max_le (sup_mono (by norm_num : (0:ℝ) < 6) ha)
    (planar_global_bounds a (by linarith)).2.2.2.1

end CriticalDimensionCheungHillmanRemmenPlanar
