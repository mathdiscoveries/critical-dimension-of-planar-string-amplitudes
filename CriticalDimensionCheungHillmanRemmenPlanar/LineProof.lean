module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Six
public import CriticalDimensionCheungHillmanRemmenPlanar.LineShallow

/-!
# Positivity at two auxiliary dimensions for 3 ≤ λ < 6
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset Packing

theorem scaled_exit {a d : ℝ} (ha : 0 < a) (hd : 3 < d) (l L w : ℕ) (hw : 1 ≤ w)
    (hw' : w ≤ L) (hw'' : w ≤ 12) (hu : w = L ∨ d ≤ 3*a+5+4*w)
    (ht : ∀ R : ℕ, w ≤ R → R ≤ L → ∃ v : ℝ, 0 < v ∧
      let b := (l:ℝ)+(d-1)/2
      let n := (l:ℝ)+2*L+1
      0 < numerator Nat.cast 111546435 w
        (fun u => v*(4*((L:ℝ)-u)*((L:ℝ)-u+b-1)))
        (fun u j => v*recWeight n b (n+a-1) ((L:ℝ)-j) (j-u+1)) (R:ℝ))
    {c : ℕ → ℝ} (hc : IsCoeffs a d (l+2*L+1) c) : 0 < c l := by
  have h := exit_test ha hd l L w hw hw' hu hc
  let b := (d-3)/2+l+1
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
    obtain ⟨v,hv,hp⟩ := ht R hr hr'
    let D := fun u : ℕ => 4*((L:ℝ)-u)*((L:ℝ)-u+b-1)
    let M := fun (u : ℕ) (j : ℝ) => recWeight n b κ ((L:ℝ)-j) (j-u+1)
    have hD (u : ℕ) (hu' : u < w) : 0 < D u := by
      have h1 : (u:ℝ)+1 ≤ L := by exact_mod_cast (show u+1 ≤ L by omega)
      have h2 : 0 < b := by unfold b; linarith [hd,Nat.cast_nonneg (α:=ℝ) l]
      unfold D
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    refine numerator_scaled (by decide : 0 < 111546435) (fun u => v*D u) F (fun u j => v*M u j)
      C w R (fun j hj hj' => six_step j hj (by omega)) hr
      (fun u h' => mul_pos (by positivity) (hD u h')) ?_ hf hs ?_
    · intro u hu' j hj hj'
      have hdu := hD u hu'
      dsimp only [C,D,M,zetaRow] at hdu ⊢
      rw [show L-u+1-(L-j) = j-u+1 by omega,
        Nat.cast_sub (by omega : u ≤ L),Nat.cast_sub (by omega : j ≤ L),
        show (L:ℝ)-u+1-((L:ℝ)-j) = (j:ℝ)-u+1 by ring]
      rw [mul_assoc v,mul_div_cancel₀ _ hdu.ne']
      ring
    · dsimp only [D,M]
      rw [show b = (l:ℝ)+(d-1)/2 by unfold b; ring,
        show (n:ℝ) = l+2*(L:ℝ)+1 by unfold n; push_cast; ring,
        show κ = (l:ℝ)+2*L+1+a-1 by unfold κ; push_cast; ring]
      exact hp
  exact h F hf hs (fun R hr hr' => (hp R hr hr').le) (hp L hw' le_rfl)

set_option maxHeartbeats 800000 in
theorem affine_real (w : ℕ) (a x L R U : ℝ) :
    let c := x+2*L+1
    let b := x+((19*a-5)/2-1)/2
    let D := fun u : ℕ => (4*U*U)*(4*(L-u)*(L-u+b-1))
    let M := fun (u : ℕ) (h : ℝ) => (4*U*U)*recWeight c b (c+a-1) (L-h) (h-u+1)
    affine Nat.cast w x U ((a-1)*U) L R = numerator Nat.cast 111546435 w D M R := by
  intro c b D M
  unfold affine
  simp only [Nat.cast_ofNat,Nat.cast_one]
  congr 1
  · funext u
    unfold D b
    ring
  · funext u h
    dsimp only [M,recWeight,c,b]
    ring

set_option maxHeartbeats 800000 in
theorem point_real (m w : ℕ) (hm : 0 < (m:ℝ)) (a x L R U : ℝ) :
    let c := x+2*L+1
    let b := x+((1+6*a+((m:ℝ)+3*(a-1)^2/m))-1)/2
    let D := fun u : ℕ => (2*m*U*U)*(4*(L-u)*(L-u+b-1))
    let M := fun (u : ℕ) (h : ℝ) => (2*m*U*U)*recWeight c b (c+a-1) (L-h) (h-u+1)
    point Nat.cast m w x U ((a-1)*U) L R = numerator Nat.cast 111546435 w D M R := by
  intro c b D M
  unfold point
  simp only [Nat.cast_ofNat,Nat.cast_one]
  congr 1
  · funext u
    unfold D b
    field_simp
    ring
  · funext u h
    dsimp only [M,recWeight,c,b]
    field_simp
    ring

theorem affine_strict {a : ℝ} (ha : 3 ≤ a) (hu : a < 6) (l L : ℕ) (hL : 2 ≤ L)
    {c : ℕ → ℝ} (hc : IsCoeffs a ((19*a-5)/2) (l+2*L+1) c) : 0 < c l := by
  let w := min 12 L
  have hw : 2 ≤ w := le_min (by decide) hL
  have hw' : w ≤ L := min_le_right 12 L
  have hw'' : w ≤ 12 := min_le_left 12 L
  have hd : w = L ∨ (19*a-5)/2 ≤ 3*a+5+4*w := by
    by_cases h : 12 ≤ L
    · right
      rw [show w = 12 from min_eq_left h]
      push_cast
      linarith
    exact Or.inl (min_eq_right (by omega))
  refine scaled_exit (by linarith : 0 < a) (by linarith) l L w (by omega) hw' hw'' hd ?_ hc
  intro R hr hr'
  have ha' : 2 ≤ a-1 := by linarith
  have hu' : a-1 < 5 := by linarith
  have hp : ∃ U : ℝ, 0 < U ∧ 0 < affine Nat.cast w (l:ℝ) U ((a-1)*U) L R := by
    by_cases h12 : 12 ≤ L
    · rw [show w = 12 from min_eq_left h12] at hr ⊢
      exact affine_high ha' hu' (Nat.cast_nonneg l) (by exact_mod_cast h12) (by exact_mod_cast hr)
    have hwL : w = L := min_eq_right (by omega)
    rw [show R = L by omega,hwL]
    interval_cases L
    · simpa only [Nat.cast_ofNat] using affine_low_2 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_3 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_4 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_5 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_6 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_7 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_8 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_9 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_10 ha' hu' l
    · simpa only [Nat.cast_ofNat] using affine_low_11 ha' hu' l
  obtain ⟨U,hU,hp⟩ := hp
  rw [affine_real] at hp
  exact ⟨4*U*U,by positivity,hp⟩

set_option maxHeartbeats 600000 in
theorem point_strict {a : ℝ} (ha : 4 ≤ a) (hu : a < 6) (m l L : ℕ)
    (hm : 7 ≤ m) (hm' : m ≤ 9) (he : m = l+2*L+1) (hL : 2 ≤ L)
    {c : ℕ → ℝ} (hc : IsCoeffs a (1+6*a+((m:ℝ)+3*(a-1)^2/m)) (l+2*L+1) c) :
    0 < c l := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd : 3 < 1+6*a+((m:ℝ)+3*(a-1)^2/m) := by
    linarith [show 0 ≤ 3*(a-1)^2/(m:ℝ) by positivity]
  refine scaled_exit (by linarith : 0 < a) hd l L L (by omega) le_rfl (by omega) (.inl rfl) ?_ hc
  intro R hr hr'
  rw [show R = L by omega]
  have ha' : 3 ≤ a-1 := by linarith
  have hu' : a-1 < 5 := by linarith
  have hp : ∃ U : ℝ, 0 < U ∧ 0 < point Nat.cast m L (l:ℝ) U ((a-1)*U) L L := by
    have hL4 : L ≤ 4 := by omega
    interval_cases m <;> interval_cases L <;> try omega
    · rw [show l = 2 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_7_2 ha' hu'
    · rw [show l = 0 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_7_3 ha' hu'
    · rw [show l = 3 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_8_2 ha' hu'
    · rw [show l = 1 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_8_3 ha' hu'
    · rw [show l = 4 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_9_2 ha' hu'
    · rw [show l = 2 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_9_3 ha' hu'
    · rw [show l = 0 by omega]
      simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using point_low_9_4 ha' hu'
  obtain ⟨U,hU,hp⟩ := hp
  rw [point_real m L hm0] at hp
  exact ⟨2*m*U*U,by positivity,hp⟩

end CriticalDimensionCheungHillmanRemmenPlanar
