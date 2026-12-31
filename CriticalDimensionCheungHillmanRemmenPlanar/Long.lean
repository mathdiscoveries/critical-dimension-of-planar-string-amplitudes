module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Margins
public import CriticalDimensionCheungHillmanRemmenPlanar.Cone

/-!
# Normalized recurrence bounds for the small ratio argument
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- Coefficient multiplying the contribution from index g in row p. -/
def rowFactor (n b t : ℝ) (p g : ℕ) : ℝ :=
  let k := ((p-g:ℕ):ℝ)
  jump (p-g)*recWeight n b (n+t) g (p+1-(g:ℝ)) /
    ((k+1)*(2*k+1)*(4*p*(p+b-1)))

theorem gain_div {n t u p b M J : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hu : 9 ≤ u) (hp : 1 ≤ p) (hp' : 2*p ≤ n) (hb : 1 ≤ b) (hb' : b ≤ 2*n)
    (hM : n*t*(2*u^2-3*u-17) ≤ M) (hJ : 0 < J) :
    2*(t/(100*n))*J ≤ J*M/((u+2)*(2*u+3)*(4*p*(p+b-1))) := by
  have hv : 0 < p+b-1 := by linarith
  have h : 0 < p := by linarith
  have h' : 0 < u := by linarith
  have h1 : (u+2)*(2*u+3) ≤ 2*(u+2)^2 := by nlinarith
  have h2 : 4*p*(p+b-1) ≤ 5*n^2 := by
    nlinarith [mul_le_mul (show 4*p ≤ 2*n by linarith)
      (show p+b-1 ≤ 5*n/2 by linarith) hv.le (by positivity)]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (u+2)^2/2 ≤ 2*u^2-3*u-17 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 ht.le,
    mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h4
      (mul_pos hn ht).le) hM) hn.le, show 0 ≤ n^2*t*(u+2)^2 by positivity]

theorem bound_div {n t u p b M J : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hu : 0 ≤ u) (hp : n ≤ 4*p) (hb : 1 ≤ b)
    (hM : |M| ≤ 400*n*t*(u+2)^2) (hJ : 0 < J) :
    |J*M/((u+2)*(2*u+3)*(4*p*(p+b-1)))| ≤ 1000000*(t/(100*n))*J := by
  have h : 0 < p := by linarith
  have hv : 0 < p+b-1 := by linarith
  have h1 : (u+2)^2 ≤ (u+2)*(2*u+3) := by nlinarith
  have h2 : n^2/4 ≤ 4*p*(p+b-1) := by
    nlinarith [mul_le_mul hp (show n/4 ≤ p+b-1 by linarith)
      (by positivity) (by positivity)]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [abs_div,abs_mul,abs_of_pos hJ,abs_of_pos (show 0 < (u+2)*(2*u+3)*(4*p*(p+b-1))
    by positivity),div_le_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 ht.le,mul_le_mul_of_nonneg_left hM hn.le,
    show 0 ≤ n^2*t*(u+2)^2 by positivity]

set_option maxHeartbeats 1200000 in
theorem row_estimates {a : ℝ} (ha : 6 < a) (l L : ℕ)
    (hs : (l:ℝ)^2 ≤ 36*(l+2*L+1)*(a-1)) (hn : 1000*(a-1) ≤ (l:ℝ)+2*L+1) :
    let n := (l:ℝ)+2*L+1
    let x := (a-1)/(100*n)
    let T := (L:ℝ)-2*(a-1)
    let W := rowFactor n (l+(Fcrit a-1)/2) (a-1)
    10 ≤ T ∧
    (∀ p g, g+10 ≤ p → p ≤ L → 2*x*jump (p-g) ≤ W p g) ∧
    (∀ p g, g < p → p ≤ L → (p:ℝ) < T → 0 < W p g) ∧
    (∀ p g, g < p → p ≤ L → T ≤ (p:ℝ)+10 →
      |W p g| ≤ 1000000*x*jump (p-g)) := by
  intro n x T W
  let t := a-1
  let e := Fcrit a-1-6*a
  let b := (l:ℝ)+(Fcrit a-1)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : 5 ≤ t := by unfold t; linarith
  have he : e ≤ 7*t/2 := by unfold e t; linarith [candidate_affine (by linarith : 3 ≤ a)]
  have he0 : 0 ≤ e := by
    have hroot := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 2 ∧ 2 ≤ (2:ℝ)^2 by norm_num)
    have hh := (planar_error_bounds a (by linarith)).1
    unfold epsilon at hh
    unfold e
    linarith [show 0 ≤ Real.sqrt 3*(a-1) from mul_nonneg (by positivity) ht.le]
  have hn0 : 0 < n := by unfold n; positivity
  have hn1 : 1000*t ≤ n := hn
  have hn2 : (l:ℝ)+2*L+1 = n := rfl
  have hl : 4*(l:ℝ) ≤ n := by
    change (l:ℝ)^2 ≤ 36*n*t at hs
    nlinarith [mul_le_mul_of_nonneg_left hn1 hn0.le]
  have hb : 1 ≤ b := by unfold b; linarith [candidate_gt_three (by linarith : 0 < a),Nat.cast_nonneg (α:=ℝ) l]
  have hbe : b = (l:ℝ)+3+3*t+e/2 := by unfold b t e; ring
  have hb' : b ≤ 2*n := by linarith
  have hw (p g : ℕ) (hg : g < p) :
      W p g = let u := (p:ℝ)-g-1
              jump (p-g)*recWeight n b (n+t) g (u+2)/((u+2)*(2*u+3)*(4*p*(p+b-1))) := by
    unfold W rowFactor
    dsimp only
    rw [Nat.cast_sub hg.le]
    rw [show (p:ℝ)+1-g=p-g-1+2 by ring,show (p:ℝ)-g+1=p-g-1+2 by ring,
      show 2*((p:ℝ)-g)+1=2*(p-g-1)+3 by ring]
  refine ⟨by unfold T; unfold t at hn1; linarith,?_,?_,?_⟩
  · intro p g hg hp
    have h1 : (g:ℝ)+10 ≤ p := by exact_mod_cast hg
    have h2 : (p:ℝ) ≤ L := by exact_mod_cast hp
    rw [hw p g (by omega)]
    apply gain_div hn0 ht (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) g])
      (by linarith [Nat.cast_nonneg (α:=ℝ) l]) hb hb' _ (jump_pos _)
    rw [hbe]
    exact long_gain (by positivity) (by positivity) (by positivity) (by linarith)
      (by linarith) ht he0 he
  · intro p g hg hp hT
    have h1 : (g:ℝ)+1 ≤ p := by exact_mod_cast hg
    have h2 : 0 < (p:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) g]
    have hd : Fcrit a ≤ 3*a+5+4*((L:ℝ)-p) := by
      unfold T at hT
      unfold e t at he
      linarith
    have hm := weight_positive (by linarith : 0 < a) l L p g hg hp hd
    unfold W rowFactor
    rw [show n+(a-1)=n+a-1 by ring]
    have hv : 0 < (p:ℝ)+(l+(Fcrit a-1)/2)-1 := by unfold b at hb; linarith
    exact div_pos (mul_pos (jump_pos _) hm) (by positivity)
  · intro p g hg hp hT
    have h1 : (g:ℝ)+1 ≤ p := by exact_mod_cast hg
    have h2 : (p:ℝ) ≤ L := by exact_mod_cast hp
    change (L:ℝ)-2*t ≤ (p:ℝ)+10 at hT
    rw [hw p g hg]
    apply bound_div hn0 ht (by linarith) (by linarith) hb _ (jump_pos _)
    rw [hbe]
    exact end_row_bound (by positivity) (by positivity) (by positivity) (by linarith)
      (by linarith) ht' he0 he hs hn (by linarith)

end CriticalDimensionCheungHillmanRemmenPlanar
