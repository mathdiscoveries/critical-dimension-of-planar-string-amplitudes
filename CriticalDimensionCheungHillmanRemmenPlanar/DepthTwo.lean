module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Second
public import CriticalDimensionCheungHillmanRemmenPlanar.Error

/-!
# The complete depth-two sign test at the candidate dimension
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


/-- A polynomial lower bound for the second correction in the region
where the term involving 2b + 2 − 5n is nonpositive. -/
theorem second_cone {n b t : ℝ} (hb : b = n-2+27*t/10) (ht : 10/3 ≤ t)
    (ha : 2*b+2 ≤ 5*n) :
    let g := (n-t)^2-1/4
    0 < 5*g*(g+4*n)+4*n*b*(2*b+2-5*n) := by
  intro g
  let a := n-9*t/5+2/3
  let y := t-10/3
  have ha' : 0 ≤ a := by unfold a; linarith
  have hy : 0 ≤ y := sub_nonneg.mpr ht
  have he : 5*g*(g+4*n)+4*n*b*(2*b+2-5*n) =
      5*a^4+16*a^3*y+48*a^3+96/5*a^2*y^2+442/5*a^2*y+
      256/25*a*y^3+50*a*y^2+184/15*a*y+256/125*y^4+1088/25*y^3+
      776/3*y^2+1789/3*y+(553/6*a^2-413/3*a+7525/16) := by
    unfold a y g; rw [hb]; ring
  have hp : 0 < 553/6*a^2-413/3*a+7525/16 := by nlinarith [sq_nonneg (a-1)]
  rw [he]
  positivity

theorem second_large {x : ℝ} (hx : 3 ≤ x) (l : ℕ) :
    let n := (l:ℝ)+5
    let b := (l:ℝ)+(Fcrit x-1)/2
    let G := 3*(l+4+x)^2-2*b*n-4*n
    0 < 5*G*(G+4*n)+4*n*b*(2*b+2-5*n) := by
  intro n b G
  have hx' : 0 < x := by linarith
  have hn : 0 < n := by unfold n; positivity
  have hb : 0 < b := by unfold b; linarith [candidate_gt_three hx',Nat.cast_nonneg (α:=ℝ) l]
  have hG : 0 ≤ G := by
    have h := candidate_le x (show 3 ≤ l+5 by omega)
    push_cast at h
    change _ ≤ 1+6*x+(n+3*(x-1)^2/n) at h
    have he : G = n*((n+3*(x-1)^2/n) - (Fcrit x-1-6*x)) := by
      rw [mul_sub,mul_add,mul_div_cancel₀ _ hn.ne']
      unfold G n b; ring
    rw [he]
    exact mul_nonneg hn.le (by linarith)
  rcases lt_or_ge (5*n) (2*b+2) with h|h
  · have h' : 0 < 2*b+2-5*n := sub_pos.mpr h
    positivity
  let s := (Fcrit x-1-6*x)/2
  let t := (s+3*(x-1))*10/27
  obtain ⟨h₀,h₁,_⟩ := planar_error_bounds x (by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  unfold epsilon at h₀ h₁
  have hs : 10/3 ≤ s := by
    unfold s
    have hr : 5/3 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
    nlinarith
  have hs' : s^2 ≤ 3*(x-1)^2+1/4 := by
    have hu : 2*s ≤ Real.sqrt (1+12*(x-1)^2) := by unfold s; linarith
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+12*(x-1)^2)]
  have hst : s ≤ t := by unfold t; nlinarith
  have he : b = n-2+27*t/10 := by unfold b n t s; ring
  have ht := hs.trans hst
  let g := (n-t)^2-1/4
  have hg : 0 < g := by unfold g; nlinarith
  have hgg : g ≤ G := by
    have h₁' : (n-t)^2 ≤ (n-s)^2 := by nlinarith
    have he' : G = n^2-2*n*s+3*(x-1)^2 := by unfold G n b s; ring
    unfold g; rw [he']; nlinarith
  have hm := mul_le_mul hgg (add_le_add_left hgg (4*n)) (by positivity) hG
  linarith [show 0 < 5*g*(g+4*n)+4*n*b*(2*b+2-5*n) from second_cone he ht h]

/-- All levels with spin four below the highest spin, including the
exceptional scalar at λ = 2. -/
theorem depth_two {x : ℝ} (hx : 0 < x) (l : ℕ) {c : ℕ → ℝ}
    (hc : IsCoeffs x (Fcrit x) (l+5) c) :
    0 ≤ c l ∧ (c l = 0 ↔ x = 2 ∧ l = 0) := by
  rcases le_or_gt x 3 with hu|hu
  · exact quadratic_depth_two hx hu l hc
  have hp := depth_two_test hx (candidate_gt_three hx) l hc (second_large hu.le l)
  exact ⟨hp.le, iff_of_false hp.ne' (fun he => by linarith [he.1])⟩

end CriticalDimensionCheungHillmanRemmenPlanar
