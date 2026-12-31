module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Shallow

/-!
# Confinement of possible exceptional spins near the minimizing scale
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- Separate the spin square from the increments in the row and column. -/
theorem weight_split (l L g t u e : ℝ) :
    let n := l+2*L+1
    recWeight n (l+3+3*t+e/2) (n+t) g (u+2) =
      (l^2-e*l+3*t^2) - (4*e+12*t)*L + 4*L+e+6*l+12*t+5 +
      (u^2*(2*n*t+t^2)+u*(n*(t+1-e)+7*t^2/2)) +
      2*(L-1-g)*(4*L*u+6*L+e+2*g+2*l*u+4*l+6*t+2*u+4) := by
  dsimp only [recWeight]
  ring

/-- The step of length two is the only nontrivial loss in the estimate
of the column increment. -/
theorem increment_bound {l L t s u e : ℝ}
    (hl : 0 ≤ l) (hL : 0 ≤ L) (ht : 1 ≤ t) (hs : s ≤ 2*t)
    (he : e ≤ 7*t/2) (hu : u = 0 ∨ u = 1 ∨ 2 ≤ u) :
    let n := l+2*L+1;
    -((l-s)^2/10+L*t) ≤ u^2*(2*n*t+t^2)+u*(n*(t+1-e)+7*t^2/2) := by
  intro n
  have hn : 0 < n := by unfold n; positivity
  have ht0 : 0 < t := by linarith
  rcases hu with rfl|rfl|hu
  · simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    exact neg_nonpos.mpr (by positivity)
  · have h1 := mul_le_mul_of_nonneg_left he hn.le
    unfold n at h1 ⊢
    linarith [mul_le_mul_of_nonneg_right hs ht0.le,sq_nonneg (2*(l-s)-5*t),sq_nonneg t,mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith)]
  have h2 : 0 ≤ u*(2*n*t+t^2)+n*(t+1-e)+7*t^2/2 := by
    linarith [mul_le_mul_of_nonneg_left he hn.le,
      mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*n*t+t^2 by positivity),
      mul_pos hn (show 0 < t by linarith),sq_nonneg t]
  linarith only [mul_nonneg (by linarith : 0 ≤ u) h2,
    show 0 ≤ (l-s)^2/10+L*t by have : 0 < t := lt_of_lt_of_le zero_lt_one ht; positivity]

set_option maxHeartbeats 1000000 in
theorem weight_window {a : ℝ} (ha : 6 < a) (l L p g : ℕ) (hg : g < p) (hp : p ≤ L)
    (h : 30*L*(a-1) ≤ ((l:ℝ)-Real.sqrt 3*(a-1))^2) :
    let n := (l:ℝ)+2*L+1
    0 < recWeight n (l+(Fcrit a-1)/2) (n+a-1) g (p+1-(g:ℝ)) := by
  let t := a-1
  let s := Real.sqrt 3*t
  let e := Fcrit a-1-6*a
  let u := (p:ℝ)-g-1
  have ht : 0 < t := by unfold t; linarith
  have hs : s ≤ 2*t :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) ht.le
  have hs' : 0 ≤ s := by unfold s; positivity
  have hroot := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 2 ∧ 2 ≤ (2:ℝ)^2 by norm_num)
  have hb := planar_error_bounds a (by linarith)
  have he : e ≤ 7*t/2 := by unfold e t; linarith [candidate_affine (by linarith : 3 ≤ a)]
  have he' : e ≤ 2*s+1 := by
    have hr : Real.sqrt (1+12*(a-1)^2) ≤ 2*s+1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by linarith [show s^2 = 3*(a-1)^2 from scale_sq a]⟩
    unfold epsilon at hb
    unfold e
    linarith [hb.2.1]
  have he0 : 0 ≤ e := by
    unfold epsilon at hb
    unfold e
    unfold s t at hs'
    linarith [hb.1]
  have hpg : (g:ℝ)+1 ≤ p := by exact_mod_cast hg
  have hpl : (p:ℝ) ≤ L := by exact_mod_cast hp
  have hgu : 0 ≤ (L:ℝ)-1-g := by linarith
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : u = 0 ∨ u = 1 ∨ 2 ≤ u := by
    rcases show p=g+1 ∨ p=g+2 ∨ g+3 ≤ p by omega with h|h|h
    · left; unfold u; rw [h]; push_cast; ring
    · right; left; unfold u; rw [h]; push_cast; ring
    have : (g:ℝ)+3 ≤ p := by exact_mod_cast h
    right; right; unfold u; linarith
  have hi := increment_bound (Nat.cast_nonneg l) (Nat.cast_nonneg L) (by unfold t; linarith) hs he hv
  intro n
  rw [show (l:ℝ)+(Fcrit a-1)/2=l+3+3*t+e/2 by unfold e t; ring,
    show n+a-1=n+t by unfold t; ring,show (p:ℝ)+1-g=u+2 by unfold u; ring]
  unfold n
  rw [weight_split]
  have hj : 0 ≤ 2*((L:ℝ)-1-g)*(4*L*u+6*L+e+2*g+2*l*u+4*l+6*t+2*u+4) := by positivity
  change 30*L*t ≤ ((l:ℝ)-s)^2 at h
  have hsq : s^2 = 3*t^2 := scale_sq a
  dsimp only at hi ⊢
  linarith only [hj,hi,h,hsq,he0,ht,Nat.cast_nonneg (α:=ℝ) l,Nat.cast_nonneg (α:=ℝ) L,
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg l)]

/-- Outside this explicit spin interval all rows have positive weights. -/
theorem strict_window {a : ℝ} (ha : 6 < a) (l L : ℕ)
    (h : 30*L*(a-1) ≤ ((l:ℝ)-Real.sqrt 3*(a-1))^2)
    {c : ℕ → ℝ} (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l :=
  strict_of_weights (by linarith) l L (fun p g hg hp => weight_window ha l L p g hg hp h) hc

end CriticalDimensionCheungHillmanRemmenPlanar
