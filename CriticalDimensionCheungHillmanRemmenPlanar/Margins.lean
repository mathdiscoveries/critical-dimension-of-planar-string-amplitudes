module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Factor

/-!
# Bounds for individual recurrence weights at small parameter to level ratio
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

set_option maxHeartbeats 1000000 in
/-- Quadratic gain for long jumps, with a uniform allowance for
short jumps for the absolute estimate. -/
theorem long_gain {l L g t u e : ℝ} (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hq : g+1 ≤ L)
    (ht : 0 < t) (he : 0 ≤ e) (he' : e ≤ 7*t/2) :
    let n := l+2*L+1
    n*t*(2*u^2-3*u-17) ≤ recWeight n (l+3+3*t+e/2) (n+t) g (u+2) := by
  intro n
  unfold n
  rw [weight_split]
  have h : 0 < n := by unfold n; positivity
  have h1 : -(17*n*t) ≤ (l^2-e*l+3*t^2) - (4*e+12*t)*L + 4*L+e+6*l+12*t+5 := by
    unfold n
    linarith [mul_le_mul_of_nonneg_right he' hl,mul_le_mul_of_nonneg_right he' hL,
      sq_nonneg l,sq_nonneg t,mul_nonneg ht.le hL,mul_nonneg ht.le hl]
  have h2 : 0 ≤ 2*(L-1-g)*(4*L*u+6*L+e+2*g+2*l*u+4*l+6*t+2*u+4) := by
    have : 0 ≤ L-1-g := by linarith
    positivity
  have h3 : n*t*(2*u^2-3*u) ≤ u^2*(2*n*t+t^2)+u*(n*(t+1-e)+7*t^2/2) := by
    linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ n*u by positivity),
      show 0 ≤ n*u*(t+1) by positivity,show 0 ≤ u*t^2 by positivity,
      show 0 ≤ n*u*t by positivity,show 0 ≤ u^2*t^2 by positivity,show 0 ≤ n*u by positivity]
  unfold n at h1 h3
  linarith only [h1,h2,h3]

set_option maxHeartbeats 1200000 in
theorem end_row_bound {l L g t u e : ℝ} (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hq : g+1 ≤ L)
    (ht : 5 ≤ t) (he : 0 ≤ e) (he' : e ≤ 7*t/2)
    (hs : l^2 ≤ 36*(l+2*L+1)*t) (hn : 1000*t ≤ l+2*L+1)
    (hp : L-1-g ≤ 4*t+u) :
    let n := l+2*L+1
    |recWeight n (l+3+3*t+e/2) (n+t) g (u+2)| ≤ 400*n*t*(u+2)^2 := by
  intro n
  have hn' : 1000*t ≤ n := hn
  have hs' : l^2 ≤ 36*n*t := hs
  have h : 0 < n := by unfold n; positivity
  have ht' : 0 < t := by linarith
  have hn1 : 1 ≤ n := by linarith
  have h0 : 0 < n*t := mul_pos h ht'
  have hu1 : u+2 ≤ (u+2)^2 := by nlinarith
  have hu2 : 1 ≤ (u+2)^2 := by nlinarith
  have hu3 : u ≤ (u+2)^2 := by linarith
  apply abs_le.mpr
  constructor
  · have hm := long_gain hl hL hg hu hq ht' he he'
    change n*t*(2*u^2-3*u-17) ≤ _ at hm
    apply le_trans _ hm
    linarith [mul_nonneg h0.le hu, mul_nonneg h0.le (sq_nonneg u)]
  have h1 : (l^2-e*l+3*t^2) - (4*e+12*t)*L + 4*L+e+6*l+12*t+5 ≤ 100*n*t := by
    have hln : l+2*L+1 = n := rfl
    linarith [mul_nonneg he hl, mul_nonneg (show 0 ≤ 4*e+12*t by positivity) hL,
      mul_le_mul_of_nonneg_right hn' ht'.le,mul_le_mul_of_nonneg_left ht h.le,
      mul_le_mul_of_nonneg_right hn1 ht'.le]
  have h2 : u^2*(2*n*t+t^2)+u*(n*(t+1-e)+7*t^2/2) ≤ 10*n*t*(u+2)^2 := by
    have ha : 2*n*t+t^2 ≤ 3*n*t := by nlinarith
    have hb : n*(t+1-e)+7*t^2/2 ≤ 5*n*t := by
      linarith [mul_nonneg h.le he,mul_le_mul_of_nonneg_right hn' ht'.le,
        mul_le_mul_of_nonneg_left ht h.le]
    linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg u),mul_le_mul_of_nonneg_left hb hu,
      mul_nonneg h0.le hu,mul_nonneg h0.le (sq_nonneg u)]
  have h3 : 2*(L-1-g)*(4*L*u+6*L+e+2*g+2*l*u+4*l+6*t+2*u+4) ≤
      100*n*t*(u+2)^2 := by
    have ha : L-1-g ≤ 2*t*(u+2) := by nlinarith
    have hb : 4*L*u+6*L+e+2*g+2*l*u+4*l+6*t+2*u+4 ≤ 10*n*(u+2) := by
      have heq : l+2*L+1 = n := rfl
      linarith [congrArg (fun z => z*u) heq,mul_nonneg h.le hu]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 2 by norm_num)) hb
      (by positivity) (by positivity)
    linarith [mul_nonneg h0.le (sq_nonneg (u+2))]
  unfold n at h1 h2 h3 ⊢
  rw [weight_split]
  have hh := mul_le_mul_of_nonneg_left hu2 h0.le
  unfold n at hh h0
  linarith only [h1,h2,h3,hh,h0]

/-- Relate the factorial normalizations in the wave equation and
the long-step comparison. -/
theorem jump_ratio (k : ℕ) :
    (2:ℝ)^(2*(k+1)-1)/(Nat.factorial (2*(k+1)) : ℝ) =
      jump k/(((k:ℝ)+1)*(2*k+1)) := by
  have he : (2:ℝ)^(2*(k+1)-1) = 4^k*2 := by
    rw [show 2*(k+1)-1=2*k+1 by omega,pow_succ,pow_mul]
    norm_num
  rw [he,show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  unfold jump
  push_cast
  field_simp
  ring

end CriticalDimensionCheungHillmanRemmenPlanar
