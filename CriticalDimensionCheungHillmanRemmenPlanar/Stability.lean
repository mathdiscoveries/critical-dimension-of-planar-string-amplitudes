module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Phase

/-!
# Stability of the strict integral comparison under uniform approximation
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


open Real (pi pi_pos)
open Complex (I exp)
open intervalIntegral

theorem left_error {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ t, ‖f t-g t‖ ≤ ε) (a b : ℝ) :
    (∫ t in a..b, ‖f t‖) - (∫ t in a..b, ‖g t‖) ≤ ε*|b-a| := by
  rw [← integral_sub (hf.norm.intervalIntegrable _ _) (hg.norm.intervalIntegrable _ _)]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans (h t)

theorem right_error {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ t, ‖f t-g t‖ ≤ ε) (L : ℕ) (a b : ℝ) :
    (∫ t in a..b, f t * exp (-((L:ℂ)*t*I))).re -
      (∫ t in a..b, g t * exp (-((L:ℂ)*t*I))).re ≤ ε*|b-a| := by
  have hw : Continuous (fun t : ℝ => exp (-((L:ℂ)*t*I))) := by fun_prop
  rw [← Complex.sub_re,← integral_sub ((show Continuous (fun t : ℝ => f t * exp (-((L:ℂ)*t*I))) from hf.mul hw).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => g t * exp (-((L:ℂ)*t*I))) from hg.mul hw).intervalIntegrable _ _)]
  apply (Complex.re_le_norm _).trans
  apply norm_integral_le_of_norm_le_const
  intro t _
  rw [← sub_mul,norm_mul]
  simpa [Complex.norm_exp,Complex.mul_re,Complex.mul_im] using h t

theorem circle_stability {H : ℂ → ℂ} {r : ℝ} {L : ℕ}
    (hf : Continuous (fun t : ℝ => H (r*exp (t*I))))
    (hc : CircleFails H L r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : ℂ → ℂ) (R : ℝ),
      Continuous (fun t : ℝ => G (R*exp (t*I))) →
      (∀ t : ℝ, ‖H (r*exp (t*I))-G (R*exp (t*I))‖ ≤ ε) → CircleFails G L R := by
  let f := fun t : ℝ => H (r*exp (t*I))
  let A := (∫ t in -(pi/2)..(pi/2), f t * exp (-((L:ℂ)*t*I))).re
  let B := (∫ t in -pi..-(pi/2), ‖f t‖) + (∫ t in (pi/2)..pi, ‖f t‖)
  change A < B at hc
  let ε := (B-A)/(4*pi)
  have he : 0 < ε := div_pos (sub_pos.mpr hc) (by positivity)
  have he' : 4*pi*ε = B-A := mul_div_cancel₀ _ (by positivity)
  refine ⟨ε,he,?_⟩
  intro G R hg h
  have hl := left_error hf hg h (-pi) (-(pi/2))
  have hr := left_error hf hg h (pi/2) pi
  have hm := right_error hg hf (fun t => (norm_sub_rev _ _).trans_le (h t)) L (-(pi/2)) (pi/2)
  rw [abs_of_pos (by linarith [pi_pos] : 0 < -(pi/2)- -pi)] at hl
  rw [abs_of_pos (by linarith [pi_pos] : 0 < pi-pi/2)] at hr
  rw [abs_of_pos (by linarith [pi_pos] : 0 < pi/2- -(pi/2))] at hm
  dsimp only [A,B,f] at hc he'
  dsimp only [CircleFails]
  linarith

theorem wave_small_circle (lam : ℝ) {D : ℝ} (hd : 3 < D) (n l : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r → CircleFails (waveH lam D n l) L R := by
  obtain ⟨ε,hε,hs⟩ := circle_stability (by fun_prop) (circle_limit 0 hL)
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (wave_analytic lam hd n l).continuousAt ε hε
  obtain ⟨δ,hδ,ha⟩ := common_disk
  refine ⟨min r δ,lt_min hr hδ,?_⟩
  intro R hR hu
  have he (t : ℝ) : dist ((R:ℂ)*exp (t*I)) 0 = R := by
    simp [abs_of_pos hR]
  apply hs
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact (ha lam D hd n l _ (Metric.mem_ball.mpr ((he t).trans_lt
      (lt_min_iff.mp hu).2))).continuousAt.comp (f:=fun t : ℝ => (R:ℂ)*exp (t*I)) (by fun_prop)
  intro t
  have h := hc ((he t).trans_lt (lt_min_iff.mp hu).1)
  rw [dist_eq_norm,wave_origin,norm_sub_rev] at h
  simpa using h.le

end CriticalDimensionCheungHillmanRemmenPlanar
