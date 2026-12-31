module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.WaveSlope
public import CriticalDimensionCheungHillmanRemmenPlanar.Tolerance

/-!
# Uniform approximation after removal of the quadratic exponential
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Complex (exp I)

theorem flat_estimate {F : ℂ → ℂ} (h0 : F 0 = 1)
    {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K) (hkr : K*r ≤ 1/2)
    (hd : ∀ v : ℂ, ‖v‖ ≤ r → DifferentiableAt ℂ F v ∧ ‖deriv F v‖ ≤ K*‖F v‖) :
    ∀ v : ℂ, ‖v‖ ≤ r → ‖F v - 1‖ ≤ 2*K*r := by
  let S := Metric.closedBall (0:ℂ) r
  have hS : (0:ℂ) ∈ S := Metric.mem_closedBall_self hr.le
  have h (v : ℂ) (hv : v ∈ S) := hd v (by simpa using Metric.mem_closedBall.mp hv)
  obtain ⟨u,hu,hmax⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨0,hS⟩
    (show ContinuousOn (fun v => ‖F v‖) S from fun v hv =>
      (h v hv).1.continuousAt.norm.continuousWithinAt)
  have he (v : ℂ) (hv : v ∈ S) : ‖F v - 1‖ ≤ K*r*‖F u‖ := by
    have h1 := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (f:=F) (C:=K*‖F u‖) (fun x hx => (h x hx).1) (fun x hx =>
        (h x hx).2.trans (mul_le_mul_of_nonneg_left (hmax hx) hk)) hS hv
    rw [h0,sub_zero] at h1
    rw [mul_right_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by simpa using Metric.mem_closedBall.mp hv) (by positivity))
  have hl := norm_sub_norm_le (F u) 1
  rw [norm_one] at hl
  have hb : ‖F u‖ ≤ 2 := by
    linarith [he u hu,mul_le_mul_of_nonneg_right hkr (norm_nonneg (F u))]
  intro v hv
  exact (he v (by simpa [S] using hv)).trans ((mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ K*r)).trans (by apply le_of_eq;ring))

theorem exp_estimate {H W : ℂ → ℂ} (h0 : H 0 = 1)
    {r K B : ℝ} (hr : 0 < r) (hk : 0 ≤ K) (hb : 0 ≤ B) (hkr : K*r ≤ 1/2)
    (hd : ∀ v : ℂ, ‖v‖ ≤ r → HasDerivAt H (W v * H v) v ∧ ‖W v - B*v‖ ≤ K)
    (v : ℂ) (hv : ‖v‖ ≤ r) :
    ‖exp (B*v^2/2) - H v‖ ≤ Real.exp (B*r^2/2) * (2*K*r) := by
  let F := fun u : ℂ => exp (-(B*u^2/2))*H u
  have he := flat_estimate (F:=F) (by simp [F,h0]) hr hk hkr (by
    intro u hu
    obtain ⟨hh,hw⟩ := hd u hu
    have hf : HasDerivAt F ((W u-B*u)*F u) u := by
      convert! (((((hasDerivAt_id' u).pow 2).const_mul (B:ℂ)).div_const 2).neg.cexp.mul hh) using 1
      simp only [F]
      norm_num
      ring
    rw [hf.deriv,norm_mul]
    exact ⟨hf.differentiableAt,mul_le_mul_of_nonneg_right hw (norm_nonneg _)⟩) v hv
  rw [show exp (B*v^2/2) - H v = exp (B*v^2/2)*(1-F v) by
    rw [mul_sub,mul_one]; unfold F; rw [← mul_assoc,← Complex.exp_add];simp,
    norm_mul,norm_sub_rev,Complex.norm_exp]
  apply mul_le_mul _ he (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb]
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hv _) hb) (by norm_num)

end CriticalDimensionCheungHillmanRemmenPlanar
