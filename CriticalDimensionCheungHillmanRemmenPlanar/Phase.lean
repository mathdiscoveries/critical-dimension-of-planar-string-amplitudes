module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Circle

/-!
# Strict comparison on the limiting semicircles
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


open Real (pi pi_pos)
open Complex (I exp)
open intervalIntegral

theorem half_period {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ t : ℝ, f (t + pi) = f t) :
    (∫ t in -pi..-(pi/2), f t) + (∫ t in (pi/2)..pi, f t) =
      ∫ t in -(pi/2)..(pi/2), f t := by
  have h (a b : ℝ) : (∫ t in a..b, f t) = ∫ t in a+pi..b+pi, f t := by
    simpa only [hp] using (integral_comp_add_right (a:=a) (b:=b) f pi)
  have h1 := h (-pi) (-(pi/2))
  have h2 := h (-(pi/2)) 0
  rw [neg_add_cancel,show -(pi/2)+pi = pi/2 by ring] at h1
  rw [zero_add,show -(pi/2)+pi = pi/2 by ring] at h2
  rw [h1,← h2,add_comm,integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

/-- The phase crosses −π between angles zero and π/2, including the
right endpoint when the depth is two. -/
theorem phase_crossing (ρ : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ t ∈ Set.Icc (-(pi/2)) (pi/2),
      (exp (ρ * exp (t * I)^2) * exp (-((L:ℂ)*t*I))).re < 0 := by
  let z := fun t : ℝ => (ρ:ℂ)*exp (t*I)^2 + -((L:ℂ)*t*I)
  have hc : Continuous (fun t => (z t).im) := by unfold z; fun_prop
  have h0 : (z 0).im = 0 := by simp [z]
  have he : (z (pi/2)).im = -(L:ℝ)*(pi/2) := by
    simp [z, Complex.I_sq, Complex.mul_re, Complex.mul_im]
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have h : -pi ∈ Set.Icc (z (pi/2)).im (z 0).im := by
    rw [h0,he]
    constructor <;> nlinarith [pi_pos]
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc' (by linarith [pi_pos] : 0 ≤ pi/2)
    hc.continuousOn h
  refine ⟨t,⟨by linarith [ht.1,pi_pos],ht.2⟩,?_⟩
  rw [← Complex.exp_add]
  change (exp (z t)).re < 0
  change (z t).im = -pi at ht'
  rw [Complex.exp_re,ht',Real.cos_neg,Real.cos_pi,mul_neg_one]
  exact neg_neg_of_pos (Real.exp_pos _)

/-- Strict comparison for the rescaled limit in Step 7. -/
theorem circle_limit (ρ : ℝ) {L : ℕ} (hL : 2 ≤ L) :
    CircleFails (fun z => exp (ρ*z^2)) L 1 := by
  let f := fun t : ℝ => exp (ρ*exp (t*I)^2)
  let g := fun t : ℝ => f t * exp (-((L:ℂ)*t*I))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hp (t : ℝ) : ‖f (t+pi)‖ = ‖f t‖ := by
    simp [f, add_mul, Complex.exp_add]
  have he : (∫ t in -(pi/2)..(pi/2), (g t).re) =
      (∫ t in -(pi/2)..(pi/2), g t).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)
  simp only [CircleFails, Complex.ofReal_one,one_mul]
  rw [half_period hf.norm hp, ← he]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [pi_pos]) (Complex.continuous_re.comp hg).continuousOn hf.norm.continuousOn ?_ ?_
  · intro t _
    apply (Complex.re_le_norm (g t)).trans
    simp [g, Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  obtain ⟨t,ht,h⟩ := phase_crossing ρ hL
  exact ⟨t,ht,h.trans_le (norm_nonneg _)⟩

end CriticalDimensionCheungHillmanRemmenPlanar
