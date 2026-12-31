module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Ratio

/-!
# Quadratic remainder for the logarithmic derivative of a scaled numerator
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem phi_diff_bound {b δ : ℝ} (hb : 1 ≤ b) (hd : δ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ δ*b^2) :
    ‖phi b z - phi (b+1) z‖ ≤ 4*δ*‖phi b z‖ := by
  have hu := hz.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have hv : ‖z‖ ≤ 1/4*(b+1)^2 := by nlinarith
  have h1 := (phi_ratio_bound hb hu).2
  have h2 := (phi_ratio_bound (by linarith : 1 ≤ b+1) hv).2
  rw [show b+1+1=b+2 by ring] at h2
  rw [phi_contiguous hb,norm_mul]
  exact (mul_le_mul (phi_factor_bound hb hz) (by linarith : ‖phi (b+2) z‖ ≤
    4 * ‖phi b z‖) (norm_nonneg _) ((norm_nonneg _).trans (phi_factor_bound hb hz))).trans
    (by apply le_of_eq;ring)

theorem phi_ratio_error {b δ : ℝ} (hb : 1 ≤ b) (hd : δ ≤ 1/4)
    {z : ℂ} (hz : ‖z‖ ≤ δ*b^2) :
    ‖phi (b+1) z / phi b z - (1 - z / ((b:ℂ)*(b+1)))‖ ≤ 12*δ^2 := by
  have hp := (norm_nonneg _).trans (phi_factor_bound hb hz)
  obtain ⟨hn,h1⟩ := phi_ratio_bound hb (hz.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))
  have h2 := phi_diff_bound hb hd hz
  have h3 := phi_diff_bound (by linarith : 1 ≤ b+1) hd
    (hz.trans (mul_le_mul_of_nonneg_left (by nlinarith : b^2 ≤ (b+1)^2) hp))
  rw [show b+1+1=b+2 by ring] at h3
  have he : phi (b+1) z / phi b z - (1 - z / ((b:ℂ)*(b+1))) =
      z / ((b:ℂ)*(b+1)) * ((phi b z - phi (b+2) z) / phi b z) := by
    rw [← mul_div_assoc,div_sub' hn]
    congr 1
    linear_combination -phi_contiguous hb z
  rw [he,norm_mul, show 12*δ^2=δ*(12*δ) by ring]
  apply mul_le_mul (phi_factor_bound hb hz) _ (by positivity) hp
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  have h4 := dist_triangle (phi b z) (phi (b+1) z) (phi (b+2) z)
  simp only [dist_eq_norm] at h4
  linarith [h4,
    mul_le_mul_of_nonneg_left h1 hp]

/-- The normalized slope P′/P for P(v) = ₀F₁(; b; av). -/
def slope (a b : ℝ) (v : ℂ) : ℂ :=
  ((a/b : ℝ):ℂ) * (phi (b+1) (a*v) / phi b (a*v))

theorem slope_control {a b : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hu : a ≤ b^2)
    {v : ℂ} (hv : ‖v‖ ≤ 1/4) :
    phi b (a*v) ≠ 0 ∧
    HasDerivAt (fun u : ℂ => phi b (a*u)) (slope a b v * phi b (a*v)) v ∧
    ‖slope a b v - (((a/b : ℝ):ℂ) - (((a/b)^2/(b+1) : ℝ):ℂ)*v)‖ ≤
      12*(a/b)*‖v‖^2 := by
  have hz : ‖(a:ℂ)*v‖ ≤ ‖v‖*b^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,mul_comm]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  have hn := (phi_ratio_bound hb (hz.trans
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))).1
  refine ⟨hn,?_,?_⟩
  · convert! (phi_deriv hb ((a:ℂ)*v)).comp v ((hasDerivAt_id' v).const_mul (a:ℂ)) using 1
    rw [slope,mul_assoc,div_mul_cancel₀ _ hn,Complex.ofReal_div]
    ring
  have he : (((a/b : ℝ):ℂ) - (((a/b)^2/(b+1) : ℝ):ℂ)*v) =
      ((a/b : ℝ):ℂ) * (1 - a*v/((b:ℂ)*(b+1))) := by
    push_cast
    rw [div_mul_eq_div_div]
    ring
  rw [he,slope,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a/b)]
  exact (mul_le_mul_of_nonneg_left (phi_ratio_error hb hv hz)
    (by positivity : 0 ≤ a/b)).trans (by apply le_of_eq;ring)

end CriticalDimensionCheungHillmanRemmenPlanar
