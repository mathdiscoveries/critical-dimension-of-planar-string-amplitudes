module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Contiguous
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zero-free region and uniform bounds for the contiguous ratio
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem phi_zero (b : ℝ) : phi b 0 = 1 := by
  unfold phi
  rw [tsum_eq_single 0]
  · simp [phiTerm,rise]
  · intro j hj
    simp [phiTerm,zero_pow hj]

/-- Base for the backwards recursion in the lower parameter. -/
theorem phi_close {b : ℝ} (hb : 1 ≤ b) (z : ℂ)
    (hu : 4 * (∑' j : ℕ, ‖z‖^j / (Nat.factorial j : ℝ)) * ‖z‖ ≤ b) :
    ‖phi b z - 1‖ ≤ 1/4 := by
  let s := ∑' j : ℕ, ‖z‖^j / (Nat.factorial j : ℝ)
  have h := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (f:=phi b) (C:=b⁻¹*s) (fun x _ => (phi_deriv hb x).differentiableAt) (by
      intro x hx
      have hb' : 1 ≤ b+1 := by linarith
      rw [(phi_deriv hb x).deriv,norm_mul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by linarith : 0 < b)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_tsum_le_tsum_norm (phi_summable hb' x).norm).trans ?_
      exact ((phi_summable hb' x).norm.tsum_le_tsum
        (phi_term_bound hb' (by simpa using Metric.mem_closedBall.mp hx : ‖x‖ ≤ ‖z‖))
        (Real.summable_pow_div_factorial _))) (by simp : (0:ℂ) ∈ _)
      (by simp : z ∈ _)
  rw [phi_zero,sub_zero] at h
  apply h.trans
  rw [mul_assoc,inv_mul_le_iff₀ (by linarith : 0 < b)]
  unfold s
  linarith

theorem phi_factor_bound {b δ : ℝ} {z : ℂ} (hb : 1 ≤ b) (hz : ‖z‖ ≤ δ*b^2) :
    ‖z / ((b:ℂ)*(b+1))‖ ≤ δ := by
  have hp : 0 < b := by linarith
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hz) (by positivity)
  rw [norm_div,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem phi_ratio_bound {b : ℝ} (hb : 1 ≤ b) {z : ℂ} (hz : ‖z‖ ≤ 1/4*b^2) :
    phi b z ≠ 0 ∧ ‖phi (b+1) z‖ ≤ 2*‖phi b z‖ := by
  let s := ∑' j : ℕ, ‖z‖^j / (Nat.factorial j : ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*s*‖z‖)
  suffices ∀ k : ℕ, ∀ x : ℝ, 1 ≤ x → b ≤ x → 4*s*‖z‖ ≤ x+k →
      phi x z ≠ 0 ∧ ‖phi (x+1) z‖ ≤ 2*‖phi x z‖ from this N b hb le_rfl (by linarith)
  intro k
  induction k with
  | zero =>
    intro x hx _ hu
    have h1 := phi_close hx z (by simpa using hu)
    have h2 := phi_close (b:=x+1) (by linarith) z (by unfold s at hu; push_cast at hu; linarith)
    have a := norm_sub_norm_le (1:ℂ) (phi x z)
    rw [norm_sub_rev,norm_one] at a
    have d := norm_sub_norm_le (phi (x+1) z) 1
    rw [norm_one] at d
    exact ⟨norm_pos_iff.mp (by linarith), by linarith⟩
  | succ k ih =>
    intro x hx hxb hu
    obtain ⟨h1,h2⟩ := ih (x+1) (by linarith) (by linarith) (by push_cast at hu; linarith)
    rw [show x+1+1=x+2 by ring] at h2
    have hf := phi_factor_bound (z:=z) (δ:=1/4) hx
      (hz.trans (by nlinarith [sq_le_sq₀ (by linarith : 0 ≤ b) (by linarith : 0 ≤ x) |>.mpr hxb]))
    have hd := norm_sub_norm_le (phi (x+1) z) (phi x z)
    rw [norm_sub_rev,phi_contiguous hx,norm_mul] at hd
    have hu' := mul_le_mul_of_nonneg_right hf (norm_nonneg (phi (x+2) z))
    exact ⟨norm_pos_iff.mp (by linarith [norm_pos_iff.mpr h1]),by linarith⟩

end CriticalDimensionCheungHillmanRemmenPlanar
