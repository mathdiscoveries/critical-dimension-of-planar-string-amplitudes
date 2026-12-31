module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Jets
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Contiguous relations for the entire numerator and denominator functions
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- Individual summand of ₀F₁ with real lower parameter b. -/
def phiTerm (b : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  z^j / ((rise b j : ℂ) * (Nat.factorial j : ℂ))

/-- The unscaled ₀F₁ function. -/
def phi (b : ℝ) (z : ℂ) : ℂ := ∑' j, phiTerm b j z

theorem rise_ge_one {b : ℝ} (hb : 1 ≤ b) (j : ℕ) : 1 ≤ rise b j :=
  one_le_prod₀ fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]

theorem phi_term_bound {b : ℝ} (hb : 1 ≤ b) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r)
    (j : ℕ) : ‖phiTerm b j z‖ ≤ r^j / (Nat.factorial j : ℝ) := by
  have h := rise_ge_one hb j
  rw [phiTerm,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < rise b j),Complex.norm_natCast]
  have := (norm_nonneg _).trans hz
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    (le_mul_of_one_le_left (by positivity) h)

theorem phi_summable {b : ℝ} (hb : 1 ≤ b) (z : ℂ) :
    Summable (fun j => phiTerm b j z) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) (phi_term_bound hb le_rfl)

theorem rise_head (b : ℝ) (j : ℕ) : rise b (j+1) = b*rise (b+1) j := by
  rw [Nat.add_comm, rise_add]
  simp [rise]

theorem phi_tail {b : ℝ} (hb : 1 ≤ b) (z : ℂ) :
    phi b z = 1 + ∑' j, phiTerm b (j+1) z := by
  rw [phi,(phi_summable hb z).tsum_eq_zero_add]
  simp [phiTerm,rise]

theorem phi_contiguous {b : ℝ} (hb : 1 ≤ b) (z : ℂ) :
    phi b z - phi (b+1) z = z / ((b:ℂ)*(b+1)) * phi (b+2) z := by
  have hb' : 1 ≤ b+1 := by linarith
  rw [phi_tail hb,phi_tail hb',add_sub_add_left_eq_sub,phi,← tsum_mul_left,
    ← Summable.tsum_sub ((summable_nat_add_iff 1).mpr (phi_summable hb z))
      ((summable_nat_add_iff 1).mpr (phi_summable hb' z))]
  apply tsum_congr
  intro j
  have h1 : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h2 : (b:ℂ)+1 ≠ 0 := by exact_mod_cast (by linarith : b+1 ≠ 0)
  have h3 : (rise (b+1) j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [rise_ge_one hb' j])
  have h4 : (b:ℂ)+1+(j:ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) j] : b+1+j ≠ 0)
  have hr := rise_head (b+1) j
  rw [rise_succ,show b+1+1=b+2 by ring] at hr
  have he : rise (b+2) j = rise (b+1) j * (b+1+j) / (b+1) := by
    rw [hr,mul_comm (b+1),mul_div_cancel_right₀ _ (by linarith : b+1 ≠ 0)]
  rw [phiTerm,phiTerm,phiTerm,rise_head,rise_succ,he]
  push_cast
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  have hf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp
  ring

theorem phi_deriv {b : ℝ} (hb : 1 ≤ b) (z : ℂ) :
    HasDerivAt (phi b) ((b:ℂ)⁻¹ * phi (b+1) z) z := by
  have hb' : 1 ≤ b+1 := by linarith
  let r := ‖z‖+1
  have hr : z ∈ Metric.ball (0:ℂ) r := by simp [r]
  have hinv : ‖(b:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < b)]
    exact inv_le_one_of_one_le₀ hb
  have ht := hasDerivAt_tsum_of_isPreconnected (g := fun j => phiTerm b (j+1))
    (g' := fun j y => (b:ℂ)⁻¹ * phiTerm (b+1) j y)
    (Real.summable_pow_div_factorial r) Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected (by
      intro j y _
      unfold phiTerm
      convert ((hasDerivAt_id' y).pow (j+1)).div_const
        ((rise b (j+1):ℂ)*(Nat.factorial (j+1):ℂ)) using 1
      rw [rise_head,Nat.factorial_succ]
      simp only [Nat.add_sub_cancel,Complex.ofReal_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      rw [div_eq_mul_inv,div_eq_mul_inv]
      simp only [mul_inv_rev]
      field_simp) (by
      intro j y hy
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hinv).trans
        (phi_term_bound hb' (by simpa using (Metric.mem_ball.mp hy).le) j))
    hr ((summable_nat_add_iff 1).mpr (phi_summable hb z)) hr
  rw [tsum_mul_left] at ht
  rw [show phi b = _ from funext (phi_tail hb)]
  exact ht.const_add 1

end CriticalDimensionCheungHillmanRemmenPlanar
