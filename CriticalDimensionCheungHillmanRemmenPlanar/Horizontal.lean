module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Horizontal monotonicity from the contiguous relation
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open scoped ComplexConjugate

/-- Start the descent in the lower parameter using the small relative
change between contiguous functions. -/
theorem flux_start {b δ : ℝ} {z w : ℂ} (hb : 1 ≤ b) (hd : δ ≤ 1/4)
    (hz : ‖w‖ ≤ δ*b^2) (hx : 4*δ*‖z‖ < z.re) :
    0 < (z*phi (b+1) w*conj (phi b w)).re := by
  have hp := (phi_ratio_bound hb (hz.trans
    (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))).1
  have h := Complex.re_le_norm (z*(phi b w-phi (b+1) w)*conj (phi b w))
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_sub,sub_mul,Complex.sub_re,
    mul_assoc z (phi b w),Complex.mul_conj',← Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im] at h
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (phi_diff_bound hb hd hz) (norm_nonneg z)) (norm_nonneg (phi b w))
  linarith only [h,hu,mul_lt_mul_of_pos_right hx (sq_pos_of_pos (norm_pos_iff.mpr hp))]

/-- Descent gives the sign of the horizontal derivative without locating zeros. -/
theorem flux_positive {b a : ℝ} {z : ℂ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hx : 0 < z.re) :
    0 < (z*phi (b+1) (a*z^2)*conj (phi b (a*z^2))).re := by
  let w : ℂ := a*z^2
  let δ := z.re/(8*‖z‖)
  have h1 := Complex.re_le_norm z
  have hn : 0 < ‖z‖ := hx.trans_le h1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < 8*‖z‖)).mpr (by linarith)
  have hd'' : 4*δ*‖z‖ < z.re := by
    have he : δ*(8*‖z‖) = z.re := div_mul_cancel₀ _ (by positivity : 8*‖z‖ ≠ 0)
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (‖w‖/δ)
  suffices ∀ k : ℕ, ∀ d : ℝ, 1 ≤ d → ‖w‖/δ ≤ d+k →
      0 < (z*phi (d+1) w*conj (phi d w)).re from this N b hb (by linarith)
  intro k
  induction k with
  | zero =>
    intro d hd1 hu
    push_cast at hu
    have hu' : ‖w‖/δ ≤ d^2 := by nlinarith
    exact flux_start hd1 hd' (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hu') hd''
  | succ k ih =>
    intro d hd1 hu
    have hi := ih (d+1) (by linarith) (by push_cast at hu; linarith)
    rw [show d+1+1=d+2 by ring] at hi
    let A := phi (d+1) w
    let B := phi (d+2) w
    have hA : A ≠ 0 := by
      change 0 < (z*B*conj A).re at hi
      intro h
      simp [h] at hi
    let u := a/(d*(d+1))
    have hu' : 0 ≤ u := div_nonneg ha (mul_nonneg (by linarith) (by linarith))
    have he : phi d w = A + u*z^2*B := by
      rw [← sub_eq_iff_eq_add',phi_contiguous hd1]
      unfold w u B
      push_cast
      ring
    rw [he]
    change 0 < (z*A*conj (A+u*z^2*B)).re
    have he' : z*A*conj (A+u*z^2*B) =
        z*(A*conj A)+u*(z*conj z)*conj (z*B*conj A) := by
      simp only [map_add,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
      ring
    rw [he',Complex.mul_conj',Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_re,Complex.conj_re,mul_zero,zero_mul,
      sub_zero,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos hx (sq_pos_of_pos (norm_pos_iff.mpr hA)))
      (mul_nonneg (mul_nonneg hu' (sq_nonneg _)) hi.le)

/-- Lemma 5 for Φ with b ≥ 1 and arbitrary nonnegative scale a = κ²/4. -/
theorem horizontal_mono {b a : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (y : ℝ) :
    MonotoneOn (fun x : ℝ => ‖phi b (a*((x:ℂ)+y*Complex.I)^2)‖) (Set.Ici 0) := by
  let f := fun x : ℝ => phi b (a*((x:ℂ)+y*Complex.I)^2)
  have hf (x : ℝ) : HasDerivAt f
      (((b:ℂ)⁻¹ * phi (b+1) (a*((x:ℂ)+y*Complex.I)^2)) *
        (a*(2*((x:ℂ)+y*Complex.I)))) x := by
    have h := (((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ)*Complex.I)).pow 2).const_mul (a:ℂ)
    simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,Function.comp_def,Pi.pow_apply,f] using!
      ((phi_deriv hb _).comp (x:ℂ) h).comp_ofReal
  have hm : MonotoneOn (fun x => ‖f x‖^2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hf x).norm_sq.continuousAt.continuousWithinAt)
      (fun x _ => (hf x).norm_sq.differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [(hf x).norm_sq.deriv,Complex.inner]
    let z : ℂ := (x:ℂ)+y*Complex.I
    have h := flux_positive (z:=z) hb ha (by simpa [z] using hx)
    have he : (b:ℂ)⁻¹*phi (b+1) (a*z^2)*(a*(2*z))*conj (f x) =
        ((2*a/b:ℝ):ℂ)*(z*phi (b+1) (a*z^2)*conj (phi b (a*z^2))) := by
      unfold f z
      push_cast
      ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg
      (div_nonneg (by positivity) (by linarith)) h.le)
  intro x hx u hu h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm hx hu h)

end CriticalDimensionCheungHillmanRemmenPlanar
