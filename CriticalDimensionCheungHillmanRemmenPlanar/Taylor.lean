module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Bounds
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analyticity of the partial-wave series near the origin
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open FormalMultilinearSeries

/-- A common exponential majorant for the two series in the quotient. -/
theorem factorial_expansion (a : ℂ) (w : ℕ → ℝ)
    (hw : ∀ j, (Nat.factorial j : ℝ) ≤ w j) :
    HasFPowerSeriesOnBall (fun z : ℂ => ∑' j : ℕ, (a*z)^j / (w j : ℂ))
      (ofScalars ℂ (fun j => a^j / (w j : ℂ))) 0 ⊤ := by
  let c := fun j : ℕ => a^j / (w j : ℂ)
  have hp : (ofScalars ℂ c).radius = ⊤ := by
    apply radius_eq_top_of_summable_norm
    intro r
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ (Real.summable_pow_div_factorial (‖a‖ * r))
    intro j
    have hj : 0 < (Nat.factorial j : ℝ) := by positivity
    rw [ofScalars_norm]
    dsimp [c]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hj.trans_le (hw j)),
      div_mul_eq_mul_div, mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) hj (hw j)
  have he : (fun z : ℂ => ∑' j : ℕ, (a*z)^j / (w j : ℂ)) = ofScalarsSum c := by
    funext z
    rw [ofScalars_sum_eq]
    apply tsum_congr
    intro j
    simp [c, mul_pow, div_mul_eq_mul_div]
  rw [he]
  rw [← hp]
  exact (ofScalars ℂ c).hasFPowerSeriesOnBall (by simp [hp])

theorem entire_factorial (a : ℂ) (w : ℕ → ℝ)
    (hw : ∀ j, (Nat.factorial j : ℝ) ≤ w j) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∑' j : ℕ, (a*z)^j / (w j : ℂ)) x := by
  apply (factorial_expansion a w hw).analyticAt_of_mem
  simp

theorem sinh_series_entire (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∑' j : ℕ, z^j / (Nat.factorial (2*j+1) : ℂ)) x := by
  simpa using entire_factorial 1 (fun j => (Nat.factorial (2*j+1) : ℝ))
    (fun j => by exact_mod_cast Nat.factorial_le (by omega : j ≤ 2*j+1)) x

theorem sinh_series_origin : (∑' j : ℕ, (0:ℂ)^j / (Nat.factorial (2*j+1) : ℂ)) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

theorem phi_entire {b : ℝ} (hb : 1 ≤ b) (κ : ℝ) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∑' j : ℕ, ((κ : ℂ)^2 * z / 4)^j /
      ((∏ i ∈ Finset.range j, ((b : ℂ) + i)) * (Nat.factorial j : ℂ))) x := by
  have hw (j : ℕ) : (Nat.factorial j : ℝ) ≤
      (∏ i ∈ Finset.range j, (b + i)) * (Nat.factorial j : ℝ) := by
    apply le_mul_of_one_le_left (by positivity)
    exact Finset.one_le_prod₀ (fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i])
  have he (z : ℂ) : (κ:ℂ)^2 * z / 4 = (κ:ℂ)^2 / 4 * z := by ring
  simpa only [he, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_add, Complex.ofReal_natCast] using entire_factorial ((κ:ℂ)^2 / 4) _ hw x

theorem wave_analytic_of_ne (lam : ℝ) {D : ℝ} (hd : 3 < D) (n l : ℕ) (v : ℂ)
    (hv : (∑' j : ℕ, v^j / (Nat.factorial (2*j+1) : ℂ)) ≠ 0) :
    AnalyticAt ℂ (waveH lam D n l) v := by
  have hb : 1 ≤ (l:ℝ) + (D-1)/2 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  exact (phi_entire hb (n-1+lam) v).div ((sinh_series_entire v).pow n) (pow_ne_zero _ hv)

theorem wave_analytic (lam : ℝ) {D : ℝ} (hd : 3 < D) (n l : ℕ) :
    AnalyticAt ℂ (waveH lam D n l) 0 :=
  wave_analytic_of_ne lam hd n l 0 (by rw [sinh_series_origin]; exact one_ne_zero)

theorem wave_origin (lam D : ℝ) (n l : ℕ) : waveH lam D n l 0 = 1 := by
  unfold waveH
  dsimp only
  rw [sinh_series_origin, tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]

/-- The leading spin supplies the depth-zero case of the Taylor identity. -/
theorem taylor_top {lam D : ℝ} (hd : 3 < D) {l : ℕ} {c : ℕ → ℝ}
    (hc : IsCoeffs lam D (l+1) c) :
    ∃ a : ℝ, 0 < a ∧ (c l : ℂ) =
      a * (iteratedDeriv 0 (waveH lam D (l+1) l) 0 / (Nat.factorial 0 : ℂ)) :=
  ⟨c l, leading_pos hd hc, by simp [wave_origin]⟩

end CriticalDimensionCheungHillmanRemmenPlanar
