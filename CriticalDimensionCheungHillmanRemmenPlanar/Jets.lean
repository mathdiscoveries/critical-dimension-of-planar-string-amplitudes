module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Taylor
public import CriticalDimensionCheungHillmanRemmenPlanar.Difference
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Taylor products and the analytic quotient in the variable v
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries FormalMultilinearSeries
open scoped Topology

/-- Taylor series at zero, used only for analytic functions. -/
def jet (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => iteratedDeriv k f 0 / (Nat.factorial k : ℂ)

theorem jet_coeff (f : ℂ → ℂ) (k : ℕ) :
    coeff k (jet f) = iteratedDeriv k f 0 / (Nat.factorial k : ℂ) := by
  rw [jet, coeff_mk]

theorem jet_identify {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {c : ℕ → ℂ} (hg : HasFPowerSeriesAt g (ofScalars ℂ c) 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f z = g z) (k : ℕ) :
    coeff k (jet f) = c k := by
  have h := hf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hg he
  rw [jet_coeff]
  simpa only [coeff_ofScalars] using congrArg
    (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k) h

theorem jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f*g) = jet f * jet g := by
  ext n
  rw [jet_coeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (n-i) : ℂ) =
      (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by simpa using hi : i ≤ n)
  rw [jet_coeff, jet_coeff]
  dsimp only
  have hn (j : ℕ) : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [div_mul_div_comm, div_eq_div_iff (hn n) (mul_ne_zero (hn i) (hn _))]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * h

theorem jet_one : jet 1 = 1 := by
  ext n
  rw [jet_coeff, coeff_one]
  cases n <;> simp [Pi.one_def,iteratedDeriv_succ']

theorem jet_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jet (f^n) = jet f ^ n := by
  induction n with
  | zero => simp [jet_one]
  | succ n ih => rw [pow_succ, jet_mul (hf.pow n) hf, ih, pow_succ]

theorem jet_factorial (a : ℂ) (w : ℕ → ℝ)
    (hw : ∀ j, (Nat.factorial j : ℝ) ≤ w j) (k : ℕ) :
    coeff k (jet (fun z : ℂ => ∑' j : ℕ, (a*z)^j / (w j : ℂ))) = a^k / (w k : ℂ) :=
  jet_identify (entire_factorial a w hw _) (factorial_expansion a w hw).hasFPowerSeriesAt
    (Filter.Eventually.of_forall fun _ => rfl) k

theorem jet_congr {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f z = g z) : jet f = jet g := by
  ext k
  rw [jet_identify hf hg.hasFPowerSeriesAt he, jet_coeff]

theorem jet_quotient {S P : PowerSeries ℝ} {f g h : ℂ → ℂ} (n : ℕ)
    (hs : constantCoeff S = 1) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (he : ∀ᶠ z in 𝓝 (0:ℂ), h z * g z ^ n = f z)
    (hp : jet f = PowerSeries.map Complex.ofRealHom P)
    (ht : jet g = PowerSeries.map Complex.ofRealHom S) :
    jet h = PowerSeries.map Complex.ofRealHom (P * S⁻¹^n) := by
  have hprod := jet_congr (hh.mul (hg.pow n)) hf he
  rw [jet_mul hh (hg.pow n), jet_pow hg, hp, ht] at hprod
  rw [map_mul, map_pow, ← hprod, mul_assoc, ← mul_pow, ← map_mul,
    PowerSeries.mul_inv_cancel S (by simp [hs]), map_one, one_pow, mul_one]

end CriticalDimensionCheungHillmanRemmenPlanar
