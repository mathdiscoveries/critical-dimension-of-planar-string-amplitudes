module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Completion
public import CriticalDimensionCheungHillmanRemmenPlanar.Tail
public import CriticalDimensionCheungHillmanRemmenPlanar.Proportion
public import CriticalDimensionCheungHillmanRemmenPlanar.Horizontal
public import CriticalDimensionCheungHillmanRemmenPlanar.Extremes
public import CriticalDimensionCheungHillmanRemmenPlanar.Small
public import CriticalDimensionCheungHillmanRemmenPlanar.Semicircle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tests for auxiliary series, recurrences and integer certificates
-/

@[expose] public section

namespace CriticalDimensionCheungHillmanRemmenPlanar.Sanity

theorem euler_sample : euler 1 = 0 := by simp [euler]

theorem euler_sample_ne : euler 1 ≠ 1 := by simp [euler]

theorem jet_sample : PowerSeries.coeff 0 (jet 1) = 1 := by simp [jet_one]

theorem jet_sample_ne : PowerSeries.coeff 0 (jet 1) ≠ 0 := by simp [jet_one]

/-- Cancel the angular phase in the two unit-circle tests. -/
theorem phase_cancel (φ : ℝ) :
    Complex.exp (φ * Complex.I) ^ 2 *
      Complex.exp (-((2 : ℂ) * φ * Complex.I)) = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  norm_num [mul_assoc]

theorem basis_zero : (basisPoly 1 0).coeff 0 = 1 := by
  simp [basis_top]

theorem basis_zero_ne : (basisPoly 1 0).coeff 0 ≠ 0 := by simp [basis_zero]

theorem residue_zero : (residue 1 0).coeff 0 = 1 := (residue_shape 1 0).1

theorem residue_zero_ne : (residue 1 0).coeff 0 ≠ 0 := by
  rw [residue_zero]
  exact one_ne_zero

theorem rise_zero : rise 1 0 = 1 := by simp [rise]

theorem rise_zero_ne : rise 1 0 ≠ 0 := by simp [rise]

theorem ratio_zero : ratioSeq 1 1 1 0 = 1 := by simp [ratioSeq, rise]

theorem ratio_zero_ne : ratioSeq 1 1 1 0 ≠ 0 := by simp [ratio_zero]

theorem projection_zero : project 1 1 0 0 (basisPoly 1 0) = 1 := by
  rw [project_diagonal one_pos _ _ _ le_rfl]
  simp [rise]

theorem projection_zero_ne : project 1 1 0 0 (basisPoly 1 0) ≠ 0 := by
  simp [projection_zero]

theorem weight_sample : recWeight 3 2 3 0 2 = 15 := by norm_num [recWeight]

theorem weight_sample_ne : recWeight 3 2 3 0 2 ≠ 0 := by norm_num [recWeight]

theorem term_sample : phiTerm 1 0 0 = 1 := by simp [phiTerm,rise]

theorem term_sample_ne : phiTerm 1 0 0 ≠ 0 := by simp [term_sample]

theorem phi_sample : phi 1 0 = 1 := phi_zero _

theorem phi_sample_ne : phi 1 0 ≠ 0 := by simp [phi_zero]

theorem slope_sample : slope 1 1 0 = 1 := by simp [slope,phi_zero]

theorem slope_sample_ne : slope 1 1 0 ≠ 0 := by simp [slope_sample]

theorem wave_slope_sample : waveSlope 1 1 6 0 = 0 := by
  norm_num [waveSlope,slope,phi_zero]

theorem wave_slope_sample_ne : waveSlope 1 1 6 0 ≠ 1 := by simp [wave_slope_sample]


open Packing

theorem slot_sample : slot 2 (1,0,1,0) = 5 := by decide

theorem slot_sample_ne : slot 2 (1,0,1,0) ≠ 6 := by decide

theorem packed_sample : Packed 2 1 0 0 0 0 1 1 1 0 0 0 := by
  simpa [slot] using Packed.single 2 1 0 0 0 0 1 0 0 0 0 0 0 le_rfl le_rfl le_rfl

theorem packed_sample_ne : ¬ Packed 2 1 0 0 0 0 1 1 (-1) 0 0 0 := by
  rintro ⟨I,_,f,e,_,h,_⟩
  exact absurd (le_trans (by positivity : 0 ≤ ∑ i, |f i|) h) (by decide)

theorem passes_sample : (1 : Cert 2 1).passes := by decide +kernel

theorem passes_sample_ne : ¬ ((0 : Cert 2 1)-1).passes := by decide +kernel

theorem strip_sample : 0 < strip (0:ℝ) 2 3 0 0 :=
  (strip_sign le_rfl (le_refl 0) le_rfl le_rfl).2

theorem strip_sample_ne : strip (0:ℝ) 2 3 0 0 ≠ 0 := strip_sample.ne'

theorem varX_sample : (Cert.varX : Cert 2 2).val 1 2 3 4 = 1 := rfl

theorem varX_sample_ne : (Cert.varX : Cert 2 2).val 1 2 3 4 ≠ 0 := by
  rw [varX_sample]
  norm_num

theorem varY_sample : (Cert.varY : Cert 2 2).val 1 2 3 4 = 2 := rfl

theorem varY_sample_ne : (Cert.varY : Cert 2 2).val 1 2 3 4 ≠ 0 := by
  rw [varY_sample]
  norm_num

theorem varZ_sample : (Cert.varZ : Cert 2 2).val 1 2 3 4 = 3 := rfl

theorem varZ_sample_ne : (Cert.varZ : Cert 2 2).val 1 2 3 4 ≠ 0 := by
  rw [varZ_sample]
  norm_num

theorem varT_sample : (Cert.varT : Cert 2 2).val 1 2 3 4 = 4 := rfl

theorem varT_sample_ne : (Cert.varT : Cert 2 2).val 1 2 3 4 ≠ 0 := by
  rw [varT_sample]
  norm_num

theorem constant_sample : (Packing.constant 3 : Cert 2 2).num = 3 := by decide +kernel

theorem constant_sample_ne : (Packing.constant 3 : Cert 2 2).num ≠ 2 := by decide +kernel

theorem sweep_sample : sweep Nat.cast (fun _ => (1:ℕ)) (fun i => i+1) 2 = 3 := by decide

theorem sweep_sample_ne : sweep Nat.cast (fun _ => (1:ℕ)) (fun i => i+1) 2 ≠ 1 := by decide

theorem scaledStep_sample : scaledStep 15015 1 = 5005 := by decide

theorem scaledStep_sample_ne : scaledStep 15015 1 ≠ 0 := by decide

theorem paths_sample : paths Nat.cast 3 (fun _ => (1:ℕ)) (fun _ j => j) 1 1 = 1 := by decide

theorem paths_sample_ne : paths Nat.cast 3 (fun _ => (1:ℕ)) (fun _ j => j) 1 1 ≠ 0 := by decide

theorem factors_sample : factors Nat.cast (2:ℕ) 1 = 15 := by decide

theorem factors_sample_ne : factors Nat.cast (2:ℕ) 1 ≠ 1 := by decide

theorem numerator_sample : numerator Nat.cast 3 1 (fun _ => (1:ℕ)) (fun _ j => j) 2 = 2 := by decide

theorem numerator_sample_ne : numerator Nat.cast 3 1 (fun _ => (1:ℕ)) (fun _ j => j) 2 ≠ 0 := by decide

theorem affine_sample : affine Nat.cast 0 (0:ℕ) 1 2 0 0 = 0 := by decide

theorem affine_sample_ne : affine Nat.cast 0 (0:ℕ) 1 2 0 0 ≠ 1 := by decide

theorem point_sample : point Nat.cast 7 0 (0:ℕ) 1 3 0 0 = 0 := by decide

theorem point_sample_ne : point Nat.cast 7 0 (0:ℕ) 1 3 0 0 ≠ 1 := by decide

theorem six_sample : six Nat.cast 0 (0:ℕ) 0 0 = 0 := by decide

theorem six_sample_ne : six Nat.cast 0 (0:ℕ) 0 0 ≠ 1 := by decide

theorem quad_sample : quad Nat.cast 0 (0:ℕ) 1 1 0 0 = 0 := by decide

theorem quad_sample_ne : quad Nat.cast 0 (0:ℕ) 1 1 0 0 ≠ 1 := by decide

theorem zetaRow_sample : zetaRow 0 = 1 := by norm_num [zetaRow,Nat.factorial]

theorem zetaRow_sample_ne : zetaRow 0 ≠ 0 := by simp [zetaRow_sample]

theorem tilt_sample : tilt 0 = 1 := by simp [tilt]

theorem tilt_sample_ne : tilt 0 ≠ 0 := by rw [tilt_sample]; exact one_ne_zero

theorem buffer_sample : bufferSum (fun _ => 1) 1 = 1 := by simp [bufferSum]

theorem buffer_sample_ne : bufferSum (fun _ => 1) 1 ≠ 0 := by rw [buffer_sample]; norm_num

/-! ## Recurrence tests -/

theorem jump_test : jump 0 = 1 := by norm_num [jump, Nat.factorial]

theorem jump_test_ne : jump 0 ≠ 0 := by rw [jump_test]; norm_num

theorem distant_test : distant 0 (fun _ => 1) = 0 := by norm_num [distant, Nat.factorial]

theorem distant_test_ne : distant 0 (fun _ => 1) ≠ 1 := by rw [distant_test]; norm_num

theorem evenTerm_test : evenTerm 3 0 = 1 := by norm_num [evenTerm, Nat.factorial]

theorem evenTerm_test_ne : evenTerm 3 0 ≠ 0 := by rw [evenTerm_test]; norm_num

theorem oddRatio_test : oddRatio 4 3 0 = 1 / 3 := by norm_num [oddRatio, Nat.factorial]

theorem oddRatio_test_ne : oddRatio 4 3 0 ≠ 0 := by rw [oddRatio_test]; norm_num

theorem pairTerm_test : pairTerm 4 3 1 = 1 / 3 := by norm_num [pairTerm, evenTerm, oddRatio, Nat.factorial]

theorem pairTerm_test_ne : pairTerm 4 3 1 ≠ 0 := by rw [pairTerm_test]; norm_num

theorem rowFactor_test : rowFactor 1 1 1 0 0 = 0 := by norm_num [rowFactor, Nat.factorial]

theorem rowFactor_test_ne : rowFactor 1 1 1 0 0 ≠ 1 := by rw [rowFactor_test]; norm_num

theorem normalizedWeight_test : normalizedWeight 1 0 0 1 1 1 1 = 0 := by norm_num [normalizedWeight, Nat.factorial]

theorem normalizedWeight_test_ne : normalizedWeight 1 0 0 1 1 1 1 ≠ 1 := by rw [normalizedWeight_test]; norm_num

theorem scaledEntry_test : scaledEntry 1 0 0 1 1 1 1 = 0 := by norm_num [scaledEntry, normalizedWeight, Nat.factorial]

theorem scaledEntry_test_ne : scaledEntry 1 0 0 1 1 1 1 ≠ 1 := by rw [scaledEntry_test]; norm_num

theorem entry_test : entry 1 1 0 0 0 0 = -3 := by norm_num [entry, Nat.factorial]

theorem entry_test_ne : entry 1 1 0 0 0 0 ≠ 0 := by rw [entry_test]; norm_num

theorem waveFactor_test : waveFactor 0 = 1 := by norm_num [waveFactor, Nat.factorial]

theorem waveFactor_test_ne : waveFactor 0 ≠ 0 := by rw [waveFactor_test]; norm_num

theorem action_test : action 1 0 0 1 = 1 := by simp [action]

theorem action_test_ne : action 1 0 0 1 ≠ 0 := by rw [action_test]; norm_num

theorem symbolAt_test : symbolAt 1 0 0 2 = 1 := by simp [symbolAt]

theorem symbolAt_test_ne : symbolAt 1 0 0 2 ≠ 0 := by rw [symbolAt_test]; norm_num

theorem column_test : column 1 0 0 0 2 1 = 1 := by simp [column, symbolAt]

theorem column_test_ne : column 1 0 0 0 2 1 ≠ 0 := by rw [column_test]; norm_num

theorem potential_test : potential 1 1 0 1 0 = 0 := by simp [potential]

theorem potential_test_ne : potential 1 1 0 1 0 ≠ 1 := by rw [potential_test]; norm_num

theorem drift_test : drift 1 1 0 1 = 0 := by simp [drift]

theorem drift_test_ne : drift 1 1 0 1 ≠ 1 := by rw [drift_test]; norm_num

theorem symbol_entry_test : PowerSeries.coeff 0 (normSymbol 1 1 0 0 0) = -3 := by simp [normSymbol, waveFactor_test, entry_test]

theorem symbol_entry_test_ne : PowerSeries.coeff 0 (normSymbol 1 1 0 0 0) ≠ 0 := by rw [symbol_entry_test]; norm_num

theorem column_entry_test : PowerSeries.coeff 0 (normColumn 0 1 1 0 0 0) = -3 := by simp [normColumn, normSymbol, waveFactor_test, entry_test]

theorem column_entry_test_ne : PowerSeries.coeff 0 (normColumn 0 1 1 0 0 0) ≠ 0 := by rw [column_entry_test]; norm_num

theorem row_checks_test :
    ∃ k P, rowChecks (Stencil.slope 80) 1 (3+Real.sqrt 3) 0 0 0 k P := by
  have hc := Stencil.from_test Stencil.verify_6_0 (by decide) (by decide)
  simpa using hc 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Stencil.scale]) (by norm_num [Stencil.scale])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem row_checks_test_ne : ¬ rowChecks 1 1 1 0 0 0 0 0 := by
  intro h
  simpa using h.1

theorem row_cover_test : rowCover := cover_all

theorem row_cover_test_ne : rowCover ≠ False := fun he => he ▸ cover_all

theorem covered_test : Stencil.covered 80 1000000000000 5000000000000
    0 1000000000000 0 1000000000000 :=
  Stencil.from_test Stencil.verify_6_0 (by decide) (by decide)

theorem covered_test_ne : Stencil.covered 80 1000000000000 5000000000000
    0 1000000000000 0 1000000000000 ≠ False :=
  fun he => he ▸ covered_test

theorem interval_test : Stencil.interval 1000000000000 5000000000000 := Stencil.band6

theorem interval_test_ne : Stencil.interval 1000000000000 5000000000000 ≠ False :=
  fun he => he ▸ interval_test

theorem sign_test : Stencil.signAt False 0 := ⟨le_rfl, False.elim⟩

theorem sign_test_ne : ¬ Stencil.signAt True 0 := fun h => lt_irrefl _ (h.2 trivial)

theorem alpha_test : 0 < Stencil.alpha := by unfold Stencil.alpha Stencil.denom; positivity

theorem alpha_test_ne : Stencil.alpha ≠ 0 := alpha_test.ne'

theorem value_test : Stencil.value Stencil.zeroForm 1 2 3 = 0 := by simp [Stencil.value, Stencil.zeroForm]

theorem value_test_ne : Stencil.value Stencil.zeroForm 1 2 3 ≠ 1 := by rw [value_test]; norm_num

theorem point_test : Stencil.point Stencil.zeroForm 0 1 2 3 4 5 6 = 0 := by simp [Stencil.point, Stencil.zeroForm]

theorem point_test_ne : Stencil.point Stencil.zeroForm 0 1 2 3 4 5 6 ≠ 1 := by rw [point_test]; norm_num

theorem tilt_slope_test : Stencil.slope 1000 = 1 := by norm_num [Stencil.slope]

theorem tilt_slope_test_ne : Stencil.slope 1000 ≠ 0 := by rw [tilt_slope_test]; norm_num

theorem poly_test : PowerSeries.coeff 0 (Stencil.poly 10 [2]) = 2 := by simp [Stencil.poly]

theorem poly_test_ne : PowerSeries.coeff 0 (Stencil.poly 10 [2]) ≠ 0 := by rw [poly_test]; norm_num

theorem stencil_zeroForm_test : Stencil.zeroForm.c = 0 := by decide +kernel

theorem stencil_zeroForm_test_ne : Stencil.zeroForm.c ≠ 1 := by decide +kernel

theorem stencil_plus_test : (Stencil.plus Stencil.zeroForm Stencil.zeroForm).b = 0 := by decide +kernel

theorem stencil_plus_test_ne : (Stencil.plus Stencil.zeroForm Stencil.zeroForm).b ≠ 1 := by decide +kernel

theorem stencil_times_test : (Stencil.times 2 Stencil.zeroForm).i = 0 := by decide +kernel

theorem stencil_times_test_ne : (Stencil.times 2 Stencil.zeroForm).i ≠ 1 := by decide +kernel

theorem stencil_accumulate_test : (Stencil.accumulate (fun _ => Stencil.zeroForm) 2).c = 0 := by decide +kernel

theorem stencil_accumulate_test_ne : (Stencil.accumulate (fun _ => Stencil.zeroForm) 2).c ≠ 1 := by decide +kernel

theorem stencil_mass_test : Stencil.mass 1 0 = 20922789888000 := by decide +kernel

theorem stencil_mass_test_ne : Stencil.mass 1 0 ≠ 0 := by decide +kernel

theorem stencil_factor_test : Stencil.factor 1 0 0 = 20922789888000 := by decide +kernel

theorem stencil_factor_test_ne : Stencil.factor 1 0 0 ≠ 0 := by decide +kernel

theorem stencil_base_test : (Stencil.base 1 0 0).b = 20922789888000 := by decide +kernel

theorem stencil_base_test_ne : (Stencil.base 1 0 0).b ≠ 0 := by decide +kernel

theorem stencil_outer_test : (Stencil.outer 1 0 0).i = -20922789888000 := by decide +kernel

theorem stencil_outer_test_ne : (Stencil.outer 1 0 0).i ≠ 0 := by decide +kernel

theorem stencil_middle_test : (Stencil.middle 1 0 0).b = 41845579776000 := by decide +kernel

theorem stencil_middle_test_ne : (Stencil.middle 1 0 0).b ≠ 0 := by decide +kernel

theorem stencil_raw_test : (Stencil.raw 1 0 0).c = -20922789888000 := by decide +kernel

theorem stencil_raw_test_ne : (Stencil.raw 1 0 0).c ≠ 0 := by decide +kernel

theorem stencil_atIndex_test : (Stencil.atIndex (Stencil.raw 1 0) 0).b = 20922789888000 := by decide +kernel

theorem stencil_atIndex_test_ne : (Stencil.atIndex (Stencil.raw 1 0) 0).b ≠ 0 := by decide +kernel

theorem stencil_convolve_test : (Stencil.convolve 1 0 [2] 0).b = 41845579776000 := by decide +kernel

theorem stencil_convolve_test_ne : (Stencil.convolve 1 0 [2] 0).b ≠ 0 := by decide +kernel

theorem stencil_testForm_test : (Stencil.testForm 1 0 [1] 0).b = 20922789888000 := by decide +kernel

theorem stencil_testForm_test_ne : (Stencil.testForm 1 0 [1] 0).b ≠ 0 := by decide +kernel

theorem stencil_scale_test : Stencil.scale = 1000000000000 := by decide +kernel

theorem stencil_scale_test_ne : Stencil.scale ≠ 0 := by decide +kernel

theorem stencil_denom_test : Stencil.denom = 1000000000000000000000 := by decide +kernel

theorem stencil_denom_test_ne : Stencil.denom ≠ 0 := by decide +kernel

theorem stencil_low_test : Stencil.low = 4732050807568877293527 := by decide +kernel

theorem stencil_low_test_ne : Stencil.low ≠ 0 := by decide +kernel

theorem stencil_sample_test : Stencil.sample Stencil.zeroForm 0 1 2 3 4 5 6 = 0 := by decide +kernel

theorem stencil_sample_test_ne : Stencil.sample Stencil.zeroForm 0 1 2 3 4 5 6 ≠ 1 := by decide +kernel

theorem stencil_screen_test : Stencil.screen Stencil.zeroForm 0 1 1 0 0 0 = false := by decide +kernel

theorem stencil_screen_test_ne : Stencil.screen Stencil.zeroForm 0 1 1 0 0 0 ≠ true := by decide +kernel

theorem stencil_triple_test : Stencil.triple 1 2 (fun i j => decide (i ≤ j)) = true := by decide +kernel

theorem stencil_triple_test_ne : Stencil.triple 1 2 (fun i j => decide (i ≤ j)) ≠ false := by decide +kernel

theorem stencil_boxTest_test : Stencil.boxTest Stencil.zeroForm 0 1 2 0 0 0 0 = false := by decide +kernel

theorem stencil_boxTest_test_ne : Stencil.boxTest Stencil.zeroForm 0 1 2 0 0 0 0 ≠ true := by decide +kernel

theorem stencil_everyRow_test : Stencil.everyRow (fun i => decide (0 < i)) 2 = true := by decide +kernel

theorem stencil_everyRow_test_ne : Stencil.everyRow (fun i => decide (0 < i)) 2 ≠ false := by decide +kernel

theorem valid_check : ∃ p, Stencil.check 80 6 p false
    1000000000000 5000000000000 0 1000000000000 0 1000000000000 = true :=
  ⟨_, Stencil.verify_6_0⟩

theorem stencil_check_test : Stencil.check 80 0 [] false 1 1 0 0 0 0 = false := by decide +kernel

theorem stencil_check_test_ne : Stencil.check 80 0 [] false 1 1 0 0 0 0 ≠ true := by decide +kernel

end CriticalDimensionCheungHillmanRemmenPlanar.Sanity
