module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Symbol

/-!
# Coefficients beyond the finite column tests
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset

theorem entry_mono {D q Q r : ℝ} (t d : ℝ) (h : q ≤ Q) (hQ : Q ≤ 1)
    (hD : 5*r ≤ D) (hr : 0 ≤ r) (j : ℕ) :
    entry t D d q r j ≤ entry t D d Q r j := by
  unfold entry
  have hh : 0 ≤ 2-Q-q-8*r+2*D+2*j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hh]

theorem entry_high {t D d r : ℝ} (ht : 0 < t) (h : D ≤ 5*t)
    (hD : 5*r ≤ D) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (j : ℕ) (hj : 6 ≤ j) :
    0 < entry t D d 0 r j := by
  unfold entry
  rw [ite_eq_right (by omega)]
  have hj' : (6:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 0 ≤ 2*D-2*r+d := by linarith
  have h2 : 0 ≤ 6*D-15*r+7+7*j := by linarith
  have h3 : 0 < (2*(j:ℝ)-9)*((j:ℝ)+1)*t := by
    exact mul_pos (mul_pos (by linarith) (by positivity)) ht
  linarith only [h3, mul_nonneg hd h1, mul_nonneg hr h2,
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*((j:ℝ)+1) by positivity),
    show 0 ≤ t^2*((j:ℝ)+1)*(2*((j:ℝ)+1)-1) by
      exact mul_nonneg (by positivity) (by linarith),ht]

theorem normColumn_succ (a t D d q r : ℝ) (i : ℕ) :
    coeff (i+2) (normColumn a t D d q r) =
      waveFactor (i+2) * entry t D d q r (i+2) +
      a * (waveFactor (i+1) * (entry t D d q r (i+1) + entry t D d 0 r (i+1) +
        q*(q-2*r))) + a^2 * (waveFactor i * entry t D d 0 r i) := by
  dsimp only [normColumn,normSymbol]
  rw [map_add (coeff _),map_add (coeff _),mul_assoc (C a) X,coeff_C_mul,
    coeff_succ_X_mul, mul_pow,←map_pow,mul_assoc (C (a^2)),coeff_C_mul,sq X,
    mul_assoc X,coeff_succ_X_mul,coeff_succ_X_mul]
  simp only [map_add (coeff _),coeff_C_mul,coeff_mk]
  ring

theorem factor_pos (i : ℕ) : 0 < waveFactor i := by unfold waveFactor; positivity

theorem column_mono {a D q Q r : ℝ} (t d : ℝ) (ha : 0 ≤ a)
    (h : q ≤ Q) (hQ : Q ≤ 1) (hD : 5*r ≤ D) (hr : 0 ≤ r)
    (i : ℕ) (hi : 2 ≤ i) :
    coeff i (normColumn a t D d q r) ≤ coeff i (normColumn a t D d Q r) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  rw [normColumn_succ,normColumn_succ]
  have he : entry t D d q r (j+1)+entry t D d 0 r (j+1)+q*(q-2*r) ≤
      entry t D d Q r (j+1)+entry t D d 0 r (j+1)+Q*(Q-2*r) := by
    unfold entry
    linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2-10*r+2*D+2*((j+1:ℕ):ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) (j+1)])]
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left (entry_mono t d h hQ hD hr _) (factor_pos _).le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (factor_pos _).le) ha)) _

theorem column_high {a t D d q r : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (h : D ≤ 5*t)
    (hD : 5*r ≤ D) (hr : 0 ≤ r) (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (i : ℕ) (hi : 8 ≤ i) : 0 < coeff i (normColumn a t D d q r) := by
  apply lt_of_lt_of_le _ (column_mono t d ha hq hq' hD hr i (by omega))
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  rw [normColumn_succ,zero_mul,add_zero]
  have h₀ := entry_high ht h hD hr hd j (by omega)
  have h₁ := entry_high ht h hD hr hd (j+1) (by omega)
  have h₂ := entry_high ht h hD hr hd (j+2) (by omega)
  have := factor_pos j
  have := factor_pos (j+1)
  have := factor_pos (j+2)
  positivity

end CriticalDimensionCheungHillmanRemmenPlanar
