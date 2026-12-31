module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Rows

/-!
# The first correction at arbitrary depth and the small parameter ranges
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem first_correction {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    (n : ℕ) : coeff 1 (P*S⁻¹^n) = κ^2/(4*b) - n/6 := by
  have he := wave_rows hs hb hp n 1
  have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
  have h₁ : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hp]
    simp [rise]
  norm_num [recWeight,coeff_zero_eq_constantCoeff_apply,h₀,h₁] at he
  rw [← PowerSeries.inv_pow] at he
  field_simp
  linarith

theorem first_identity {lam D : ℝ} (l L : ℕ) :
    let n := ((l+2*L+1:ℕ):ℝ)
    let b := (l:ℝ)+(D-1)/2
    3*(n-1+lam)^2 - 2*b*n =
      n*(4*(L-1:ℝ) + (n+3*(lam-1)^2/n) - (D-1-6*lam)) := by
  dsimp only
  push_cast
  field_simp
  ring

theorem first_lower {lam : ℝ} (hl : 0 < lam) (l L : ℕ) (hL : 2 ≤ L) :
    let n := ((l+2*L+1:ℕ):ℝ)
    let b := (l:ℝ)+(Fcrit lam-1)/2
    0 < n*(L-1:ℝ)/(3*b) ∧
      n*(L-1:ℝ)/(3*b) ≤ (n-1+lam)^2/(4*b) - n/6 := by
  intro n b
  have hn : 0 < n := by unfold n; positivity
  have hb : 0 < b := by unfold b; linarith [candidate_gt_three hl,Nat.cast_nonneg (α:=ℝ) l]
  have hu : 0 < (L:ℝ)-1 := by
    have h : (2:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  refine ⟨by positivity,?_⟩
  have h := candidate_le lam (by omega : 3 ≤ l+2*L+1)
  have he : 3*(n-1+lam)^2 - 2*b*n =
      n*(4*(L-1:ℝ) + (n+3*(lam-1)^2/n) - (Fcrit lam-1-6*lam)) :=
    first_identity l L
  have hp : 0 ≤ n*((n+3*(lam-1)^2/n) - (Fcrit lam-1-6*lam)) :=
    mul_nonneg hn.le (by unfold n; linarith)
  have he' : 4*n*(L-1:ℝ) ≤ 3*(n-1+lam)^2 - 2*b*n := by linarith
  field_simp
  linarith

/-- Covering intervals in δ = λ−1 for the seven small-parameter pieces. -/
theorem seven_pieces {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 6) {M : ℕ}
    (hm : Minimizer lam M) :
    let d := lam-1
    (M = 3 ∧ -1 < d ∧ d ≤ 2) ∨ (M = 4 ∧ 2 ≤ d ∧ d ≤ 13/5) ∨
    (M = 5 ∧ 5/2 ≤ d ∧ d ≤ 19/6) ∨ (M = 6 ∧ 25/8 ≤ d ∧ d ≤ 15/4) ∨
    (M = 7 ∧ 11/3 ≤ d ∧ d ≤ 13/3) ∨ (M = 8 ∧ 30/7 ≤ d ∧ d ≤ 49/10) ∨
    (M = 9 ∧ 39/8 ≤ d ∧ d ≤ 5) := by
  have h3 := hm.1
  obtain ⟨h,h'⟩ := (minimizer_iff lam h3).mp hm
  have h9 : M ≤ 9 := by
    by_contra! hh
    have h10 : (10:ℝ) ≤ M := by exact_mod_cast (by omega : 10 ≤ M)
    rcases h with h|h
    · omega
    nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hu)]
  interval_cases M <;> norm_num at h h' ⊢ <;> constructor <;> nlinarith

end CriticalDimensionCheungHillmanRemmenPlanar
