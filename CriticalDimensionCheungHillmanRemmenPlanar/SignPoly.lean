module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Main

/-!
# Polynomial sign tests at a fixed minimizing level
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

/-- Clear the positive rising factorial at the final depth before expanding
the convolution. The entries u are independent of the parameter. -/
theorem clear_rise (B K : ℝ[X]) (L : ℕ) (u : ℕ → ℝ) :
    ∃ Q : ℝ[X], ∀ x : ℝ, 0 < B.eval x →
      Q.eval x = rise (B.eval x) L * ∑ j ∈ range (L+1),
        (K.eval x)^j / (rise (B.eval x) j * (Nat.factorial j : ℝ)) * u (L-j) := by
  refine ⟨∑ j ∈ range (L+1), K^j * C (u (L-j) / (Nat.factorial j : ℝ)) *
    ∏ i ∈ range (L-j), (B+C (j:ℝ)+C (i:ℝ)), ?_⟩
  intro x hx
  rw [eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ L := by simpa using hj
  have he : rise (B.eval x) L = rise (B.eval x) j * rise (B.eval x+j) (L-j) := by
    rw [← rise_add,Nat.add_sub_of_le h]
  have hr := rise_pos hx j
  rw [he,eval_mul,eval_mul,eval_pow,eval_C,eval_prod]
  simp only [eval_add,eval_C]
  change _ * rise (B.eval x+j) (L-j) = _
  field_simp

theorem sign_polynomial (M l L : ℕ) :
    ∃ Q : ℝ[X], ∀ x : ℝ, 0 < x → Minimizer x M →
      ∀ c, IsCoeffs x (Fcrit x) (l+2*L+1) c → (c l < 0 ↔ Q.eval x < 0) := by
  let m := l+2*L
  let D : ℝ[X] := 1 + C 6*X + (C (M:ℝ)+C 3*(X-1)^2*C ((M:ℝ)⁻¹))
  let B := (D-C 3)*C (1/2)+C (l:ℝ)+1
  let K := (C (m:ℝ)+X)^2*C (1/4)
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let u := fun j => PowerSeries.coeff j (S⁻¹^(m+1))
  obtain ⟨Q,hQ⟩ := clear_rise B K L u
  refine ⟨Q,?_⟩
  intro x hx hm c hc
  let μ := (Fcrit x-3)/2
  let κ := (m:ℝ)+x
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ; linarith [candidate_gt_three hx]
  have heB : B.eval x = μ+l+1 := by
    unfold μ
    rw [hm.2]
    simp [B,D,div_eq_mul_inv]
  have heK : K.eval x = κ^2/4 := by simp [K,κ,div_eq_mul_inv]
  have hb : 0 < μ+l+1 := by positivity
  have he := hQ x (heB.symm ▸ hb)
  rw [heB,heK] at he
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise (μ+l+1) j * (Nat.factorial j : ℝ))
  have hs : ∀ j, PowerSeries.coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => PowerSeries.coeff_mk _ _
  have ht := project_series hs hk μ hμ l L (P:=P) (fun j=>PowerSeries.coeff_mk _ _)
  dsimp only at ht
  change κ^m * project μ 1 l m (residue (m+x) m) = _ at ht
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ht
  simp only [P,PowerSeries.coeff_mk] at ht
  have hr := rise_pos hμ l
  rw [← not_le, ← not_le, he, mul_nonneg_iff_of_pos_left (rise_pos hb L), ← mul_nonneg_iff_of_pos_right hr,
    ← mul_nonneg_iff_of_pos_left (pow_pos hk m), ht,
    mul_nonneg_iff_of_pos_left (by positivity)]

end CriticalDimensionCheungHillmanRemmenPlanar
