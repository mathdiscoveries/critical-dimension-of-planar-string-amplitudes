module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.RowChecks
public import CriticalDimensionCheungHillmanRemmenPlanar.Interior

/-!
# From finite column tests to the original spin coefficient
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem tested_quotient {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {a t D d b κ : ℝ} {n L : ℕ} (hn : 0 < (n:ℝ)) (hb : 1 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    (hb' : b/n=d+D) (hk : κ/n=1+t) (he : d*n+2*L+1=n)
    (ha : 0 ≤ a) (ht : 0 < t) (h : D ≤ 5*t)
    (hD : 5*(n:ℝ)⁻¹ ≤ D) (hd : 0 ≤ d)
    (hc : ∀ p : ℕ, 1 ≤ p → p ≤ L → ∃ k B,
      rowChecks a t D d (2*((L:ℝ)-p)/n) (n:ℝ)⁻¹ k B) :
    0 < coeff L (P*S⁻¹^n) := by
  obtain ⟨A,h₁,h₂,h₃⟩ := sinh_pair hs
  have h₄ : constantCoeff S = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hs]
    norm_num
  have h₅ : constantCoeff A = 1 := by
    apply_fun coeff 0 at h₁
    rw [euler_coeff,map_sub,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,h₄] at h₁
    simp at h₁
    linarith
  have hq : P*S⁻¹^n*S^n = P := by
    rw [mul_assoc, ← mul_pow, mul_comm S⁻¹,
      PowerSeries.mul_inv_cancel S (by simp [h₄]), one_pow, mul_one]
  have hw := wave_equation h₁ h₂ h₃ (fun h => by simp [h] at h₄) hq (phi_ode (by linarith) hp)
  apply triangular_positive (V:=potential S A n b κ) (T:=drift S A n b) (W:=S^2) (a:=a)
  · simp [potential,h₄,h₅]
  · simp [drift,h₄,h₅]
    linarith
  · simp [h₄]
  · have hz : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,hp]
      simp [rise]
    simp [h₄,hz]
  · unfold action potential drift
    linear_combination -hw
  intro p h1 h2
  obtain ⟨k,B,hc'⟩ := hc p h1 h2
  refine ⟨(tilt a)⁻¹^(L-p+k+2)*B*tilt a^2,by simpa [tilt] using hc'.1,?_⟩
  intro g hg
  let q := 2*((L:ℝ)-p)/n
  let Q := 2*((L:ℝ)-1-g)/n
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (by exact_mod_cast h2))) hn.le
  have hpg : (g:ℝ)+1 ≤ p := by exact_mod_cast hg
  have hQ : q ≤ Q := div_le_div_of_nonneg_right (by linarith) hn.le
  have hQ' : Q ≤ 1 := by
    unfold Q
    rw [div_le_iff₀ hn]
    linarith [mul_nonneg hd hn.le,Nat.cast_nonneg (α:=ℝ) g]
  have hg' : 2*(g:ℝ)/n=1-Q-d-3*(n:ℝ)⁻¹ := by
    unfold Q
    field_simp
    linarith
  have hh := norm_column_eq hs h₁ h₂ h₃ hn hb' hk hg'
    (show 2*((L-1-g:ℕ):ℝ)/n=Q by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]) a
  have hs' := hc'.2.2.2.1 (p-g) (by omega)
  rw [show 2*((L:ℝ)-p)/n+2*(((p-g:ℕ):ℝ)-1)*(n:ℝ)⁻¹=Q by
    rw [Nat.cast_sub hg.le]; unfold Q; ring,← hh] at hs'
  apply multiplier_entry (P:=B) ha h2 hg k
  · intro hj
    specialize hs' hj
    rw [mul_left_comm B, mul_left_comm _ (C _),coeff_C_mul] at hs'
    exact pos_of_mul_pos_right hs' (by positivity)
  intro _ j hj
  have hhi := row_high hc' ha ht h hD (by positivity) hd hq0 hQ hQ' j hj
  rw [← hh,mul_left_comm B,coeff_C_mul] at hhi
  exact pos_of_mul_pos_right hhi (by positivity)

theorem tested_spin {a x : ℝ} (ha : 0 ≤ a) (hx : 6 < x) {l L n : ℕ}
    (he : n=l+2*L+1)
    (h : (Fcrit x-1)/(2*n) ≤ 5*((x-1)/n)) (hD : 5*(n:ℝ)⁻¹ ≤ (Fcrit x-1)/(2*n))
    (ht : ∀ p : ℕ, 1 ≤ p → p ≤ L → ∃ k B,
      rowChecks a ((x-1)/n) ((Fcrit x-1)/(2*n)) (l/n) (2*((L:ℝ)-p)/n) (n:ℝ)⁻¹ k B)
    {c : ℕ → ℝ} (hc : IsCoeffs x (Fcrit x) n c) : 0 < c l := by
  subst n
  have hl : 0 < x := by linarith
  have hd := candidate_gt_three hl
  let D := Fcrit x
  let μ := (D-3)/2
  let m := l+2*L
  let κ := (m:ℝ)+x
  let b := μ+l+1
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ D; linarith
  have hb : 0 < b := by unfold b; positivity
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise b j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)) :=
    fun j => coeff_mk _ _
  let n := ((m+1:ℕ):ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hh : 0 < coeff L (P*S⁻¹^(m+1)) := by
    apply tested_quotient hs hn (by unfold b; linarith [Nat.cast_nonneg (α:=ℝ) l] : 1 < b) hp
      _ _ _ ha (by exact div_pos (by linarith) hn) h hD (by positivity) ht
    · change b/n= (l:ℝ)/n+(Fcrit x-1)/(2*n)
      unfold b μ D
      field_simp
      ring
    · change κ/n=1+(x-1)/n
      field_simp
      unfold κ n
      push_cast
      ring
    · change (l:ℝ)/n*n+2*L+1=n
      rw [div_mul_cancel₀ _ hn.ne']
      unfold n m
      push_cast
      ring
  have he := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+x) m) = _ at he
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at he
  have hpos : 0 < κ^m * (c l * rise μ l) := by
    rw [he]
    exact mul_pos (by positivity) hh
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by positivity)) (rise_pos hμ l).le

end CriticalDimensionCheungHillmanRemmenPlanar
