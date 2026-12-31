module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Lower

/-!
# From the first-exit weights to strict positivity of a partial wave
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


open PowerSeries Finset

/-- The normalized row is indexed by the distance u from the final
row L. The entries in it are indexed by the distance R from L. -/
theorem reversed_row {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    (n L u : ℕ) (hu : u < L) :
    let H := P*S⁻¹^n
    let p := L-u
    coeff p H = ∑ R ∈ Ico (u+1) (L+1),
      ((2:ℝ)^(2*(p+1-(L-R))-1) / (Nat.factorial (2*(p+1-(L-R))) : ℝ) *
        recWeight n b κ (L-R:ℕ) (p+1-((L-R:ℕ):ℝ)) /
        (4*p*(p+b-1))) * coeff (L-R) H := by
  intro H p
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by unfold p; omega)
  have hd : 0 < 4*(p:ℝ)*(p+b-1) := mul_pos (by positivity) (by linarith)
  let f := fun g : ℕ => ((2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
        recWeight n b κ g (p+1-(g:ℝ)) / (4*p*(p+b-1))) * coeff g H
  change coeff p H = ∑ R ∈ Ico (u+1) (L+1), f (L-R)
  rw [sum_Ico_reflect f (u+1) le_rfl, Nat.sub_self, Nat.Ico_zero_eq_range,
    Nat.add_sub_add_right]
  apply mul_left_cancel₀ hd.ne'
  unfold H
  rw [wave_rows hs hb hp n p, mul_sum]
  apply sum_congr rfl
  intro g _
  unfold f H
  rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']

/-- A sufficient test for the final row of (19) in the variables of (21).
The sign conditions here are on rational expressions, before clearing
denominators or changing the parameter. -/
theorem exit_test {lam D : ℝ} (hl : 0 < lam) (hd : 3 < D)
    (l L w : ℕ) (hw : 1 ≤ w) (hw' : w ≤ L)
    (hu : w = L ∨ D ≤ 3*lam+5+4*w) {c : ℕ → ℝ} (hc : IsCoeffs lam D (l+2*L+1) c) :
    let b := (D-3)/2+l+1
    let n := l+2*L+1
    let κ := ((l+2*L:ℕ):ℝ)+lam
    let C := fun u R : ℕ =>
      let p := L-u
      let g := L-R
      (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
        recWeight n b κ g (p+1-(g:ℝ)) / (4*p*(p+b-1))
    ∀ F : ℕ → ℝ, F 0 = 1 →
      (∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d) →
      (∀ R, w ≤ R → R ≤ L → 0 ≤ ∑ u ∈ range w, F u * C u R) →
      0 < ∑ u ∈ range w, F u * C u L → 0 < c l := by
  intro b n κ C F hf hs' he ht
  let μ := (D-3)/2
  let m := l+2*L
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ; linarith
  have hb : 0 < b := by change 0 < μ+l+1; positivity
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise b j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)) :=
    fun j => coeff_mk _ _
  let h := fun j => coeff j (P*S⁻¹^n)
  have h0 : h 0 = 1 := by
    have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
    have h₁ : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,hp]
      simp [rise]
    simp [h,coeff_zero_eq_constantCoeff_apply,h₀,h₁]
  have hbulk (j : ℕ) (hj : j ≤ L-w) : 0 < h j := by
    rcases hu with heq|hu
    · rw [show j = 0 by omega,h0]
      norm_num
    exact wave_positive hs hl hd l L (L-w) (Nat.sub_le _ _)
      (by rw [Nat.cast_sub hw']; linarith) hp j hj
  have hexit := first_exit hw hw' C F h hf hs'
    (fun u h' => reversed_row hs hb hp n L u (h'.trans_le hw'))
  have hpos := exit_positive hw' h0 (fun j hj => (hbulk j hj).le)
    (E:=fun R => ∑ u ∈ range w, F u * C u R) he ht hexit
  have ht' := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at ht'
  change κ^m * project μ 1 l m (residue (m+lam) m) = _ at ht'
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at ht'
  have hp' : 0 < κ^m * (c l * rise μ l) := by
    rw [ht']
    exact mul_pos (by positivity) hpos
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hp' (by positivity)) (rise_pos hμ l).le

end CriticalDimensionCheungHillmanRemmenPlanar
