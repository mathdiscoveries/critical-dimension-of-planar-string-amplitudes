module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Jets
public import CriticalDimensionCheungHillmanRemmenPlanar.Extraction

/-!
# The Taylor sign identity for all spins of allowed parity
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem jet_wave {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    (lam : ℝ) {D : ℝ} (hd : 3 < D) (n l : ℕ)
    (hP : ∀ j, coeff j P = (((n:ℝ)-1+lam)^2/4)^j /
      (rise ((D-3)/2+l+1) j * (Nat.factorial j : ℝ))) :
    jet (waveH lam D n l) = PowerSeries.map Complex.ofRealHom (P*S⁻¹^n) := by
  let b := (l:ℝ)+(D-1)/2
  let κ := (n:ℝ)-1+lam
  let g := fun z:ℂ => ∑' j:ℕ, z^j / (Nat.factorial (2*j+1) : ℂ)
  let w := fun j:ℕ => rise b j * (Nat.factorial j : ℝ)
  have hw (j : ℕ) : (Nat.factorial j : ℝ) ≤ w j := by
    apply le_mul_of_one_le_left (by positivity)
    apply Finset.one_le_prod₀
    intro i _
    unfold b
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) i]
  have h0 : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, hs]; simp
  apply jet_quotient n h0 (entire_factorial ((κ:ℂ)^2/4) w hw 0)
    (sinh_series_entire 0) (wave_analytic lam hd n l)
  · filter_upwards [(sinh_series_entire 0).continuousAt.eventually_ne
      (show g 0 ≠ 0 by unfold g; rw [sinh_series_origin]; exact one_ne_zero)] with z hz
    unfold waveH
    dsimp only
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    simp only [w,rise,b,κ,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_add,
      Complex.ofReal_natCast, div_mul_eq_mul_div]
  · ext k
    rw [jet_factorial _ _ hw, coeff_map,hP,show (D-3)/2 + (l:ℝ)+1=b by unfold b;ring]
    simp [w,κ]
  · ext k
    rw [coeff_map,hs]
    simpa using jet_factorial 1 (fun j => (Nat.factorial (2*j+1) :ℝ))
      (fun j=> by exact_mod_cast Nat.factorial_le (by omega : j ≤ 2*j+1)) k

/-- The depth-L Taylor coefficient of H has the partial wave's sign.
A positive real factor relates the two with the monic normalization. -/
theorem planar_taylor_sign (lam D : ℝ) (n l L : ℕ) (c : ℕ → ℝ)
    (hlam : 0 < lam) (hD : 3 < D) (hn : n = l + 2 * L + 1) (hc : IsCoeffs lam D n c) :
    AnalyticAt ℂ (waveH lam D n l) 0 ∧
    ∃ a : ℝ, 0 < a ∧ (c l : ℂ) =
      a * (iteratedDeriv L (waveH lam D n l) 0 / (Nat.factorial L : ℂ)) := by
  subst n
  let μ := (D-3)/2
  let m := l+2*L
  let κ := (m:ℝ)+lam
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ; linarith
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise (μ+l+1) j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have he := project_series hs hk μ hμ l L (P:=P) (fun j=>coeff_mk _ _)
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+lam) m) = _ at he
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at he
  have hj := jet_wave hs lam hD (m+1) l (P:=P) (by
    intro j
    rw [show ((m+1:ℕ):ℝ)-1+lam=κ by simp [κ]]
    exact coeff_mk _ _)
  have hr := rise_pos hμ l
  refine ⟨wave_analytic _ hD _ _, ((Nat.factorial m:ℝ)*κ^l/2^l)/(κ^m * rise μ l),
    by positivity, ?_⟩
  rw [← jet_coeff, hj, coeff_map, Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  convert he using 1; ring

end CriticalDimensionCheungHillmanRemmenPlanar
