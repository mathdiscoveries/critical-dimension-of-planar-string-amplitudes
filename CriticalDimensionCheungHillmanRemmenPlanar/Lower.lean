module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Rows

/-!
# Positivity through the lower line at every level
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem wave_positive {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {lam D : ℝ} (hl : 0 < lam) (hd : 3 < D)
    (l L K : ℕ) (hk : K ≤ L) (hD : D ≤ 3*lam + 5 + 4*((L:ℝ)-K))
    (hp : ∀ j, coeff j P = ((((l+2*L:ℕ):ℝ)+lam)^2/4)^j /
      (rise ((D-3)/2+l+1) j * (Nat.factorial j : ℝ))) :
    ∀ p : ℕ, p ≤ K → 0 < coeff p (P*S⁻¹^(l+2*L+1)) := by
  apply positive_block hl hd l L K hk hD (fun p => coeff p (P*S⁻¹^(l+2*L+1)))
  · have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
    have h₁ : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,hp]
      simp [rise]
    simp [coeff_zero_eq_constantCoeff_apply,h₀,h₁]
  intro p _ _
  dsimp only
  have he := wave_rows hs (by linarith [Nat.cast_nonneg (α := ℝ) l] :
    0 < (D-3)/2+l+1) hp (l+2*L+1) p
  dsimp only at he
  rw [show (D-3)/2+(l:ℝ)+1 = l+(D-1)/2 by ring,
    show ((l+2*L:ℕ):ℝ)+lam = (l:ℝ)+2*L+1+lam-1 by push_cast;ring] at he
  push_cast at he
  exact he

theorem below_line {lam D : ℝ} (hl : 0 < lam) (hd : 3 < D) (hu : D ≤ 3*lam+5)
    (l L : ℕ) {c : ℕ → ℝ} (hc : IsCoeffs lam D (l+2*L+1) c) : 0 < c l := by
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
  have h := wave_positive hs hl hd l L L le_rfl (by simpa using hu)
    (P:=P) (fun j => coeff_mk _ _) L le_rfl
  have hr := rise_pos hμ l
  have hpos : 0 < κ^m * (c l * rise μ l) := he.symm ▸
    (show 0 < ((Nat.factorial m:ℝ) * κ^l / 2^l) * coeff L (P*S⁻¹^(m+1)) by
      exact mul_pos (by positivity) h)
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by positivity)) hr.le

theorem lower_nonneg {lam D : ℝ} (hl : 0 < lam) (hd : 3 < D) (hu : D ≤ 3*lam+5)
    (n : ℕ) (hn : 1 ≤ n) : AllNonneg lam D n := by
  obtain ⟨c,hc,_,ho⟩ := (planar_expansion lam D n hl hd hn).2
  refine ⟨c,hc,fun l h => ?_⟩
  rcases Nat.even_or_odd (n-1-l) with ⟨L,hL⟩|he
  · exact (below_line hl hd hu l L (by rwa [show l+2*L+1=n by omega])).le
  · exact (ho l h he).ge

end CriticalDimensionCheungHillmanRemmenPlanar
