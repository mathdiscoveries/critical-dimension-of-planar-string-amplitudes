module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Lower
public import CriticalDimensionCheungHillmanRemmenPlanar.First

/-!
# Strict positivity when the parameter dominates the level or the spin dominates both scales
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset PowerSeries

theorem candidate_linear {a : ℝ} (ha : 1 ≤ a) : Fcrit a ≤ 10*a+5 := by
  obtain ⟨k,hk⟩ := minimum_exists a
  obtain ⟨hl,hu⟩ := (minimizer_iff a hk.1).mp hk
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk.1
  have hd : 3*(a-1)^2/(k:ℝ) ≤ k+1 := (div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr
    (by linarith)
  rw [hk.2]
  rcases hl with rfl|hl
  · norm_num at hd ⊢
    linarith
  have h : (k:ℝ) ≤ 2*a := by nlinarith [sq_nonneg ((k:ℝ)-1-2*(a-1))]
  linarith

/-- The potentially negative summand in the expanded row is paid for
by the parameter square or the spin terms. -/
theorem weight_margin {a l g n u : ℝ} (ha : 1 ≤ a) (_hn : 0 < n)
    (hg : 2*g ≤ n) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (h : 5*n ≤ a ∨ (n ≤ 2*l ∧ 54*a ≤ l)) :
    0 < 3*a^2 + (7*a^2/2)*u + l^2 + l*(2*a*u^2) - 7*a*(n*(u+1)+2*g) := by
  have ha' : 0 < a := by linarith
  have he := mul_nonneg ha'.le (sub_nonneg.mpr hg)
  rcases h with h|⟨h,h'⟩
  · have hb := mul_nonneg ha'.le (sub_nonneg.mpr h)
    linarith [mul_nonneg hb hu,show 0 ≤ a^2*u by positivity, sq_pos_of_pos ha', sq_nonneg l,
      show 0 ≤ l*(2*a*u^2) by positivity]
  have hb := mul_nonneg ha'.le (sub_nonneg.mpr h)
  have hl' : 0 < l := by linarith
  linarith [mul_nonneg hb hu, mul_nonneg ha'.le hl, mul_nonneg hl'.le (sub_nonneg.mpr h'),
    mul_nonneg (mul_nonneg ha'.le hl'.le) (sq_nonneg (2*u-7)),
    show 0 ≤ (7*a^2/2)*u by positivity, sq_pos_of_pos ha']

theorem weight_extreme {a : ℝ} (ha : 1 ≤ a) (l L p g : ℕ) (hg : g < p) (hp : p ≤ L)
    (h : 5*((l:ℝ)+2*L+1) ≤ a ∨ ((l:ℝ)+2*L+1 ≤ 2*l ∧ 54*a ≤ l)) :
    let c := (l:ℝ)+2*L+1
    recWeight c (l+(Fcrit a-1)/2) (c+a-1) g (p+1-(g:ℝ)) > 0 := by
  have h1 : (p:ℝ) ≤ L := by exact_mod_cast hp
  have h2 : (g:ℝ)+1 ≤ p := by exact_mod_cast hg
  let q := (L:ℝ)-p
  let u := (p:ℝ)-g-1
  let d := 3*a+5+4*q-Fcrit a
  have hq : 0 ≤ q := sub_nonneg.mpr h1
  have hu : 0 ≤ u := by unfold u; linarith
  have hd : 0 ≤ d+7*a := by unfold d; linarith [candidate_linear ha]
  have ha' : 0 < a := by linarith
  have he : (L:ℝ) = q+g+u+1 := by unfold q u; ring
  have hn := Nat.cast_nonneg (α:=ℝ) l
  have h' := weight_margin (g:=g) (n:=(l:ℝ)+2*L+1) ha (by positivity) (by linarith) hu hn h
  dsimp only
  rw [he,show Fcrit a-1 = 3*a+4+4*q-d by unfold d; ring,
    show (p:ℝ)+1-g = u+2 by unfold u; ring, weight_expansion]
  rw [he] at h'
  have ht : 0 ≤ (d+7*a)*((l+2*(q+g+u+1)+1)*(u+1)+2*g) := by positivity
  have hb : 0 ≤ 6*a*q + 3*a + g*(4*a*u^2 + 8*a*u + 4*u^2 + 8*u) +
      l*(4*a*u + 3*a + 4*q + 2*u^2 + 4*u + 2) +
      4*q^2 + 4*q + u^3*(4*a+4) + u^2*(a^2 + 4*a*q + 12*a + 4*q + 11) +
      u*(8*a*q + 11*a + 8*q + 15/2) := by positivity
  linarith only [h', ht, hb]

/-- Induction for all rows of a single wave at the candidate dimension. -/
theorem strict_of_weights {a : ℝ} (hl : 0 < a) (l L : ℕ)
    (h : ∀ p g : ℕ, g < p → p ≤ L →
      let n := (l:ℝ)+2*L+1
      0 < recWeight n (l+(Fcrit a-1)/2) (n+a-1) g (p+1-(g:ℝ)))
    {c : ℕ → ℝ} (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  have hd := candidate_gt_three hl
  let D := Fcrit a
  let μ := (D-3)/2
  let m := l+2*L
  let κ := (m:ℝ)+a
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
  have hh (p : ℕ) (hp' : p ≤ L) : 0 < coeff p (P*S⁻¹^(m+1)) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases he : p = 0
      · have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
        have h₁ : constantCoeff P = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply,hp]
          simp [rise]
        simp [he,coeff_zero_eq_constantCoeff_apply,h₀,h₁]
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      have h2 : 0 < 4*(p:ℝ)*(p+b-1) := mul_pos (by positivity) (by linarith)
      apply pos_of_mul_pos_right _ h2.le
      rw [wave_rows hs hb hp (m+1) p]
      refine sum_pos (fun g hg => ?_) (nonempty_range_iff.mpr he)
      have hgp := mem_range.mp hg
      refine mul_pos (mul_pos (by positivity) ?_) (ih g hgp (by omega))
      rw [show b = (l:ℝ)+(Fcrit a-1)/2 by unfold b μ D; ring,
        show ((m+1:ℕ):ℝ) = (l:ℝ)+2*L+1 by unfold m; push_cast; ring,
        show κ = (l:ℝ)+2*L+1+a-1 by unfold κ m; push_cast; ring]
      exact h p g hgp hp'
  have he := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+a) m) = _ at he
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at he
  have hpos : 0 < κ^m * (c l * rise μ l) := by
    rw [he]
    exact mul_pos (by positivity) (hh L le_rfl)
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by positivity)) (rise_pos hμ l).le

theorem strict_extreme {a : ℝ} (ha : 1 ≤ a) (l L : ℕ)
    (h : 5*((l:ℝ)+2*L+1) ≤ a ∨ ((l:ℝ)+2*L+1 ≤ 2*l ∧ 54*a ≤ l))
    {c : ℕ → ℝ} (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  have hl : 0 < a := by linarith
  exact strict_of_weights hl l L (fun p g hg hp => weight_extreme ha l L p g hg hp h) hc

end CriticalDimensionCheungHillmanRemmenPlanar
