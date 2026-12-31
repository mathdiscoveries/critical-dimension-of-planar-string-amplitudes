module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Thin
public import CriticalDimensionCheungHillmanRemmenPlanar.Limits
public import CriticalDimensionCheungHillmanRemmenPlanar.Error

/-!
# Reduction to a strictly positive limiting depth fraction
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Filter Topology PowerSeries

theorem small_depth_strict {a : ℝ} (ha : 6 < a) (l L : ℕ) (hL : 3 ≤ L)
    (h : let n := ((l+2*L+1:ℕ):ℝ)
         (L:ℝ)*10^24 ≤ n ∧ 0.57734 ≤ (a-1)/n ∧ (a-1)/n ≤ 0.57736)
    {c : ℕ → ℝ} (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  have hl : 0 < a := by linarith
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
  let n := ((m+1:ℕ):ℝ)
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨hdp,ht,ht'⟩ := h
  have hlo : 0.57734*n ≤ a-1 := (le_div_iff₀ hn).mp ht
  have hhi : a-1 ≤ 0.57736*n := (div_le_iff₀ hn).mp ht'
  have hl3 : (3:ℝ) ≤ L := by exact_mod_cast hL
  have heq : n = l+2*L+1 := by unfold n m; push_cast; ring
  have hdp' : (L:ℝ)*10^24 ≤ n := hdp
  have hb1 : 3.73*n ≤ b := by
    have hε := (planar_error_bounds a (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])).1
    have ht3 : 1.732 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
    unfold epsilon at hε
    unfold b μ D
    linarith only [hε,heq,mul_le_mul_of_nonneg_right ht3 (by linarith : 0 ≤ a-1),
      hlo,hl3,hdp']
  have hb2 : b+2 ≤ 3.74*n := by
    have hu : Fcrit a ≤ 1+6*a+(n+3*(a-1)^2/n) :=
      candidate_le _ (by unfold m; omega : 3 ≤ m+1)
    have hs' : 3*(a-1)^2/n ≤ 1.001*n := by
      rw [div_le_iff₀ hn]
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ a-1) hhi 2]
    unfold b μ D
    linarith only [hu,hs',heq,hhi,hl3,hdp']
  have hκ : κ = n-1+a := by unfold κ n; push_cast; ring
  have hbb : b = (l:ℝ)+(Fcrit a-1)/2 := by unfold b μ D; ring
  have hh : 0 < coeff L (P*S⁻¹^(m+1)) := by
    apply thin_positive hs hp (by omega) hn hdp' hb1 hb2 hk
    · change κ ≤ 1.578*n
      linarith
    rw [hκ,hbb]
    exact (first_lower hl l L (by omega)).2
  have he := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+a) m) = _ at he
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at he
  have hpos : 0 < κ^m * (c l * rise μ l) := by
    rw [he]
    exact mul_pos (by positivity) hh
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos (by positivity)) (rise_pos hμ l).le

theorem interior_obstruction :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    ¬ (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) →
    ∃ (a : ℕ → ℝ) (l L n : ℕ → ℕ) (t v : ℝ),
      (∀ i, n i = l i+2*L i+1 ∧ 6 < a i ∧ 3 ≤ L i ∧
        ∃ c, IsCoeffs (a i) (Fcrit (a i)) (n i) c ∧ c (l i) ≤ 0) ∧
      Tendsto L atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun i => (L i:ℝ)/(n i:ℝ)) atTop (𝓝 v) ∧
      0 < t ∧ t ≤ 5 ∧ v ≤ 1/2 ∧ (1-2*v-Real.sqrt 3*t)^2 ≤ 30*v*t ∧
      0 < v := by
  intro uniform h
  obtain ⟨a,l,L,n,t,v,hc,hL,hn,ht,hv,ht0,ht5,hv5,hw,hr⟩ := obstruction h
  refine ⟨a,l,L,n,t,v,hc,hL,hn,ht,hv,ht0,ht5,hv5,hw,?_⟩
  rcases hr with hpos|⟨rfl,he⟩
  · exact hpos
  have ht2 : 3*t^2 = 1 := by
    rw [← Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),← mul_pow,he,one_pow]
  have htlo : 0.57734 < t := by nlinarith
  have hthi : t < 0.57736 := by nlinarith
  obtain ⟨i,hi,hj,hk⟩ := ((ht.eventually (lt_mem_nhds htlo)).and
    ((ht.eventually (gt_mem_nhds hthi)).and
      (hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10^24))))).exists
  obtain ⟨heq,ha,h3,c,hec,hneg⟩ := hc i
  have hni : 0 < (n i:ℝ) := by rw [heq]; positivity
  have hh := (div_lt_iff₀ hni).mp hk
  rw [heq] at hec hi hj hh
  exact False.elim (hneg.not_gt (small_depth_strict ha _ _ h3 ⟨by linarith,le_of_lt hi,le_of_lt hj⟩ hec))

end CriticalDimensionCheungHillmanRemmenPlanar
