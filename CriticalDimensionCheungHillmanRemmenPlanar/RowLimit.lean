module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.RowTransfer

/-!
# Passing row certificates from limiting ratios to large levels
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Filter Topology Real

theorem dimension_limit {a : ℕ → ℝ} {n : ℕ → ℕ} {t : ℝ}
    (ha : ∀ i, 6 < a i) (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun i => (Fcrit (a i)-1)/(2*n i)) atTop (𝓝 ((3+√3)*t)) := by
  have hr : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have hu := (ht.const_mul (3+√3)).add (hr.const_mul 4)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht.const_mul _) hu ?_ ?_
  all_goals
    intro i
    have h := ha i
    obtain ⟨he,hf,_,_⟩ := planar_error_bounds (a i)
      (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])
    have hs := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hx := sq_sqrt (by positivity : 0 ≤ 1+12*(a i-1)^2)
    have hh : epsilon (a i) ≤ 1 := by
      apply hf.trans
      rw [sub_le_iff_le_add]
      apply le_of_sq_le_sq _ (by have : 0 < a i-1 := (by linarith); positivity)
      rw [hx]
      nlinarith [congrArg (· * (a i-1)^2) hs,
        mul_nonneg (sqrt_nonneg 3) (by linarith : 0 ≤ a i-1)]
    unfold epsilon at he hh
    dsimp
    rw [div_mul_eq_div_div,div_eq_mul_inv _ (n i:ℝ),div_eq_mul_inv _ (n i:ℝ)]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (n i:ℝ)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (n i:ℝ)⁻¹ by positivity),
      show 0 ≤ (n i:ℝ)⁻¹ by positivity]

/-- A single tilt works throughout each limiting row interval.
The degree and multiplier may depend on the row. -/
def rowCover : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 5 → ∀ d : ℝ, 0 ≤ d → d < 1 →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ q : ℝ, 0 ≤ q → q+d ≤ 1 →
      ∃ k P, rowChecks a t ((3+√3)*t) d q 0 k P

theorem uniform_of_cover (cover : rowCover) :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    ∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C := by
  intro uniform
  by_contra h
  obtain ⟨a,l,L,n,t,v,hc,_,hn,ht,hv,ht0,ht5,hv5,_,hv0⟩ := interior_obstruction h
  have hr : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have he (i : ℕ) : (n i:ℝ)=(l i:ℝ)+2*L i+1 := by rw [(hc i).1]; push_cast; ring
  have hn' (i : ℕ) : 0 < (n i:ℝ) := by rw [he]; positivity
  have hd : Tendsto (fun i => (l i:ℝ)/n i) atTop (𝓝 (1-2*v)) := by
    have hu := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hv.const_mul 2)).sub hr
    rw [sub_zero] at hu
    refine hu.congr fun i => ?_
    have := hn' i
    field_simp
    linarith [he i]
  have hD := dimension_limit (fun i => (hc i).2.1) hn ht
  have h₁ := (hr.const_mul 5).eventually_lt hD (by rw [mul_zero]; positivity)
  have h₂ := hD.eventually_lt (ht.const_mul 5) (by
    apply mul_lt_mul_of_pos_right _ ht0
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])
  obtain ⟨b,hb,hb'⟩ := cover t ht0 ht5 (1-2*v) (by linarith) (by linarith)
  have bad (i : ℕ) : ∃ q : ℝ, q ∈ Set.Icc (0:ℝ) 1 ∧ q+l i/(n i:ℝ) ≤ 1 ∧
      (5*(n i:ℝ)⁻¹ < (Fcrit (a i)-1)/(2*n i) →
       (Fcrit (a i)-1)/(2*n i) < 5*((a i-1)/n i) →
       ¬ ∃ k P, rowChecks b ((a i-1)/n i) ((Fcrit (a i)-1)/(2*n i))
         (l i/n i) q (n i:ℝ)⁻¹ k P) := by
    by_contra! hu
    obtain ⟨he',h6,_,c,hc',hz⟩ := hc i
    have hh : (l i:ℝ)/n i ≤ 1 := by
      rw [div_le_iff₀ (hn' i)]
      linarith [he i,Nat.cast_nonneg (α:=ℝ) (L i)]
    obtain ⟨h₃,h₄,_⟩ := hu 0 (by simp) (by simpa)
    apply hz.not_gt
    refine tested_spin hb h6 he' h₄.le h₃.le ?_ hc'
    intro p _ hp
    have hp' : (p:ℝ) ≤ L i := by exact_mod_cast hp
    have hq : 2*((L i:ℝ)-p)/n i+l i/(n i:ℝ) ≤ 1 := by
      rw [← add_div,div_le_iff₀ (hn' i)]
      linarith [he i,Nat.cast_nonneg (α:=ℝ) p]
    exact (hu _ ⟨div_nonneg (by linarith) (hn' i).le,
      by linarith [show 0 ≤ (l i:ℝ)/n i by positivity]⟩ hq).2.2
  choose q hq hq' hf using bad
  obtain ⟨Q,hQ,f,hf',hQ'⟩ := isCompact_Icc.tendsto_subseq hq
  have hd' := hd.comp hf'.tendsto_atTop
  obtain ⟨k,P,hP⟩ := hb' Q hQ.1 (le_of_tendsto (hQ'.add hd')
    (Eventually.of_forall fun i => hq' (f i)))
  have hm := checks_stable hP (ht.comp hf'.tendsto_atTop) (hD.comp hf'.tendsto_atTop)
    hd' hQ' (hr.comp hf'.tendsto_atTop)
  obtain ⟨i,hi,hi',hi''⟩ := (hm.and ((hf'.tendsto_atTop.eventually h₁).and
    (hf'.tendsto_atTop.eventually h₂))).exists
  exact hf _ hi' hi'' ⟨k,P,hi⟩

end CriticalDimensionCheungHillmanRemmenPlanar
