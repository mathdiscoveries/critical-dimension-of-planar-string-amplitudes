module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.SmallRatio

/-!
# Limiting ratios for an obstruction to the uniform cutoff
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Filter Topology

/-- Normalize the spin estimate before passing to the limit. -/
theorem limit_window {a : ℕ → ℝ} {l L n : ℕ → ℕ} {t v : ℝ}
    (he : ∀ i, n i = l i+2*L i+1)
    (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t))
    (hv : Tendsto (fun i => (L i:ℝ)/(n i:ℝ)) atTop (𝓝 v))
    (hw : ∀ i, ((l i:ℝ)-Real.sqrt 3*(a i-1))^2 < 30*L i*(a i-1)) :
    (1-2*v-Real.sqrt 3*t)^2 ≤ 30*v*t := by
  have hx : Tendsto (fun i => (n i:ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have h : Tendsto (fun i => (1-2*((L i:ℝ)/n i)-(n i:ℝ)⁻¹-
      Real.sqrt 3*((a i-1)/n i))^2) atTop (𝓝 ((1-2*v-0-Real.sqrt 3*t)^2)) :=
    (((tendsto_const_nhds.sub (hv.const_mul 2)).sub hx).sub (ht.const_mul _)).pow _
  rw [sub_zero] at h
  refine le_of_tendsto_of_tendsto h ((hv.const_mul 30).mul ht) (Eventually.of_forall ?_)
  intro i
  have h0 : 0 < (n i:ℝ) := by rw [he]; positivity
  have h1 : (n i:ℝ) = l i+2*L i+1 := by rw [he]; push_cast; ring
  dsimp only
  rw [show 1-2*((L i:ℝ)/n i)-(n i:ℝ)⁻¹-Real.sqrt 3*((a i-1)/n i) =
    ((l i:ℝ)-Real.sqrt 3*(a i-1))/n i by field_simp; linarith]
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right (hw i).le (sq_nonneg (n i:ℝ)))
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
/-- The remaining possibilities are the critical small-depth ratio and
a strictly positive depth to level ratio. -/
theorem obstruction :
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
      (0 < v ∨ v = 0 ∧ Real.sqrt 3*t = 1) := by
  intro uniform h
  have hbad := mt depth_criterion.mpr h
  push Not at hbad
  choose a ha l L hL c hc hz using (fun i : ℕ => hbad (i+3))
  let n := fun i => l i+2*L i+1
  have h3 (i) : 3 ≤ L i := by have := hL i; omega
  have h6 (i) : 6 < a i := by
    by_contra! hi
    exact (hz i).not_gt (bounded_strict _ (ha i) hi _ _ (h3 i) _ (hc i))
  have hw (i) : ((l i:ℝ)-Real.sqrt 3*(a i-1))^2 < 30*L i*(a i-1) := by
    by_contra! hi
    exact (hz i).not_gt (strict_window (h6 i) _ _ hi (hc i))
  have hn (i) : 0 < (n i:ℝ) := by unfold n; positivity
  have hn' : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => by change i ≤ n i; unfold n; have := hL i; omega) tendsto_id
  have hL' : Tendsto L atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => by change i ≤ L i; have := hL i; omega) tendsto_id
  obtain ⟨δ,hδ,hd⟩ := small_ratio
  let x := fun i => ((a i-1)/(n i:ℝ), (L i:ℝ)/(n i:ℝ))
  have hx (i) : x i ∈ Set.Icc δ 5 ×ˢ Set.Icc (0:ℝ) (1/2) := by
    refine ⟨⟨(le_div_iff₀ (hn i)).mpr ?_,(div_le_iff₀ (hn i)).mpr ?_⟩,
      div_nonneg (by positivity) (hn i).le,(div_le_iff₀ (hn i)).mpr ?_⟩
    · by_contra! hi
      unfold n at hi
      push_cast at hi
      exact (hz i).not_gt (hd _ (h6 i) _ _ hi.le _ (hc i))
    · by_contra! hi
      unfold n at hi
      push_cast at hi
      exact (hz i).not_gt (strict_extreme (by linarith [h6 i]) _ _ (Or.inl (by linarith)) (hc i))
    unfold n
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (l i)]
  obtain ⟨⟨t,v⟩,⟨⟨ht,ht'⟩,hv,hv'⟩,f,hf,hx'⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hx
  have hnf := hn'.comp hf.tendsto_atTop
  have hb := limit_window (a:=a ∘ f) (l:=l ∘ f) (L:=L ∘ f) (n:=n ∘ f) (t:=t) (v:=v)
    (fun _ => rfl) hnf (continuous_fst.continuousAt.tendsto.comp hx') (continuous_snd.continuousAt.tendsto.comp hx') (fun i => hw (f i))
  refine ⟨a ∘ f,l ∘ f,L ∘ f,n ∘ f,t,v,fun i =>
    ⟨rfl,h6 _,h3 _,c (f i),hc _,hz _⟩,hL'.comp hf.tendsto_atTop,hnf,(continuous_fst.continuousAt.tendsto.comp hx'),(continuous_snd.continuousAt.tendsto.comp hx'),
    hδ.trans_le ht,ht',hv',hb,?_⟩
  rcases hv.eq_or_lt with he|hpos
  · refine Or.inr ⟨he.symm,?_⟩
    have he' : v = 0 := he.symm
    rw [he'] at hb
    nlinarith
  exact Or.inl hpos

end CriticalDimensionCheungHillmanRemmenPlanar
