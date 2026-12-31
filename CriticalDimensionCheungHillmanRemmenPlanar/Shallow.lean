module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Fixed
public import CriticalDimensionCheungHillmanRemmenPlanar.Tail

/-!
# Eliminating bounded depths from the asymptotic problem
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Filter Topology Finset

set_option maxHeartbeats 1200000 in
theorem fixed_sequence {a : ℕ → ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hn' : ∀ i, 7 ≤ n i) {t : ℝ}
    (ht : Tendsto (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t))
    (ha : ∀ i, 6 < a i) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ l L : ℕ, n i = l+2*L+1 → 3 ≤ L → L ≤ K →
      ∀ c, IsCoeffs (a i) (Fcrit (a i)) (n i) c → 0 < c l := by
  let r := fun i => (a i-1)/(n i:ℝ)
  have hni (i) : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by have := hn' i; omega)
  have hr (i) : 0 ≤ r i := div_nonneg (by linarith [ha i]) (hni i).le
  have ht' : 0 ≤ t := ge_of_tendsto ht (Eventually.of_forall hr)
  have hs : ∃ b : ℕ → ℝ, (∀ᶠ i in atTop, Fcrit (a i) ≤ 7+(n i:ℝ)*(2*b i-2) ∧
      7+(n i:ℝ)*(2*b i-2) ≤ 1+6*a i+((n i:ℝ)+3*(a i-1)^2/(n i:ℝ))) ∧
      ∀ L : ℕ, 2 ≤ L → ∀ᶠ i in atTop, ∀ l : ℕ, n i = l+2*L+1 → ∀ c,
        IsCoeffs (a i) (7+(n i:ℝ)*(2*b i-2)) (n i) c → 0 < c l := by
    by_cases h : 1/2 ≤ t ∧ t ≤ 2/3
    · let b := fun i => 3*(1+r i)^2/2
      let B := 3*(1+t)^2/2
      have hb : Tendsto b atTop (𝓝 B) := (((ht.const_add 1).pow 2).const_mul 3).div_const 2
      have hB : 3 ≤ B := by unfold B; nlinarith [h.1]
      have hB' : B ≤ 5 := by unfold B; nlinarith [h.2]
      refine ⟨b,Eventually.of_forall ?_,?_⟩
      · intro i
        have hi := hni i
        rw [show 7+(n i:ℝ)*(2*b i-2) = 1+6*a i+((n i:ℝ)+3*(a i-1)^2/(n i:ℝ))
          by unfold b r; field_simp; ring]
        exact ⟨candidate_le _ (le_trans (by decide : 3 ≤ 7) (hn' i)),le_rfl⟩
      intro L hL
      exact fixed_aux (d:=2) hn ht ha hb (by linarith)
        (fun i => by unfold b; nlinarith [hr i])
        (fun i => .inr ⟨rfl,by unfold b r; ring⟩) L (pairTerm L B)
        (by simp [pairTerm,evenTerm]) (pair_positive hL hB hB') (pair_rows hB (by unfold B; ring) _)
    let B := 1+19*t/4
    let b := fun i => 1+19*r i/4
    have hb : Tendsto b atTop (𝓝 B) := ((ht.const_mul 19).div_const 4).const_add 1
    have hB : 0 < B := by unfold B; linarith
    have hgap : 0 < 3*(1+t)^2-2*B := by
      unfold B
      rcases lt_or_ge t (1/2) with he|he
      · nlinarith [mul_pos (show 0 < 1-2*t by linarith) (show 0 < 2-3*t by linarith)]
      have hg := lt_of_not_ge (fun h' => h ⟨he,h'⟩)
      nlinarith [mul_pos (show 0 < 2*t-1 by linarith) (show 0 < 3*t-2 by linarith)]
    refine ⟨b,?_,?_⟩
    · have h' : Tendsto (fun i => 3*(1+r i)^2-2*b i) atTop (𝓝 (3*(1+t)^2-2*B)) :=
        (((ht.const_add 1).pow 2).const_mul 3).sub (hb.const_mul 2)
      filter_upwards [h'.eventually (lt_mem_nhds hgap)] with i hi
      have hpos := hni i
      constructor
      · rw [show 7+(n i:ℝ)*(2*b i-2)=(19*a i-5)/2 by unfold b r; field_simp; ring]
        exact candidate_affine (by linarith [ha i])
      have hj := mul_pos hpos hi
      change 0 < (n i:ℝ)*(3*(1+r i)^2-2*b i) at hj
      unfold r at hj
      field_simp at hj ⊢
      linarith
    intro L _
    exact fixed_aux (d:=1) hn ht ha hb hB (fun i => by unfold b; linarith [hr i])
      (fun _ => .inl rfl) L
      (fun p => ((3*(1+t)^2-2*B)/(12*B))^p/(Nat.factorial p : ℝ))
      (by norm_num) (by positivity) (ordinary_rows hB _ _)
  obtain ⟨b,hb,hp⟩ := hs
  have hu := (eventually_all_finset (Icc 2 K)).mpr (fun L hL => hp L (mem_Icc.mp hL).1)
  filter_upwards [hb,hu] with i hi hi'
  intro l L he hL hK c hc
  rw [he] at hc hi
  refine level_transfer (by linarith [ha i]) l L hL hi.1 hi.2 ?_ c hc
  intro j M hM hm hml f hf
  have hj := he.trans hM
  rw [← hj,← he] at hf
  exact hi' M (mem_Icc.mpr ⟨hm,by omega⟩) j hj f hf

/-- Uniform in the parameter for every finite set of depths starting at three. -/
theorem bounded_depth (K : ℕ) :
    ∃ N : ℕ, ∀ a : ℝ, 0 < a → ∀ l L : ℕ, 3 ≤ L → L ≤ K → N ≤ l+2*L+1 →
      ∀ c, IsCoeffs a (Fcrit a) (l+2*L+1) c → 0 < c l := by
  by_contra! h
  choose a ha l L hL hu hn c hc hz using h
  let n := fun i => l i+2*L i+1
  have h1 (i) : 6 < a i := by
    by_contra! hi
    exact (hz i).not_gt (bounded_strict _ (ha i) hi _ _ (hL i) _ (hc i))
  have h2 (i) : a i < 5*(n i:ℝ) := by
    by_contra! hi
    unfold n at hi
    push_cast at hi
    exact (hz i).not_gt (strict_extreme (by linarith [h1 i]) _ _ (Or.inl hi) (hc i))
  have h3 (i) : 7 ≤ n i := by unfold n; have := hL i; omega
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  let r := fun i => (a i-1)/(n i:ℝ)
  have hr (i) : r i ∈ Set.Icc (0:ℝ) 5 := by
    have hi : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by have := h3 i; omega)
    exact ⟨div_nonneg (by linarith [h1 i]) hi.le,(div_le_iff₀ hi).mpr (by linarith [h2 i])⟩
  obtain ⟨t,_,f,hf,ht'⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨i,hi⟩ := (fixed_sequence (a:=a ∘ f) (ht.comp hf.tendsto_atTop)
    (fun i => h3 (f i)) (t:=t) ht' (fun i => h1 (f i)) K).exists
  exact (hz (f i)).not_gt (hi _ _ rfl (hL _) (hu _) _ (hc _))


/-- Reduction of the uniform cutoff to eventual positivity in the depth,
with no dependence on the level or the positive parameter. -/
theorem depth_criterion :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) ↔
    ∃ K : ℕ, ∀ a : ℝ, 0 < a → ∀ l L : ℕ, K ≤ L →
      ∀ c, IsCoeffs a (Fcrit a) (l+2*L+1) c → 0 < c l := by
  intro uniform
  constructor
  · intro h
    obtain ⟨C,hC⟩ := h 2 (by norm_num)
    obtain ⟨N,hN⟩ := exists_nat_gt C
    refine ⟨N+3,?_⟩
    intro a ha l L hL c hc
    rcases le_total a 6 with h6|h6
    · exact bounded_strict a ha h6 l L (by omega) c hc
    have hn : C ≤ ((l+2*L+1:ℕ):ℝ) :=
      hN.le.trans (Nat.cast_le.mpr (by omega))
    exact (hC a (by linarith) _ (by omega) (hn.trans (le_max_left _ _)) c hc).1
      l (by omega) ⟨L,by omega⟩ (by omega)
  rintro ⟨K,hK⟩
  obtain ⟨N,hN⟩ := bounded_depth K
  apply uniform_iff_bounded.mpr
  refine ⟨N,?_⟩
  rintro m ⟨a,l,L,c,rfl,ha,_,_,hL,hc,hz⟩
  have h0 : 0 < a := by linarith
  by_contra! hm
  rcases le_total K L with h|h
  · exact hz.not_gt (hK a h0 l L h c hc)
  exact hz.not_gt (hN a h0 l L hL h hm.le c hc)

end CriticalDimensionCheungHillmanRemmenPlanar
