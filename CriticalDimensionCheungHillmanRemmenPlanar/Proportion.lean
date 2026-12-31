module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Interior
public import CriticalDimensionCheungHillmanRemmenPlanar.RealPhase
public import CriticalDimensionCheungHillmanRemmenPlanar.Sign

/-!
# Uniform positivity for a fixed proportion of the top spins and a saddle for the remaining limits
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Real Filter Topology

theorem confined_ratio {n l L a : ℝ} (hn : 0 < n) (he : n=l+2*L+1) (hL : 3 ≤ L)
    (ht : 0 ≤ a-1) (hu : a-1 ≤ 5*n) (hp : L*10^24 ≤ n)
    (hw : (l-√3*(a-1))^2 < 30*L*(a-1)) :
    0.57734 ≤ (a-1)/n ∧ (a-1)/n ≤ 0.57736 := by
  have h1 : (l-√3*(a-1))^2 ≤ (n/10^6)^2 := by
    linarith only [hw,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ L),
      mul_le_mul_of_nonneg_right hp hn.le,sq_nonneg n]
  have h2 : |l-√3*(a-1)| ≤ n/10^6 := by
    rw [← abs_of_pos (by positivity : 0 < n/10^6)]
    exact sq_le_sq.mp h1
  obtain ⟨hm,hp'⟩ := abs_le.mp h2
  have hr : 1.73205 ≤ √3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hr' : √3 ≤ 1.73206 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hr ht,mul_le_mul_of_nonneg_right hr' ht]

theorem proportional_depth {a : ℝ} (ha : 0 < a) (l L : ℕ) (hL : 3 ≤ L)
    (h : (L:ℝ)*10^24 ≤ ((l+2*L+1:ℕ):ℝ))
    {c : ℕ → ℝ} (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  rcases le_or_gt a 6 with h6|h6
  · exact bounded_strict a ha h6 l L hL c hc
  let n := ((l+2*L+1:ℕ):ℝ)
  have hn : 0 < n := by unfold n; positivity
  have he : n = l+2*L+1 := by unfold n; push_cast; ring
  by_cases hu : a-1 ≤ 5*n
  · rcases lt_or_ge (((l:ℝ)-√3*(a-1))^2) (30*L*(a-1)) with hw|hw
    · exact small_depth_strict h6 l L hL ⟨h,confined_ratio hn he (by exact_mod_cast hL)
        (by linarith) hu h hw⟩ hc
    exact strict_window h6 l L hw hc
  exact strict_extreme (by linarith) l L (Or.inl (by linarith)) hc

theorem taylor_obstruction :
    let uniform := fun lam₀ C : ℝ =>
      ∀ lam : ℝ, lam₀ ≤ lam → ∀ n : ℕ, 1 ≤ n → C ≤ max (n : ℝ) lam →
        ∀ c : ℕ → ℝ, IsCoeffs lam (Fcrit lam) n c →
          (∀ l : ℕ, l < n → Even (n - 1 - l) → l + 3 ≠ n → 0 < c l) ∧
          (3 ≤ n → 0 ≤ c (n - 3) ∧ (c (n - 3) = 0 ↔ Minimizer lam n))
    ¬ (∀ lam₀ : ℝ, 1 < lam₀ → ∃ C : ℝ, uniform lam₀ C) →
    ∃ (a : ℕ → ℝ) (l L n : ℕ → ℕ) (t v : ℝ),
      (∀ i, n i = l i+2*L i+1 ∧ 6 < a i ∧ 3 ≤ L i ∧
        (n i:ℝ) < (L i:ℝ)*10^24 ∧
        (iteratedDeriv (L i) (waveH (a i) (Fcrit (a i)) (n i) (l i)) 0 /
          (Nat.factorial (L i) : ℂ)).re ≤ 0) ∧
      Tendsto L atTop atTop ∧ Tendsto n atTop atTop ∧
      Tendsto (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun i => (L i:ℝ)/(n i:ℝ)) atTop (𝓝 v) ∧
      0 < t ∧ t ≤ 5 ∧ v ≤ 1/2 ∧ (1-2*v-√3*t)^2 ≤ 30*v*t ∧ 0 < v ∧
      let B := 1-2*v+(3+√3)*t
      ∃ x : ℝ, 0 < x ∧ √(B^2+(1+t)^2*x^2) = x*cosh x/sinh x+(3+√3)*t ∧
        0 < deriv (fun r : ℝ => √(B^2+(1+t)^2*r^2)-r*cosh r/sinh r-(3+√3)*t) x := by
  intro uniform h
  obtain ⟨a,l,L,n,t,v,hc,hL,hn,ht,hv,ht0,ht5,hv5,hw,hv0⟩ := interior_obstruction h
  refine ⟨a,l,L,n,t,v,?_,hL,hn,ht,hv,ht0,ht5,hv5,hw,hv0,?_⟩
  · intro i
    obtain ⟨he,ha,h3,c,hc',hz⟩ := hc i
    have ha' : 0 < a i := by linarith
    refine ⟨he,ha,h3,?_,?_⟩
    · by_contra! h'
      rw [he] at hc' h'
      exact hz.not_gt (proportional_depth ha' _ _ h3 h' hc')
    obtain ⟨k,hk,hk'⟩ := (planar_taylor_sign _ _ _ _ _ _ ha' (candidate_gt_three ha') he hc').2
    apply_fun Complex.re at hk'
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hk'
    exact nonpos_of_mul_nonpos_right (hk' ▸ hz) hk
  intro B
  have hb : 0 ≤ B := add_nonneg (by linarith) (by positivity)
  obtain ⟨x,hx,he⟩ := real_saddle ht0 hb (by unfold B; linarith)
  exact ⟨x,hx,he,positive_saddle_slope ht0.le hx he⟩

end CriticalDimensionCheungHillmanRemmenPlanar
