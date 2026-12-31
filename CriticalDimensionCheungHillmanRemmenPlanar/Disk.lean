module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Approximation

/-!
# Uniform semicircle comparison on shrinking disks
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Complex (exp I)

/-- A single choice of λ₁ makes the disk and its accumulated slope error small. -/
theorem disk_threshold (L : ℕ) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let r := C / Real.sqrt x
      let K := (L:ℝ) + 28*C^2
      100*(L:ℝ) ≤ x ∧ 0 < r ∧ r ≤ 1/4 ∧ x*r^2 = C^2 ∧ K*r ≤ 1/2 ∧
      Real.exp (C^2)*(2*K*r) ≤ ε := by
  let K := (L:ℝ) + 28*C^2
  let δ := min (1/4) (min (1/(2*K)) (ε/(Real.exp (C^2)*(2*K))))
  have hk : 0 < K := by unfold K; positivity
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨max (100*(L:ℝ)) ((C/δ)^2+1),by positivity,?_⟩
  intro x hx r _
  obtain ⟨hl,hu⟩ := max_le_iff.mp hx
  have hpos : 0 < x := by linarith [sq_nonneg (C/δ)]
  have hs : 0 < Real.sqrt x := by positivity
  have hδ : r ≤ δ := by
    rw [show r = C / Real.sqrt x from rfl,div_le_iff₀ hs,mul_comm,← div_le_iff₀ hp]
    nlinarith [Real.sq_sqrt hpos.le,show 0 < C/δ by positivity]
  obtain ⟨h1,h2⟩ := le_min_iff.mp hδ
  obtain ⟨h3,h4⟩ := le_min_iff.mp h2
  rw [le_div_iff₀ (by positivity)] at h3 h4
  refine ⟨hl,by unfold r; positivity,h1,?_,?_,?_⟩
  · unfold r
    rw [div_pow,Real.sq_sqrt hpos.le,mul_div_cancel₀ _ hpos.ne']
  · change K*r ≤ _
    linarith
  · change Real.exp (C^2)*(2*K*r) ≤ _
    linarith

theorem wave_disk {L n : ℕ} {x C r ε : ℝ} (hL : 2 ≤ L) (hx : 100*(L:ℝ) ≤ x)
    (hn : Minimizer x n) (hr : 0 < r) (hu : r ≤ 1/4) (he : x*r^2 = C^2)
    (hk : ((L:ℝ)+28*C^2)*r ≤ 1/2)
    (he' : Real.exp (C^2)*(2*((L:ℝ)+28*C^2)*r) ≤ ε)
    (R : ℝ) (hR : 0 < R) (hRu : R ≤ r) :
    let H := waveH x (Fcrit x) n (n-1-2*L)
    ContinuousOn H (Metric.closedBall 0 R) ∧
    ∃ ρ ∈ Set.Icc 0 (C^2), ∀ t : ℝ, ‖exp (ρ*exp (t*I)^2)-H (R*exp (t*I))‖ ≤ ε := by
  intro H
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < x := by linarith
  obtain ⟨B,W,hb,hb',_,hd⟩ := wave_control hL hx hn
  have hb0 : 0 ≤ B := by linarith
  have hb1 : B*r^2/2 ≤ C^2 := by linarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg r)]
  have happrox := exp_estimate (H:=H) (W:=W) (wave_origin _ _ _ _) hr
    (by positivity) hb0 hk (by
      intro v hv
      obtain ⟨_,h1,h2⟩ := hd v (hv.trans hu)
      refine ⟨h1,h2.trans ?_⟩
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hp.le])
  refine ⟨?_,B*R^2/2,⟨by positivity,?_⟩,?_⟩
  · intro v hv
    have hv' : ‖v‖ ≤ R := by simpa using Metric.mem_closedBall.mp hv
    exact (hd v (hv'.trans (hRu.trans hu))).2.1.continuousAt.continuousWithinAt
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hRu 2) hb0]
  intro t
  have ht : ‖(R:ℂ)*exp (t*I)‖ ≤ r := by simpa [abs_of_pos hR] using hRu
  rw [show ((B*R^2/2:ℝ):ℂ)*exp (t*I)^2 = B*((R:ℂ)*exp (t*I))^2/2 by push_cast;ring]
  exact (happrox _ ht).trans ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb1)
    (by positivity)).trans he')

end CriticalDimensionCheungHillmanRemmenPlanar
