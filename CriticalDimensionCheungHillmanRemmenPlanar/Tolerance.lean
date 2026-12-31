module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Stability
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A common tolerance for a compact family of limiting exponentials
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Complex (exp I)

theorem uniform_circle {L : ℕ} (hL : 2 ≤ L) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Set.Icc 0 (C^2), ∀ (G : ℂ → ℂ) (R : ℝ),
      Continuous (fun t : ℝ => G (R*exp (t*I))) →
      (∀ t : ℝ, ‖exp (ρ*exp (t*I)^2)-G (R*exp (t*I))‖ ≤ ε) → CircleFails G L R := by
  let p := fun s : Set ℝ => ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ s, ∀ (G : ℂ → ℂ) (R : ℝ),
      Continuous (fun t : ℝ => G (R*exp (t*I))) →
      (∀ t : ℝ, ‖exp (ρ*exp (t*I)^2)-G (R*exp (t*I))‖ ≤ ε) → CircleFails G L R
  apply isCompact_Icc.induction_on (p:=p)
  · exact ⟨1,one_pos,fun _ h => (Set.notMem_empty _ h).elim⟩
  · rintro s t h ⟨ε,he,ha⟩
    exact ⟨ε,he,fun _ hx => ha _ (h hx)⟩
  · rintro s t ⟨ε,he,ha⟩ ⟨δ,hd,hb⟩
    refine ⟨min ε δ,lt_min he hd,?_⟩
    rintro ρ (hs|ht) G R hg hu
    · exact ha ρ hs G R hg (fun t => (hu t).trans (min_le_left _ _))
    exact hb ρ ht G R hg (fun t => (hu t).trans (min_le_right _ _))
  intro x hx
  obtain ⟨ε,he,ha⟩ := circle_stability (by fun_prop) (circle_limit x hL)
  have hc := (isCompact_closedBall (0:ℂ) (C^2)).uniformContinuousOn_of_continuous
    Complex.continuous_exp.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/2) (by positivity)
  refine ⟨Set.Icc 0 (C^2) ∩ Metric.ball x δ,
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hd),ε/2,by positivity,?_⟩
  rintro ρ ⟨hr,hρ⟩ G R hg hu
  apply ha G R hg
  intro t
  simp only [Complex.ofReal_one,one_mul]
  have hmem (y : ℝ) (hy : y ∈ Set.Icc 0 (C^2)) :
      (y:ℂ)*exp (t*I)^2 ∈ Metric.closedBall (0:ℂ) (C^2) := by
    simpa [norm_mul,norm_pow,abs_of_nonneg hy.1] using hy.2
  have hd' : dist ((x:ℂ)*exp (t*I)^2) (ρ*exp (t*I)^2) < δ := by
    rw [dist_eq_norm,← sub_mul,norm_mul,norm_pow,← Complex.ofReal_sub,Complex.norm_real]
    simpa [Real.dist_eq, abs_sub_comm] using Metric.mem_ball.mp hρ
  have he' := hδ _ (hmem _ hx) _ (hmem _ hr) hd'
  rw [dist_eq_norm] at he'
  rw [← dist_eq_norm]
  refine (dist_triangle _ (exp (ρ*exp (t*I)^2)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  linarith [hu t]

end CriticalDimensionCheungHillmanRemmenPlanar
