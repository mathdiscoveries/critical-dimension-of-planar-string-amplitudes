module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Disk
public import CriticalDimensionCheungHillmanRemmenPlanar.Stationary

/-!
# Semicircle obstruction including the least positive saddle radius
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Complex (exp I)

theorem saddle_disk {L n : ℕ} {x C r : ℝ} (hL : 2 ≤ L) (hx : 100*(L:ℝ) ≤ x)
    (hn : Minimizer x n) (hr : 0 < r) (hu : r ≤ 1/4) (he : x*r^2 = C^2)
    (hk : ((L:ℝ)+28*C^2)*r ≤ 1/2) (hc : 10000*((L:ℝ)+1) ≤ C^2) :
    ∃ R : ℝ, IsLeast {y : ℝ | 0 < y ∧
      HasDerivAt (fun v : ℂ => waveH x (Fcrit x) n (n-1-2*L) v / v^L) 0 (y:ℂ)} R ∧ R ≤ r := by
  obtain ⟨B,W,hb,_,hw,hd⟩ := wave_control hL hx hn
  refine first_stationary (W:=W) hL hr (wave_origin _ _ _ _) hw ?_ ?_
  · intro y hy
    have h1 : ‖(y:ℂ)‖ ≤ 1/4 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
      exact hy.2.trans hu
    exact ⟨(hd y h1).1,(hd y h1).2.1⟩
  have hr' : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hr]
  have h1 := (hd r (hr'.trans_le hu)).2.2
  rw [hr',norm_sub_rev] at h1
  have h2 := (Complex.re_le_norm _).trans h1
  rw [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re] at h2
  rw [show 28*x*r^2 = 28*C^2 by rw [← he];ring] at h2
  linarith [mul_le_mul_of_nonneg_right h2 hr.le,mul_le_mul_of_nonneg_right hb (sq_nonneg r)]

/-- Proposition 12 (Semicircle comparison). For every fixed depth at least two, the semicircle
inequality holds for every radius in the indicated range for all sufficiently
large λ. A suitable range includes the least positive stationary point of H(v)/vᴸ. -/
theorem planar_circle_estimate (L : ℕ) (hL : 2 ≤ L) :
    let H := fun (lam : ℝ) (n : ℕ) => waveH lam (Fcrit lam) n (n - 1 - 2 * L)
    (∀ C₀ : ℝ, 0 < C₀ → ∃ lam₁ : ℝ, 0 < lam₁ ∧
      ∀ lam : ℝ, lam₁ ≤ lam → ∀ n : ℕ, Minimizer lam n →
        2 * L + 1 ≤ n ∧ ∀ R : ℝ, 0 < R → R ≤ C₀ / Real.sqrt lam →
          ContinuousOn (H lam n) (Metric.closedBall 0 R) ∧ CircleFails (H lam n) L R) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∃ lam₁ : ℝ, 0 < lam₁ ∧
      ∀ lam : ℝ, lam₁ ≤ lam → ∀ n : ℕ, Minimizer lam n →
        2 * L + 1 ≤ n ∧ ∃ R : ℝ,
          IsLeast {r : ℝ | 0 < r ∧
            HasDerivAt (fun v : ℂ => H lam n v / v^L) 0 (r : ℂ)} R ∧
          R ≤ C₀ / Real.sqrt lam ∧ CircleFails (H lam n) L R) := by
  intro H
  have entire (C : ℝ) (hc : 0 < C) :
      ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, Minimizer x n →
        2*L+1 ≤ n ∧ (∀ R : ℝ, 0 < R → R ≤ C / Real.sqrt x →
          ContinuousOn (H x n) (Metric.closedBall 0 R) ∧ CircleFails (H x n) L R) ∧
        (10000*((L:ℝ)+1) ≤ C^2 → ∃ R : ℝ, IsLeast {r : ℝ | 0 < r ∧
          HasDerivAt (fun v : ℂ => H x n v / v^L) 0 (r:ℂ)} R ∧ R ≤ C / Real.sqrt x) := by
    obtain ⟨ε,he,hs⟩ := uniform_circle hL C
    obtain ⟨x₀,hx₀,ha⟩ := disk_threshold L hc he
    refine ⟨x₀,hx₀,?_⟩
    intro x hx n hn
    obtain ⟨hx',hr,hu,he',hk,he''⟩ := ha x hx
    have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
    refine ⟨minimizing_level_large hn L (by linarith),?_,saddle_disk hL hx' hn hr hu he' hk⟩
    intro R hR hRu
    obtain ⟨hd,ρ,hρ,ht⟩ := wave_disk hL hx' hn hr hu he' hk he'' R hR hRu
    refine ⟨hd,hs ρ hρ (H x n) R ?_ ht⟩
    apply hd.comp_continuous (f:=fun t : ℝ => (R:ℂ)*exp (t*I)) (by fun_prop)
    intro t
    simp [abs_of_pos hR]
  constructor
  · intro C hc
    obtain ⟨x₀,hx₀,ha⟩ := entire C hc
    exact ⟨x₀,hx₀,fun x hx n hn => ⟨(ha x hx n hn).1,(ha x hx n hn).2.1⟩⟩
  · let C := 10000*((L:ℝ)+1)
    have hc : 0 < C := by unfold C; positivity
    obtain ⟨x₀,hx₀,ha⟩ := entire C hc
    refine ⟨C,hc,x₀,hx₀,?_⟩
    intro x hx n hn
    obtain ⟨hl,hd,hr⟩ := ha x hx n hn
    obtain ⟨R,hR,hRu⟩ := hr (by unfold C; nlinarith [Nat.cast_nonneg (α:=ℝ) L])
    exact ⟨hl,R,hR,hRu,(hd R hR.1.1 hRu).2⟩

end CriticalDimensionCheungHillmanRemmenPlanar
