module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Exit

/-!
# First-exit formula for three rows
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

theorem step_factor (j : ℕ) :
    let Z := fun r : ℕ => (2:ℝ)^(2*(r+1)-1) / (Nat.factorial (2*(r+1)) : ℝ)
    Z j = ((j:ℝ)+2)*(2*j+3)/2*Z (j+1) := by
  dsimp only
  rw [show 2*(j+1+1)-1 = (2*(j+1)-1)+1+1 by omega, pow_succ (2:ℝ),pow_succ (2:ℝ),
    show 2*(j+1+1) = 2*(j+1)+1+1 by omega,Nat.factorial_succ,
    Nat.factorial_succ (2*(j+1))]
  push_cast
  field_simp
  ring

theorem three_rows (M : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (hD : ∀ u < 3, 0 < D u)
    (R : ℕ) (hR : 3 ≤ R)
    (C : ℕ → ℕ → ℝ)
    (hc : ∀ u < 3, ∀ h, u < h → h ≤ R →
      C u h = (2:ℝ)^(2*((h-u)+1)-1) / (Nat.factorial (2*((h-u)+1)) : ℝ) * M u h / D u) :
    let G := ((R:ℝ)+1)*(2*R+1)
    0 < 180*M 0 R*D 1*D 2+30*G*M 0 1*M 1 R*D 2+
      G*R*(2*R-1)*M 2 R*(2*M 0 2*D 1+5*M 0 1*M 1 2) →
      0 < C 0 R + C 0 1*C 1 R+(C 0 2+C 0 1*C 1 2)*C 2 R := by
  intro G hp
  let Z := fun r : ℕ => (2:ℝ)^(2*(r+1)-1) / (Nat.factorial (2*(r+1)) : ℝ)
  have hz : 0 < Z R := by unfold Z; positivity
  have h1 : Z (R-1) = G/2*Z R := by
    have h := step_factor (R-1)
    change Z (R-1) = _ / 2 * Z (R-1+1) at h
    rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega)] at h
    unfold G
    push_cast at h
    rw [h]; ring
  have h2 : Z (R-2) = R*(2*(R:ℝ)-1)/2*Z (R-1) := by
    have h := step_factor (R-2)
    change Z (R-2) = _ / 2 * Z (R-2+1) at h
    rw [show R-2+1 = R-1 by omega,Nat.cast_sub (by omega)] at h
    push_cast at h
    rw [h]; ring
  have h01 : C 0 1 = 1/3*M 0 1/D 0 := by rw [hc 0 (by decide) 1 (by decide) (by omega)]; norm_num
  have h12 : C 1 2 = 1/3*M 1 2/D 1 := by rw [hc 1 (by decide) 2 (by decide) (by omega)]; norm_num
  have h02 : C 0 2 = 2/45*M 0 2/D 0 := by rw [hc 0 (by decide) 2 (by decide) (by omega)]; norm_num
  have hd₀ := hD 0 (by decide)
  have hd₁ := hD 1 (by decide)
  have hd₂ := hD 2 (by decide)
  have hcr (u : ℕ) (hu : u < 3) : C u R = Z (R-u)*M u R/D u :=
    hc u hu R (by omega) le_rfl
  rw [h01,h12,h02,hcr 0 (by decide),hcr 1 (by decide),hcr 2 (by decide),h2,h1,Nat.sub_zero]
  convert div_pos (mul_pos hz hp) (show 0 < 180*D 0*D 1*D 2 by positivity) using 1
  field_simp
  ring

end CriticalDimensionCheungHillmanRemmenPlanar
