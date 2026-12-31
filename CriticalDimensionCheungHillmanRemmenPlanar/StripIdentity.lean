module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Strip

/-!
# Removing the scale factors from the three-row test
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Packing

theorem strip_positive {a x R L : ℝ} (ha : 0 < a) (hu : a ≤ 3/2)
    (hx : 0 ≤ x) (hr : 3 ≤ R) (hl : R ≤ L) :
    let c := x+2*L+1
    let b := x+(a+2)^2/2
    let D := fun u : ℝ => 4*(L-u)*(L-u+b-1)
    let M := fun u h : ℝ => recWeight c b (c+a-1) (L-h) (h-u+1)
    let G := (R+1)*(2*R+1)
    0 < 180*M 0 R*D 1*D 2+30*G*M 0 1*M 1 R*D 2+
      G*R*(2*R-1)*M 2 R*(2*M 0 2*D 1+5*M 0 1*M 1 2) := by
  intro c b D M G
  obtain ⟨U,hU,hp⟩ : ∃ U : ℝ, 0 < U ∧ 0 < strip x U (a*U) (L-R) (R-3) := by
    rcases hu.eq_or_lt with h|h
    · refine ⟨2,by norm_num,?_⟩
      rw [show a*2 = 3 by linarith]
      exact (strip_sign hx (le_refl (0:ℝ)) (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)).2
    let y := 2*a/(3-2*a)
    have hd : 0 < 3-2*a := by linarith
    have hy : 0 ≤ y := by unfold y; positivity
    refine ⟨2*(1+y),by positivity,?_⟩
    rw [show a*(2*(1+y)) = 3*y by have e : y*(3-2*a) = 2*a := div_mul_cancel₀ _ hd.ne'; linarith]
    exact (strip_sign hx hy (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)).1
  let V := U*U
  let B := 2*x*V+(a*U+2*U)*(a*U+2*U)
  let K := (c-1)*U+a*U
  have hd : (fun u => 4*(L-u)*(2*(L-u-1)*V+B)) = fun u => 2*V*D u := by
    funext u
    unfold D B V b
    ring
  have hm : (fun u h : ℝ =>
      let g := L-h
      let r := h-u+1
      (K*K-c*c*V)*r*(2*r-1)+2*c*((2*c+1)*V-B)*r+2*c*(B-(c+2)*V)-
        4*g*((2*g-2-2*c+2*c*r)*V+B)) = fun u h => 2*V*M u h := by
    funext u h
    dsimp only [M,recWeight,K,B,b,V]
    ring
  unfold strip at hp
  simp only [show R-3+3 = R by ring,show R+(L-R) = L by ring] at hp
  change 0 < (let D' := fun u => 4*(L-u)*(2*(L-u-1)*V+B)
              let M' := fun u h : ℝ =>
                let g := L-h
                let r := h-u+1
                (K*K-c*c*V)*r*(2*r-1)+2*c*((2*c+1)*V-B)*r+2*c*(B-(c+2)*V)-
                  4*g*((2*g-2-2*c+2*c*r)*V+B)
              180*M' 0 R*D' 1*D' 2+30*G*M' 0 1*M' 1 R*D' 2+
                G*R*(2*R-1)*M' 2 R*(2*M' 0 2*D' 1+5*M' 0 1*M' 1 2)) at hp
  rw [hd,hm] at hp
  apply pos_of_mul_pos_right _ (show 0 ≤ (2*V)^3 by unfold V; positivity)
  dsimp only at hp
  convert hp using 1
  ring

end CriticalDimensionCheungHillmanRemmenPlanar
