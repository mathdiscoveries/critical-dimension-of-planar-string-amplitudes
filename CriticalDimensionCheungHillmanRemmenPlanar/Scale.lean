module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First
public import CriticalDimensionCheungHillmanRemmenPlanar.Circle

/-!
# Explicit bounds at a minimizing level in the fixed-depth regime
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem minimizing_scale {x : ℝ} {n : ℕ} (hx : 4 ≤ x) (hn : Minimizer x n) :
    |(n:ℝ)-Real.sqrt 3*(x-1)| ≤ 1 ∧ x ≤ n ∧ (n:ℝ) ≤ 2*x := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn.1
  obtain ⟨h1,h2⟩ := (minimizer_iff x hn.1).mp hn
  have hu : (n:ℝ)*(n-1:ℝ) ≤ 3*(x-1)^2 := by
    rcases h1 with he|he
    · subst n; norm_num; nlinarith
    exact he
  have he : (Real.sqrt 3*(x-1))^2 = 3*(x-1)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hp := mul_nonneg (Real.sqrt_nonneg 3) (by linarith : 0 ≤ x-1)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,?_⟩
  · nlinarith
  · nlinarith
  · by_contra! hl
    nlinarith
  · by_contra! hl
    nlinarith

theorem minimizing_parameters {x : ℝ} {n L : ℕ} (hL : 2 ≤ L)
    (hx : 100*(L:ℝ) ≤ x) (hn : Minimizer x n) :
    let b := ((n-1-2*L:ℕ):ℝ)+(Fcrit x-1)/2
    let a := ((n:ℝ)-1+x)^2/4
    1 ≤ b ∧ 0 ≤ a ∧ a ≤ b^2 ∧ (n:ℝ) ≤ 2*x ∧ a/b ≤ (n:ℝ) ∧
    |a/b-n/6| ≤ L ∧
    x/10000 ≤ n/90 - (a/b)^2/(b+1) ∧ n/90 - (a/b)^2/(b+1) ≤ 2*x := by
  intro b a
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨_,hlow,hhigh⟩ := minimizing_scale (by linarith) hn
  have hpos : 0 < (n:ℝ) := by linarith
  have he : ((n-1-2*L:ℕ):ℝ) = (n:ℝ)-1-2*L := by
    have h := minimizing_level_large hn L (by linarith)
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hcost : (n:ℝ)-1 ≤ 3*(x-1)^2/n := by
    rw [le_div_iff₀ hpos,mul_comm]
    rcases ((minimizer_iff x hn.1).mp hn).1 with h|h
    · subst n; norm_num at hlow; linarith
    exact h
  have hb : 3*(n:ℝ) ≤ b := by
    unfold b
    rw [he,hn.2]
    linarith
  have hp : 1 ≤ b := by linarith
  have hb' : 0 < b := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ b^2 := by
    unfold a
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ (n:ℝ)-1+x) hb'.le |>.mpr (by linarith)]
  have hi : a/b - n/6 = (n:ℝ)*(L-1:ℝ)/(3*b) := by
    field_simp
    unfold a b
    rw [he,hn.2]
    field_simp
    ring
  have hsmall : |a/b - n/6| ≤ L := by
    rw [hi,abs_of_nonneg (div_nonneg (mul_nonneg hpos.le (by linarith)) (by positivity)),
      div_le_iff₀ (by positivity)]
    nlinarith
  have ht : a/b ≤ 9/50*(n:ℝ) := by linarith [(abs_le.mp hsmall).2]
  refine ⟨hp,ha,hu,hhigh,by linarith,hsmall,?_,by linarith [show 0 ≤ (a/b)^2/(b+1) by positivity]⟩
  have hs := sq_le_sq₀ (by positivity : 0 ≤ a/b) (by positivity : 0 ≤ 9/50*(n:ℝ)) |>.mpr ht
  have hm : (a/b)^2/(b+1) ≤ 27/2500*(n:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end CriticalDimensionCheungHillmanRemmenPlanar
