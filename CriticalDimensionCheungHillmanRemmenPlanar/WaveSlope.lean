module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Scale
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import CriticalDimensionCheungHillmanRemmenPlanar.Slope

/-!
# Logarithmic derivative and a uniform remainder on the fixed disk
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem sinh_factorial (j : ℕ) :
    (4:ℝ)^j * rise (3/2) j * (Nat.factorial j : ℝ) =
    (Nat.factorial (2*j+1) : ℝ) := by
  induction j with
  | zero => norm_num [rise]
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega,Nat.factorial_succ (2*j+1+1),
      Nat.factorial_succ (2*j+1),Nat.factorial_succ j,pow_succ,rise_succ]
    push_cast
    rw [← ih]
    ring

theorem wave_phi (x D : ℝ) (n l : ℕ) :
    waveH x D n l = fun v : ℂ =>
      phi (l+(D-1)/2) (((((n:ℝ)-1+x)^2/4:ℝ):ℂ)*v) /
        phi (3/2) (((1/4:ℝ):ℂ)*v)^n := by
  funext v
  unfold waveH phi
  dsimp only
  congr 1
  · apply tsum_congr
    intro j
    simp [phiTerm,rise,div_mul_eq_mul_div]
  congr 1
  apply tsum_congr
  intro j
  rw [phiTerm,← Complex.ofReal_natCast, ← sinh_factorial]
  push_cast
  rw [mul_pow,div_pow,one_pow]
  ring

/-- The slope of the quotient after subtraction of the denominator's contribution. -/
def waveSlope (a b : ℝ) (n : ℕ) (v : ℂ) : ℂ :=
  slope a b v - (n:ℂ)*slope (1/4) (3/2) v

open scoped ComplexConjugate

theorem phi_real (b r : ℝ) : conj (phi b r) = phi b r := by
  unfold phi
  rw [Complex.conj_tsum]
  exact tsum_congr fun j => by simp [phiTerm]

theorem slope_real (a b r : ℝ) : conj (slope a b r) = slope a b r := by
  simp only [slope, map_mul,map_div₀,Complex.conj_ofReal,← Complex.ofReal_mul,phi_real]

theorem slope_continuous {a b : ℝ} (hb : 1 ≤ b) (ha : 0 ≤ a) (hu : a ≤ b^2)
    {v : ℂ} (hv : ‖v‖ ≤ 1/4) : ContinuousAt (slope a b) v :=
  continuousAt_const.mul ((slope_control (by linarith : 1 ≤ b+1) ha (by nlinarith) hv).2.1.continuousAt.div
    (slope_control hb ha hu hv).2.1.continuousAt (slope_control hb ha hu hv).1)

theorem wave_control {x : ℝ} {n L : ℕ} (hL : 2 ≤ L)
    (hx : 100*(L:ℝ) ≤ x) (hn : Minimizer x n) :
    ∃ (B : ℝ) (W : ℂ → ℂ), x/10000 ≤ B ∧ B ≤ 2*x ∧
      (∀ r : ℝ, conj (W r) = W r) ∧
      ∀ v : ℂ, ‖v‖ ≤ 1/4 →
        ContinuousAt W v ∧
        HasDerivAt (waveH x (Fcrit x) n (n-1-2*L))
          (W v * waveH x (Fcrit x) n (n-1-2*L) v) v ∧
        ‖W v - B*v‖ ≤ L + 28*x*‖v‖^2 := by
  let b := ((n-1-2*L:ℕ):ℝ)+(Fcrit x-1)/2
  let a := ((n:ℝ)-1+x)^2/4
  have h := minimizing_parameters hL hx hn
  obtain ⟨hb,ha,hu,hn',ht,hs,hB,hB'⟩ := h
  refine ⟨n/90 - (a/b)^2/(b+1),waveSlope a b n,hB,hB',?_,?_⟩
  · intro r
    simp only [waveSlope,map_sub,map_mul,map_natCast,slope_real]
  intro v hv
  obtain ⟨_,hd,he⟩ := slope_control (a:=a) (b:=b) hb ha hu hv
  obtain ⟨hg,hg',he'⟩ := slope_control (b:=3/2) (a:=1/4) (by norm_num)
    (by norm_num) (by norm_num) hv
  refine ⟨(slope_continuous hb ha hu hv).sub
    (continuousAt_const.mul (slope_continuous (by norm_num : (1:ℝ) ≤ 3/2)
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hv)), ?_, ?_⟩
  · rw [wave_phi]
    have hh := hd.div (hg'.pow n) (pow_ne_zero _ hg)
    convert! hh using 1
    dsimp only [waveSlope]
    change (slope a b v - n*slope (1/4) (3/2) v) *
      (phi b (a*v) / phi (3/2) (((1/4:ℝ):ℂ)*v)^n) = _
    let g := phi (3/2) (((1/4:ℝ):ℂ)*v)
    have hn0 := hn.1
    have hpow : g^(n-1)*g = g^n := by rw [← pow_succ,show n-1+1=n by omega]
    have hnz : g ≠ 0 := hg
    change _ * (_ / g^n) = (_ * g^n - _ * (n * g^(n-1) * (_ * g))) / (g^n)^2
    rw [show (n:ℂ)*g^(n-1)*(slope (1/4) (3/2) v*g) = n*slope (1/4) (3/2) v*g^n from by
      linear_combination (n:ℂ)*slope (1/4) (3/2) v*hpow]
    field_simp
  · let e := slope a b v - (((a/b : ℝ):ℂ) - (((a/b)^2/(b+1) : ℝ):ℂ)*v)
    let f := slope (1/4) (3/2) v - (((1/4/(3/2) : ℝ):ℂ) -
      (((1/4/(3/2))^2/(3/2+1) : ℝ):ℂ)*v)
    have heq : waveSlope a b n v - ((n/90 - (a/b)^2/(b+1) : ℝ):ℂ)*v =
        ((a/b-n/6 : ℝ):ℂ) + (e - (n:ℂ)*f) := by
      unfold waveSlope e f
      push_cast
      ring
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply add_le_add hs
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_natCast]
    apply (add_le_add he (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n))).trans
    have hle : 12*(a/b)+n*(12*(1/4/(3/2))) ≤ 28*x := by
      change a/b ≤ (n:ℝ) at ht
      linarith
    linarith [mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)]

end CriticalDimensionCheungHillmanRemmenPlanar
