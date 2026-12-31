module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Window

/-!
# Estimates on the factorial kernel for long recurrence steps
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- Factorial part of a jump of length k with the quadratic falloff removed. -/
def jump (k : ℕ) : ℝ := 4^k/(Nat.factorial (2*k) : ℝ)

theorem jump_pos (k : ℕ) : 0 < jump k := by unfold jump; positivity

theorem jump_step (k : ℕ) :
    jump (k+1)*((k:ℝ)+1)*(2*k+1) = 2*jump k := by
  unfold jump
  rw [show 2*(k+1)=2*k+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

theorem jump_antitone {k j : ℕ} (hk : 1 ≤ k) (hj : k ≤ j) : jump j ≤ jump k := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have h : (1:ℝ) ≤ i := by exact_mod_cast hk.trans hi
    have h' : 2 ≤ ((i:ℝ)+1)*(2*i+1) := by nlinarith
    linarith [jump_step i,mul_le_mul_of_nonneg_left h' (jump_pos (i+1)).le]

theorem jump_bound {k : ℕ} (hk : 1 ≤ k) : jump k ≤ 2 := by
  refine (jump_antitone le_rfl hk).trans ?_
  norm_num [jump,Nat.factorial]

/-- For remote terms shift the earlier index by ten. For the finite
initial part choose the small parameter using the last kernel value. -/
theorem jump_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ y : ℝ, 0 < y ∧ ∀ x : ℝ, 0 < x → x ≤ y → ∀ k j : ℕ, 10 ≤ k →
      k-10 < j → x*jump j ≤ ε*jump k ∨
        20 ≤ k ∧ jump j ≤ ε*jump 10*jump (k-10) := by
  have hj := jump_pos 10
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(ε*jump 10))
  refine ⟨ε*jump (N+20)/2,by have := jump_pos (N+20); positivity,?_⟩
  intro x hx hy k j hk h
  by_cases h' : k ≤ N+20
  · left
    have hu := jump_antitone (by omega : 1 ≤ k) h'
    linarith [mul_le_mul_of_nonneg_left (jump_bound (by omega : 1 ≤ j)) hx.le,
      mul_le_mul_of_nonneg_left hu he.le]
  refine Or.inr ⟨by omega,?_⟩
  let m := k-10
  have hnm : (N:ℝ) ≤ m := Nat.cast_le.mpr (by unfold m; omega)
  have h1 : 2 ≤ ε*jump 10*((m:ℝ)+1)*(2*m+1) := by
    have ha := (div_lt_iff₀ (mul_pos he hj)).mp hN
    have hb : (N:ℝ) ≤ ((m:ℝ)+1)*(2*m+1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hb (mul_pos he hj).le]
  refine (jump_antitone (by omega : 1 ≤ m+1) h).trans ?_
  change jump (m+1) ≤ ε*jump 10*jump m
  linarith [mul_le_mul_of_nonneg_left h1 (jump_pos (m+1)).le,
    congrArg (fun z => ε*jump 10*z) (jump_step m)]

/-- Positive part of the convolution at distances at least ten. -/
def distant (p : ℕ) (h : ℕ → ℝ) : ℝ := ∑ g ∈ range (p-9), jump (p-g)*h g

theorem distant_term {p g : ℕ} {h : ℕ → ℝ} (hg : g+10 ≤ p)
    (hh : ∀ j, j < p → 0 < h j) : jump (p-g)*h g ≤ distant p h := by
  apply single_le_sum (f:=fun i => jump (p-i)*h i) _ (mem_range.mpr (by omega : g < p-9))
  intro i hi
  exact mul_nonneg (jump_pos _).le (hh _ (by have := mem_range.mp hi; omega)).le

set_option maxHeartbeats 800000 in
theorem shift_comparison {p q : ℕ} {h : ℕ → ℝ} {x ε : ℝ}
    (hp : 10 ≤ p) (hq : p-9 ≤ q) (hqp : q < p)
    (hx : 0 < x) (he : 0 < ε)
    (hk : ∀ k j : ℕ, 10 ≤ k → k-10 < j → x*jump j ≤ ε*jump k ∨
        20 ≤ k ∧ jump j ≤ ε*jump 10*jump (k-10))
    (hh : ∀ j, j < p → 0 < h j ∧ x*distant j h ≤ h j) :
    x*(∑ g ∈ range (p-9), jump (q-g)*h g) ≤ 2*ε*distant p h := by
  let f := fun g => if g < p-9 then jump (p-g)*h g else 0
  have hf (g) : 0 ≤ f g := by
    unfold f
    split
    · exact mul_nonneg (jump_pos _).le (hh g (by omega)).1.le
    exact le_rfl
  have hf' : (∑ g ∈ range (p-9), f g) = distant p h := by
    exact sum_congr rfl (fun g hg => ite_eq_left (mem_range.mp hg))
  have hs : (∑ g ∈ range (p-9), f (10+g)) ≤ distant p h := by
    have ha : (∑ g ∈ range (p-9+10), f g) = distant p h := by
      rw [sum_range_add,hf']
      simp [f]
    rw [Nat.add_comm (p-9),sum_range_add] at ha
    linarith [sum_nonneg (s:=range 10) (fun i _ => hf i)]
  rw [mul_sum]
  calc
    _ ≤ ∑ g ∈ range (p-9), (ε*f g + ε*f (10+g)) := by
      apply sum_le_sum
      intro g hg
      have hgp := mem_range.mp hg
      have ht := (hh g (by omega)).1
      rcases hk (p-g) (q-g) (by omega) (by omega) with h1|⟨h1,h2⟩
      · have hfg : f g = jump (p-g)*h g := ite_eq_left hgp
        rw [hfg]
        linarith [mul_le_mul_of_nonneg_right h1 ht.le,mul_nonneg he.le (hf (10+g))]
      have hu := (hh (10+g) (by omega)).2
      have hv := distant_term (p:=10+g) (g:=g) (h:=h) (by omega)
        (fun i hi => (hh i (by omega)).1)
      rw [show 10+g-g=10 by omega] at hv
      have hw : x*(jump 10*h g) ≤ h (10+g) :=
        (mul_le_mul_of_nonneg_left hv hx.le).trans hu
      have hfg : f (10+g) = jump (p-g-10)*h (10+g) := by
        unfold f
        rw [ite_eq_left (by omega),show p-(10+g)=p-g-10 by omega]
      rw [hfg]
      linarith only [mul_le_mul_of_nonneg_left h2 (mul_pos hx ht).le,
        mul_le_mul_of_nonneg_left hw (mul_pos he (jump_pos (p-g-10))).le,
        mul_nonneg he.le (hf g)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,hf']
      linarith [mul_le_mul_of_nonneg_left hs he.le]

end CriticalDimensionCheungHillmanRemmenPlanar
