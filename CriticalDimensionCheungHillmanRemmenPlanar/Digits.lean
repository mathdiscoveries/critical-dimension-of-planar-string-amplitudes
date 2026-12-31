module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Coefficient signs from the high bits of biased digits
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing

open Finset

theorem low_bound {b : ℕ} (_hb : 0 < b) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ j < n, f j < b) :
    ∑ j ∈ range n, f j*b^j < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have h := Nat.mul_le_mul_right (b^n) (show f n+1 ≤ b from hf n n.lt_succ_self)
    have h' := ih (fun j hj => hf j (by omega))
    rw [Nat.add_mul,one_mul,mul_comm b] at h
    omega

/-- Each digit has one bit reserved for testing its sign. -/
theorem digit_bit (w : ℕ) (f : ℕ → ℕ) (n i : ℕ) (hi : i < n)
    (hf : ∀ j < n, f j < 2^(w+1)) :
    (∑ j ∈ range n, f j * (2^(w+1))^j).testBit ((w+1)*i+w) =
      decide (2^w ≤ f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let b := 2^(w+1)
    have hb : 0 < b := by unfold b; positivity
    have hp := low_bound hb f n (fun j hj => hf j (by omega))
    rw [sum_range_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · have he : (w+1)*i+w < (w+1)*n := by
        have := Nat.mul_le_mul_left (w+1) h
        rw [Nat.mul_succ] at this
        omega
      rw [← ih h (fun j hj => hf j (by omega))]
      have ht := Nat.testBit_mod_two_pow
        ((∑ j ∈ range n, f j * b^j) + f n*b^n) ((w+1)*n) ((w+1)*i+w)
      rw [decide_eq_true he,Bool.true_and,pow_mul,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hp] at ht
      exact ht.symm
    · subst i
      let a := ∑ j ∈ range n, f j * b^j
      change (a+f n*b^n).testBit _ = _
      have ht : 2^((w+1)*n+w) = b^n * 2^w := by rw [pow_add,pow_mul]
      have hn : f n < 2^w * 2 := by rw [← pow_succ]; exact hf n n.lt_succ_self
      have ha : a < b^n := hp
      rw [Nat.testBit_eq_decide_div_mod_eq,ht,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]
      by_cases h : 2^w ≤ f n
      · have he : f n / 2^w = 1 := by
          apply Nat.div_eq_of_lt_le
          · simpa using h
          · simpa [mul_comm] using hn
        simp [he,h]
      simp [Nat.div_eq_of_lt (lt_of_not_ge h),h]

theorem mask_sum (w n : ℕ)
    (mask : ℕ) (he : mask * (2^(w+1)-1) = 2^w * ((2^(w+1))^n-1)) :
    mask = ∑ j ∈ range n, 2^w * (2^(w+1))^j := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^(w+1)-1 by
      have : 1 < (2:ℕ)^(w+1) := one_lt_pow₀ (by decide) (by omega)
      omega)
    rw [he,← mul_sum,mul_assoc]
    congr 1
    clear he
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,← ih,pow_succ, Nat.mul_sub_left_distrib,mul_one]
      have h : 1 ≤ (2^(w+1))^n := by exact Nat.succ_le_of_lt (by positivity)
      have h' := Nat.mul_le_mul_left ((2^(w+1))^n) (show 1 ≤ 2^(w+1) by exact Nat.succ_le_of_lt (by positivity))
      rw [mul_one] at h'
      omega

theorem high_bits (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^(w+1))
    (mask : ℕ) (he : mask * (2^(w+1)-1) = 2^w * ((2^(w+1))^n-1))
    (hb : (∑ j ∈ range n, f j * (2^(w+1))^j) &&& mask = mask) :
    ∀ i < n, 2^w ≤ f i := by
  have hm := mask_sum w n mask he
  intro i hi
  have hmask : mask.testBit ((w+1)*i+w) = true := by
    rw [hm,digit_bit w (fun _ => 2^w) n i hi (fun j _ => by
      rw [pow_succ]; have : 0 < (2:ℕ)^w := (by positivity); omega)]
    simp
  have h := congrArg (fun x : ℕ => x.testBit ((w+1)*i+w)) hb
  simpa [Nat.testBit_and, hmask, digit_bit w f n i hi hf] using h

/-- The norm bound ensures that adding the mask places every signed
coefficient within one unsigned digit. -/
theorem signed_digits (w n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ j < n, |f j| < 2^w)
    (mask : ℕ) (he : mask * (2^(w+1)-1) = 2^w * ((2^(w+1))^n-1))
    (hb : ((∑ j ∈ range n, f j * (2^(w+1))^j) + mask).toNat &&& mask = mask) :
    ∀ i < n, 0 ≤ f i := by
  let g := fun j => (f j+2^w).toNat
  have hg (j : ℕ) (hj : j < n) : (g j:ℤ) = f j+2^w := by
    apply Int.toNat_of_nonneg
    linarith [(abs_lt.mp (hf j hj)).1]
  have hlt (j : ℕ) (hj : j < n) : g j < 2^(w+1) := by
    have h : (g j:ℤ) < 2^(w+1) := by
      rw [hg j hj,pow_succ]
      linarith [(abs_lt.mp (hf j hj)).2]
    exact_mod_cast h
  have hs : (∑ j ∈ range n, f j * (2^(w+1))^j) + mask =
      ((∑ j ∈ range n, g j * (2^(w+1))^j : ℕ):ℤ) := by
    rw [mask_sum w n mask he]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hg j (mem_range.mp hj),add_mul]
  rw [hs,Int.toNat_natCast] at hb
  intro i hi
  have h : (2:ℤ)^w ≤ g i := by exact_mod_cast high_bits w n g hlt mask he hb i hi
  rw [hg i hi] at h
  linarith

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
