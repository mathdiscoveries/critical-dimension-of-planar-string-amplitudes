module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Basis
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Forward differences for the connection coefficients of scaled Gegenbauer polynomials
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- Rising factorial used in the dual weights. -/
def rise (a : ℝ) (n : ℕ) := ∏ i ∈ range n, (a + (i:ℝ))

theorem rise_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rise a n :=
  prod_pos fun _ _ => by positivity

theorem rise_add (a : ℝ) (n m : ℕ) : rise a (n+m) = rise a n * rise (a+n) m := by
  simp [rise, prod_range_add, add_assoc]

theorem rise_succ (a : ℝ) (n : ℕ) : rise a (n+1) = rise a n * (a+n) :=
  prod_range_succ _ _

/-- The alternating sum obtained after pairing with a spin functional is a
forward difference of this sequence. -/
def ratioSeq (a b z : ℝ) (p : ℕ) := z^p * rise a p / rise b p

theorem ratio_diff (a b z : ℝ) (hb : 0 < b) :
    fwdDiff 1 (ratioSeq a b z) = (z-1) • ratioSeq a b z +
      (z*(a-b)/b) • ratioSeq a (b+1) z := by
  funext p
  simp only [fwdDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ratioSeq, pow_succ, rise_succ]
  have h := rise_add b 1 p
  rw [add_comm 1 p, rise_succ, Nat.cast_one, show rise b 1 = b by simp [rise]] at h
  have he : rise (b+1) p = rise b p * (b+p) / b := by
    rw [eq_div_iff hb.ne', mul_comm, ← h]
  rw [he]
  have hp := rise_pos hb p
  field_simp
  ring

theorem diff_step (a b z : ℝ) (hb : 0 < b) (n : ℕ) :
    (fwdDiff 1)^[n+1] (ratioSeq a b z) 0 =
    (z-1) * (fwdDiff 1)^[n] (ratioSeq a b z) 0 +
    (z*(a-b)/b) * (fwdDiff 1)^[n] (ratioSeq a (b+1) z) 0 := by
  rw [Function.iterate_succ_apply, ratio_diff _ _ _ hb, fwdDiff_iter_add,
    fwdDiff_iter_const_smul, fwdDiff_iter_const_smul]
  rfl

theorem diff_positive {a b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z)
    (n : ℕ) (h : b + n < a + 1) : 0 < (fwdDiff 1)^[n] (ratioSeq a b z) 0 := by
  induction n generalizing b with
  | zero => simp [ratioSeq, rise]
  | succ n ih =>
    push_cast at h
    rw [diff_step _ _ _ hb]
    have ha : 0 < a-b := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz' : 0 < z := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz) (ih hb (by linarith)).le)
      (mul_pos (by positivity) (ih (b := b+1) (by linarith) (by linarith)))

theorem diff_boundary {a b : ℝ} (hb : 0 < b) (n : ℕ) (h : b + n = a) :
    (fwdDiff 1)^[n+1] (ratioSeq a b 1) 0 = 0 := by
  induction n generalizing b with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at h
    rw [diff_step _ _ _ hb, h]; ring
  | succ n ih =>
    push_cast at h
    rw [diff_step _ _ _ hb, ih (b := b+1) (by linarith) (by linarith)]
    ring

theorem diff_nonneg {a b z : ℝ} (hb : 0 < b) (hz : 1 ≤ z)
    (n : ℕ) (h : b + n ≤ a + 1) : 0 ≤ (fwdDiff 1)^[n] (ratioSeq a b z) 0 := by
  induction n generalizing b with
  | zero => simp [ratioSeq, rise]
  | succ n ih =>
    push_cast at h
    rw [diff_step _ _ _ hb]
    have ha : 0 ≤ a-b := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz' : 0 < z := by linarith
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz) (ih hb (by linarith)))
      (mul_nonneg (by positivity) (ih (b := b+1) (by linarith) (by linarith)))

end CriticalDimensionCheungHillmanRemmenPlanar
