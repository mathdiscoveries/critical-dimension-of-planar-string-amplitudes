module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First

/-!
# Positivity from the first three logarithmic coefficients at small depths
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- Weighted sum controlling all terms after the cubic. -/
def bufferSum (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ range p, (16:ℝ)^i * y (p-1-i)

theorem buffer_succ (y : ℕ → ℝ) (p : ℕ) :
    bufferSum y (p+1) = y p + 16*bufferSum y p := by
  rw [bufferSum,sum_range_succ',bufferSum,mul_sum,add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show p-(i+1) = p-1-i by omega,pow_succ]
  ring

theorem buffer_lower {y w : ℕ → ℝ} {n : ℝ} (p : ℕ)
    (h : ∀ i, i < p → 0 < y i)
    (hw : ∀ i, -n*16^(i+1) ≤ w i) :
    -(n*16^4)*bufferSum y p ≤ ∑ i ∈ range p, w (i+3)*y (p-1-i) := by
  rw [bufferSum,mul_sum]
  apply sum_le_sum
  intro i hi
  have h0 := h (p-1-i) (by have := mem_range.mp hi; omega)
  rw [← mul_assoc,show -(n*16^4)*16^i = -n*16^(i+3+1) by rw [show i+3+1=4+i by omega,pow_add]; ring]
  exact mul_le_mul_of_nonneg_right (hw _) h0.le

set_option maxHeartbeats 800000 in
theorem three_term_dominance {y w : ℕ → ℝ} {n : ℝ} {L : ℕ}
    (hn : 0 < n) (hl : (L:ℝ)*10^24 ≤ n) (h0 : y 0 = 1)
    (hw : ∀ i, -n*16^(i+1) ≤ w i)
    (h1 : 0 < w 0) (h2 : n/10^5 ≤ w 1) (h3 : n/10^5 ≤ w 2)
    (hr : ∀ p : ℕ, (p:ℝ)*y p = ∑ i ∈ range p, w i*y (p-1-i)) : 0 < y L := by
  suffices ∀ p, p ≤ L → 0 < y p ∧ 10^12*bufferSum y (p-1) ≤ y p from (this L le_rfl).1
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    have hyp (i) (hi : i < p) := ih i hi (hi.le.trans hp)
    have hL : (p:ℝ)*10^24 ≤ n :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity)).trans hl
    specialize hr p
    obtain _|_|_|q := p
    · norm_num [h0,bufferSum]
    · norm_num [h0] at hr
      simp [bufferSum,hr,h1,h1.le]
    · norm_num [sum_range_succ,h0] at hr
      have hy := (hyp 1 (by omega)).1
      norm_num [bufferSum,h0]
      norm_num at hL
      constructor <;> nlinarith [mul_pos h1 hy]
    have hu := buffer_lower (w:=w) (y:=y) q (fun i hi => (hyp i (by omega)).1) hw
    have hy := hyp (q+1) (by omega)
    rw [Nat.add_sub_cancel] at hy
    have hy' := (hyp q (by omega)).1
    have htail : 16^4 * bufferSum y q ≤ y (q+1)/10^6 := by linarith [hy.1,hy.2]
    have hT : bufferSum y (q+2) ≤ 18*(y (q+1)+y q) := by
      rw [buffer_succ,buffer_succ]
      linarith [hy.2,hy.1]
    have hr' : ((q+3:ℕ):ℝ)*y (q+3) = w 0*y (q+2)+w 1*y (q+1)+w 2*y q+
        ∑ i ∈ range q, w (i+3)*y (q-1-i) := by
      rw [hr,sum_range_succ',sum_range_succ',sum_range_succ']
      simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      rw [show (fun i => w (i+1+1+1)*y (q-(i+1))) =
        (fun i => w (i+3)*y (q-1-i)) by funext i; rw [show q-(i+1)=q-1-i by omega]]
      ring
    have hp' : 0 < ((q+3:ℕ):ℝ) := by positivity
    have hlow : n/10^6*(y (q+1)+y q) ≤ ((q+3:ℕ):ℝ)*y (q+3) := by
      linarith only [hr',hu,mul_le_mul_of_nonneg_left htail hn.le,
        mul_pos h1 (hyp (q+2) (by omega)).1,mul_le_mul_of_nonneg_right h2 hy.1.le,
        mul_le_mul_of_nonneg_right h3 hy'.le,mul_pos hn hy.1,mul_pos hn hy']
    have hs : 0 < y (q+1)+y q := add_pos hy.1 hy'
    refine ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hlow) hp'.le,?_⟩
    rw [Nat.add_sub_cancel]
    apply le_of_mul_le_mul_left _ hp'
    linarith only [hlow, mul_le_mul_of_nonneg_left hT hp'.le,
      mul_le_mul_of_nonneg_right hL hs.le,mul_pos hn hs]

end CriticalDimensionCheungHillmanRemmenPlanar
