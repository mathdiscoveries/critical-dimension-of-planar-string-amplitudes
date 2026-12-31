module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Factor

/-!
# Positivity for a triangular recurrence with a small final block of weights
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

set_option maxHeartbeats 800000 in
/-- Control the preceding nine terms by the distant convolution. -/
theorem local_control {p : ℕ} {h : ℕ → ℝ} {x : ℝ}
    (hp : 10 ≤ p) (hx : 0 < x) (hy : x ≤ 1/10^15)
    (hk : ∀ k j : ℕ, 10 ≤ k → k-10 < j → x*jump j ≤ (1/10^15)*jump k ∨
        20 ≤ k ∧ jump j ≤ (1/10^15)*jump 10*jump (k-10))
    (hh : ∀ j, j < p → 0 < h j ∧ x*distant j h ≤ h j)
    (hu : ∀ q, p-9 ≤ q → q < p →
       h q ≤ 1000000 * (x * ∑ g ∈ range q, jump (q-g)*h g)) :
    2000000*(∑ g ∈ Ico (p-9) p, h g) ≤ distant p h := by
  let S := ∑ g ∈ Ico (p-9) p, h g
  have hs : 0 ≤ S := sum_nonneg (fun i hi => (hh i (mem_Ico.mp hi).2).1.le)
  have ht (q) (hq : q ∈ Ico (p-9) p) :
      h q ≤ 1000000*(2*(1/10^15)*distant p h + x*(2*S)) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hq
    apply (hu q hl hr).trans
    rw [← sum_range_add_sum_Ico _ hl,mul_add x]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add (shift_comparison hp hl hr hx (by norm_num) hk hh)
    apply mul_le_mul_of_nonneg_left _ hx.le
    calc
      _ ≤ ∑ g ∈ Ico (p-9) q, 2*h g := by
        apply sum_le_sum
        intro g hg
        have := (mem_Ico.mp hg).2
        exact mul_le_mul_of_nonneg_right (jump_bound (by omega)) (hh g (by omega)).1.le
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans hr⟩
        exact fun i hi _ => (hh i (mem_Ico.mp hi).2).1.le
  have he := sum_le_sum ht
  rw [sum_const,Nat.card_Ico,show p-(p-9)=9 by omega,nsmul_eq_mul] at he
  change 2000000*S ≤ _
  change S ≤ _ at he
  norm_num at he
  linarith [mul_le_mul_of_nonneg_right hy hs]

set_option maxHeartbeats 800000 in
/-- A sufficient criterion for a perturbation of a recurrence with
positive jumps of length at least ten. The real threshold T separates
the initial rows from the rows that can involve negative weights. -/
theorem cone_threshold :
    ∃ y : ℝ, 0 < y ∧ ∀ (x T : ℝ) (L : ℕ) (W : ℕ → ℕ → ℝ) (h : ℕ → ℝ),
    0 < x → x ≤ y → 10 ≤ T → h 0 = 1 →
    (∀ p, 1 ≤ p → p ≤ L → h p = ∑ g ∈ range p, W p g*h g) →
    (∀ p g, g+10 ≤ p → p ≤ L → 2*x*jump (p-g) ≤ W p g) →
    (∀ p g, g < p → p ≤ L → (p:ℝ) < T → 0 < W p g) →
    (∀ p g, g < p → p ≤ L → T ≤ (p:ℝ)+10 →
      |W p g| ≤ 1000000*x*jump (p-g)) → 0 < h L := by
  obtain ⟨z,hz,hk⟩ := jump_threshold (show (0:ℝ) < 1/10^15 by norm_num)
  refine ⟨min z (1/10^15),by positivity,?_⟩
  intro x T L W h hx hy ht h0 hr hl hi hu
  obtain ⟨hy,hx'⟩ := le_min_iff.mp hy
  suffices ∀ p, p ≤ L → 0 < h p ∧ x*distant p h ≤ h p from (this L le_rfl).1
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hzero : p = 0
    · subst p; simp [h0,distant]
    have hp' : 1 ≤ p := by omega
    have hh (j) (hj : j < p) := ih j hj (by omega)
    have hd : 2*x*distant p h ≤ ∑ g ∈ range (p-9), W p g*h g := by
      rw [distant,mul_sum]
      apply sum_le_sum
      intro g hg
      have := mem_range.mp hg
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl p g (by omega) hp) (hh g (by omega)).1.le
    by_cases hT : (p:ℝ) < T
    · have hw (g) (hg : g ∈ range p) : 0 < W p g*h g :=
        mul_pos (hi p g (mem_range.mp hg) hp hT) (hh _ (mem_range.mp hg)).1
      rw [hr p hp' hp]
      have hs := sum_pos hw (nonempty_range_iff.mpr hzero)
      have he : (∑ g ∈ range (p-9), W p g*h g) ≤ ∑ g ∈ range p, W p g*h g :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun g hg _ => (hw g hg).le)
      exact ⟨hs,by linarith⟩
    have hp10 : 10 ≤ p := by exact_mod_cast (show (10:ℝ) ≤ p by linarith)
    have hc := local_control hp10 hx hx' (hk x hx hy) hh (by
      intro q hq hqp
      have ha : (p:ℝ) ≤ (q:ℝ)+10 := by exact_mod_cast (show p ≤ q+10 by omega)
      rw [hr q (by omega) (by omega),← mul_assoc,mul_sum]
      apply sum_le_sum
      intro g hg
      have h := mem_range.mp hg
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (hu q g h (by omega) (by linarith))) (hh _ (by omega)).1.le)
    have hc' : -2000000*x*(∑ g ∈ Ico (p-9) p, h g) ≤ ∑ g ∈ Ico (p-9) p, W p g*h g := by
      rw [mul_sum]
      apply sum_le_sum
      intro g hg
      have hg' := (mem_Ico.mp hg).2
      apply mul_le_mul_of_nonneg_right _ (hh g hg').1.le
      have he := (abs_le.mp (hu p g hg' hp (by linarith))).1
      linarith [mul_le_mul_of_nonneg_left (jump_bound (by omega : 1 ≤ p-g)) hx.le]
    have hpos : 0 < distant p h :=
      (mul_pos (jump_pos _) (hh 0 (by omega)).1).trans_le
        (distant_term (by omega) (fun j hj => (hh j hj).1))
    have he := hr p hp' hp
    rw [← sum_range_add_sum_Ico _ (show p-9 ≤ p by omega)] at he
    have he' : x*distant p h ≤ h p := by linarith [mul_le_mul_of_nonneg_left hc hx.le]
    exact ⟨(mul_pos hx hpos).trans_le he',he'⟩

end CriticalDimensionCheungHillmanRemmenPlanar
