module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Beyond

/-!
# Finite tests for every row length
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries Finset Filter Topology
open scoped PowerSeries.WithPiTopology

/-- After k+2 short jumps there are just five intermediate tests. -/
def rowChecks (a t D d q r : ℝ) (k : ℕ) (P : PowerSeries ℝ) : Prop :=
  0 < constantCoeff P ∧ (∀ j, 0 ≤ coeff j P) ∧ (∀ j, k < j → coeff j P = 0) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k+2 → 0 < coeff j
    ((tilt a)⁻¹^(k+3-j)*(P*normColumn a t D d (q+2*(j-1:ℝ)*r) r))) ∧
  (∀ j : ℕ, k+3 ≤ j → j ≤ k+7 → 0 < coeff j (P*normColumn a t D d q r))

theorem row_high {a t D d q Q r : ℝ} {k : ℕ} {P : PowerSeries ℝ}
    (hc : rowChecks a t D d q r k P)
    (ha : 0 ≤ a) (ht : 0 < t) (h : D ≤ 5*t)
    (hD : 5*r ≤ D) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hQ : q ≤ Q) (hQ' : Q ≤ 1)
    (j : ℕ) (hj : k+3 ≤ j) :
    0 < coeff j (P*normColumn a t D d Q r) := by
  obtain ⟨hp,hp',hp'',_,hh⟩ := hc
  by_cases hj' : j ≤ k+7
  · apply lt_of_lt_of_le (hh j hj hj')
    rw [coeff_mul,coeff_mul]
    refine sum_le_sum fun u hu => ?_
    by_cases hk : k < u.1
    · rw [hp'' _ hk,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (column_mono t d ha hQ hQ' hD hr _ (by rw [mem_antidiagonal] at hu; omega)) (hp' _)
  have he := column_high ha ht h hD hr hd (hq.trans hQ) hQ'
  rw [coeff_mul]
  refine sum_pos' (fun u hu => ?_) ⟨(0,j),by simp,?_⟩
  · by_cases hk : k < u.1
    · rw [hp'' _ hk,zero_mul]
    exact mul_nonneg (hp' _) (he _ (by rw [mem_antidiagonal] at hu; omega)).le
  · exact mul_pos (by rw [coeff_zero_eq_constantCoeff_apply]; exact hp) (he j (by omega))

theorem checks_stable {a t D d q : ℝ} {k : ℕ} {P : PowerSeries ℝ}
    (hc : rowChecks a t D d q 0 k P)
    {T E f g r : ℕ → ℝ}
    (ht : Tendsto T atTop (𝓝 t)) (he : Tendsto E atTop (𝓝 D))
    (hf : Tendsto f atTop (𝓝 d)) (hg : Tendsto g atTop (𝓝 q))
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ i in atTop, rowChecks a (T i) (E i) (f i) (g i) (r i) k P := by
  obtain ⟨hp,hp',hp'',hs,hl⟩ := hc
  have hu (j : ℕ) : ∀ᶠ i in atTop, 1 ≤ j → j ≤ k+2 → 0 < coeff j
      ((tilt a)⁻¹^(k+3-j)*(P*normColumn a (T i) (E i) (f i) (g i+2*(j-1:ℝ)*r i) (r i))) := by
    by_cases h : 1 ≤ j ∧ j ≤ k+2
    · have hm := norm_column_limit (a:=a) ht he hf (hg.add (hr.const_mul (2*(j-1:ℝ)))) hr
      have hw := (WithPiTopology.continuous_coeff ℝ j).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x:=(tilt a)⁻¹^(k+3-j))).mul ((tendsto_const_nhds (x:=P)).mul hm))
      filter_upwards [hw.eventually (lt_mem_nhds (hs j h.1 h.2))] with i hi _ _ using hi
    exact Eventually.of_forall fun _ hj hj' => (h ⟨hj,hj'⟩).elim
  have hv (j : ℕ) : ∀ᶠ i in atTop, k+3 ≤ j → j ≤ k+7 →
      0 < coeff j (P*normColumn a (T i) (E i) (f i) (g i) (r i)) := by
    by_cases h : k+3 ≤ j ∧ j ≤ k+7
    · have hm := norm_column_limit (a:=a) ht he hf hg hr
      have hw := (WithPiTopology.continuous_coeff ℝ j).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x:=P)).mul hm)
      filter_upwards [hw.eventually (lt_mem_nhds (hl j h.1 h.2))] with i hi _ _ using hi
    exact Eventually.of_forall fun _ hj hj' => (h ⟨hj,hj'⟩).elim
  filter_upwards [(eventually_all_finset (range (k+3))).mpr (fun j _ => hu j),
    (eventually_all_finset (range (k+8))).mpr (fun j _ => hv j)] with i hi hi'
  exact ⟨hp,hp',hp'',fun j hj hj' => hi j (mem_range.mpr (by omega)) hj hj',
    fun j hj hj' => hi' j (mem_range.mpr (by omega)) hj hj'⟩

end CriticalDimensionCheungHillmanRemmenPlanar
