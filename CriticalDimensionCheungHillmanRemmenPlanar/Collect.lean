module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Packing

/-!
# Soundness of the packed polynomial inequality test
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Finset

theorem slot_bound {d a s b : ℕ} (ha : a < d) (hs : s < d) {e : ℕ × ℕ × ℕ × ℕ}
    (h : e.1 ≤ a ∧ e.2.1 ≤ s ∧ e.2.2.1 ≤ a ∧ e.2.2.2 ≤ b) :
    slot d e < d*(d*(d*(b+1))) := by
  have aux {i x y : ℕ} (hi : i < d) (hx : x < y) : i+d*x < d*y := by
    have h' := Nat.mul_le_mul_left d hx
    rw [Nat.mul_succ] at h'
    omega
  exact aux (h.1.trans_lt ha) (aux (h.2.1.trans_lt hs) (aux (h.2.2.1.trans_lt ha) (by omega : e.2.2.2 < b+1)))

theorem slot_inj {d a s b : ℕ} (ha : a < d) (hs : s < d) {e f : ℕ × ℕ × ℕ × ℕ}
    (h : e.1 ≤ a ∧ e.2.1 ≤ s ∧ e.2.2.1 ≤ a ∧ e.2.2.2 ≤ b)
    (h' : f.1 ≤ a ∧ f.2.1 ≤ s ∧ f.2.2.1 ≤ a ∧ f.2.2.2 ≤ b)
    (he : slot d e = slot d f) : e = f := by
  obtain ⟨h₁,he'⟩ := radix (h.1.trans_lt ha) (h'.1.trans_lt ha) he
  obtain ⟨h₂,he''⟩ := radix (h.2.1.trans_lt hs) (h'.2.1.trans_lt hs) he'
  obtain ⟨h₃,h₄⟩ := radix (h.2.2.1.trans_lt ha) (h'.2.2.1.trans_lt ha) he''
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

theorem Packed.check {w d a s b : ℕ} {x y z t r : ℝ} {v k : ℤ}
    (h : Packed w d x y z t r v k a s b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (ha : a < d) (hs : s < d) (hn : k < 2^w)
    (mask : ℕ) (hm : mask * (2^(w+1)-1) = 2^w * ((2^(w+1))^(d*(d*(d*(b+1))))-1))
    (hb : (v+mask).toNat &&& mask = mask) : 0 ≤ r := by
  classical
  obtain ⟨I,_,f,e,he,hk,rfl,rfl⟩ := h
  let n := d*(d*(d*(b+1)))
  let g := fun i => slot d (e i)
  have hmap : ∀ i ∈ univ, g i ∈ range n :=
    fun i _ => mem_range.mpr (slot_bound ha hs (he i))
  let c := fun j => ∑ i with g i = j, f i
  have hc (j : ℕ) (_ : j < n) : |c j| < 2^w := by
    apply lt_of_le_of_lt _ (hk.trans_lt hn)
    exact (abs_sum_le_sum_abs f _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
  have heq : (∑ j ∈ range n, c j * (2^(w+1))^j) =
      ∑ i, f i * (2^(w+1))^slot d (e i) := by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun j _ => ?_
    unfold c
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [← (mem_filter.mp hi).2]
  rw [← heq] at hb
  have hpos := signed_digits w n c hc mask hm hb
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_nonneg fun j hj => ?_
  by_cases hne : (univ.filter fun i => g i = j).Nonempty
  · obtain ⟨i,hi⟩ := hne
    have he' : (∑ i with g i = j, (f i:ℝ) *
        (x^(e i).1*y^(e i).2.1*z^(e i).2.2.1*t^(e i).2.2.2)) =
        (c j:ℝ)*(x^(e i).1*y^(e i).2.1*z^(e i).2.2.1*t^(e i).2.2.2) := by
      unfold c
      rw [Int.cast_sum,sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [slot_inj ha hs (he u) (he i) ((mem_filter.mp hu).2.trans (mem_filter.mp hi).2.symm)]
    rw [he']
    exact mul_nonneg (by exact_mod_cast hpos j (mem_range.mp hj)) (by positivity)
  simp [not_nonempty_iff_eq_empty.mp hne]

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
