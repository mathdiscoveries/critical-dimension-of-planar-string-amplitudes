module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Residue

/-!
# The positive normalization, existence, uniqueness and parity of partial waves
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Finset

theorem unique_expansion {lam D : ℝ} {n : ℕ} (hD : 3 < D) {c d : ℕ → ℝ}
    (hc : IsCoeffs lam D n c) (hd : IsCoeffs lam D n d) :
    ∀ l, l < n → c l = d l :=
  basis_unique (show 0 < (D-3)/2 by linarith) n c d fun x => (hc x).symm.trans (hd x)

theorem odd_zero {lam D : ℝ} (hD : 3 < D) {m : ℕ} {c : ℕ → ℝ}
    (hc : IsCoeffs lam D (m+1) c) (l : ℕ) (hl : l < m+1) (ho : Odd (m-l)) :
    c l = 0 := by
  have he := basis_unique (show 0 < (D-3)/2 by linarith) (m+1)
    (fun i => (-1:ℝ)^i * c i) (fun i => (-1:ℝ)^m * c i) (by
      intro x
      have hp := (residue_shape (m+lam) m).2.2 x
      rw [residue_eval, residue_eval, hc, hc, mul_sum] at hp
      simp_rw [basis_parity] at hp
      convert hp using 1
      · apply sum_congr rfl
        intro i _
        ring
      · apply sum_congr rfl
        intro i _
        ring) l hl
  have hpow : (-1:ℝ)^m = -(-1:ℝ)^l := by
    conv => lhs; rw [← Nat.sub_add_cancel (show l ≤ m by omega), pow_add, ho.neg_one_pow]
    ring
  rw [hpow] at he
  exact (mul_eq_zero.mp (show (-1:ℝ)^l * c l = 0 by linarith)).resolve_left (by simp)


/-- The Pochhammer residue is a positive multiple of the monic product.
Its monic normalization has a unique expansion on the spin range, vanishing off parity. -/
theorem planar_expansion (lam D : ℝ) (n : ℕ) (hlam : 0 < lam) (hD : 3 < D) (hn : 1 ≤ n) :
    (∃ A : ℝ, 0 < A ∧ ∀ x : ℝ,
      let μ := ((n : ℝ) + lam - 1) / lam
      let t := -μ * (1 - x) / 2
      (∏ j ∈ Finset.range (n - 1), ((1 + lam) / 2 + lam * t + j)) /
        (∏ j ∈ Finset.range (n - 1), ((1 + 3 * lam) / 2 + j)) = A * planarP lam n x) ∧
    ∃ c : ℕ → ℝ, IsCoeffs lam D n c ∧
      (∀ d : ℕ → ℝ, IsCoeffs lam D n d → ∀ l : ℕ, l < n → d l = c l) ∧
      (∀ l : ℕ, l < n → Odd (n - 1 - l) → c l = 0) := by
  obtain _|m := n
  · omega
  constructor
  · let d := (m:ℝ) + lam
    let b := ∏ j ∈ range m, ((1 + 3 * lam) / 2 + j)
    have hd : 0 < d := by unfold d; positivity
    have hb : 0 < b := prod_pos fun _ _ => by positivity
    refine ⟨(d/2)^m / b, by positivity, fun x => ?_⟩
    simp only [planarP, Nat.add_sub_cancel]
    have hpow : (d/2)^m = ∏ _i ∈ range m, d/2 := by rw [prod_const, card_range]
    rw [div_mul_eq_mul_div, hpow, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast
    rw [add_sub_cancel_right]
    change _ = d/2 * (x + _ / d)
    field_simp
    unfold d
    ring
  · obtain ⟨c,hc⟩ := basis_span (show 0 < (D-3)/2 by linarith) (m+1)
      (residue (m+lam) m) (fun j hj => (residue_shape _ _).2.1 j hj)
    have h : IsCoeffs lam D (m+1) c := expansion_identity.mpr hc
    exact ⟨c,h,fun _ hd => unique_expansion hD hd h, odd_zero hD h⟩

end CriticalDimensionCheungHillmanRemmenPlanar
