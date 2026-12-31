module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep
public import CriticalDimensionCheungHillmanRemmenPlanar.ThreeRows

/-!
# Correctness of the scaled path recurrence
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing
open Finset

theorem sweep_identity (D f g : ℕ → ℝ) (n : ℕ)
    (hf : ∀ i < n, f i = (∏ j ∈ range (i+1), D j) * g i) :
    sweep Nat.cast D f n = (∏ j ∈ range n, D j) * ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep,ih (fun i hi => hf i (by omega)),hf n (by omega),prod_range_succ,sum_range_succ]
    ring

/-- Factorial weight of a displacement j in the recurrence. -/
def zetaRow (j : ℕ) : ℝ := 2^(2*(j+1)-1) / (Nat.factorial (2*(j+1)) : ℝ)

theorem clear_step (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
    (scaledStep 15015 j:ℝ) = (15015:ℝ)^j * zetaRow j := by
  interval_cases j <;> norm_num [scaledStep,zetaRow,Nat.factorial]

theorem paths_scaled {S : ℕ} (D F : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (C : ℕ → ℕ → ℝ)
    (w : ℕ) (hw : ∀ j : ℕ, 1 ≤ j → j < w → (scaledStep S j:ℝ) = (S:ℝ)^j * zetaRow j)
    (hc : ∀ u < w, ∀ j, u < j → j < w →
      zetaRow (j-u) * M u j = D u * C u j)
    (hf : F 0 = 1)
    (hs : ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d) :
    ∀ i d, d ≤ i → d < w →
      paths Nat.cast S D M i d = (∏ j ∈ range d, D j) * ((S:ℝ)^d * F d) := by
  intro i
  induction i with
  | zero =>
    intro d hd _
    rw [show d = 0 by omega]
    simp [paths,hf]
  | succ i ih =>
    rintro (_|d) hd hw'
    · simp [paths,hf]
    rw [paths,hs (d+1) (by omega) hw',mul_sum]
    apply sweep_identity
    intro u hu
    rw [ih u (by omega) (by omega),hw _ (by omega) (by omega),prod_range_succ]
    have he := hc u (by omega) (d+1) hu hw'
    calc
      _ = (∏ j ∈ range u, D j) * ((S:ℝ)^u * (S:ℝ)^(d+1-u)) * F u *
          (zetaRow (d+1-u) * M u (d+1:ℕ)) := by ring
      _ = _ := by rw [he,← pow_add,Nat.add_sub_of_le hu.le]; ring

theorem factors_identity (R u : ℕ) (hu : u ≤ R) :
    factors Nat.cast (R:ℝ) u * zetaRow R = (2:ℝ)^u * zetaRow (R-u) := by
  induction u with
  | zero => simp [factors]
  | succ u ih =>
    have he : zetaRow (R-(u+1)) =
        (((R-(u+1):ℕ):ℝ)+2)*(2*((R-(u+1):ℕ):ℝ)+3)/2*zetaRow (R-u) := by
      simpa only [zetaRow,show R-(u+1)+1 = R-u by omega] using step_factor (R-(u+1))
    rw [he, Nat.cast_sub hu]
    push_cast
    rw [factors, pow_succ]
    push_cast
    linear_combination ((R:ℝ)+1-u)*(2*R+1-2*u) * ih (by omega)

theorem numerator_scaled {S : ℕ} (hS : 0 < S) (D F : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (C : ℕ → ℕ → ℝ)
    (w R : ℕ) (hw : ∀ j : ℕ, 1 ≤ j → j < w → (scaledStep S j:ℝ) = (S:ℝ)^j * zetaRow j) (hr : w ≤ R)
    (hd : ∀ u < w, 0 < D u)
    (hc : ∀ u < w, ∀ j, u < j → j ≤ R →
      zetaRow (j-u) * M u j = D u * C u j)
    (hf : F 0 = 1)
    (hs : ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d)
    (hp : 0 < numerator Nat.cast S w D M R) :
    0 < ∑ u ∈ range w, F u * C u R := by
  have hz (i : ℕ) : 0 < zetaRow i := by unfold zetaRow; positivity
  have hi : numerator Nat.cast S w D M R =
      (∏ j ∈ range w, D j) * ((2*(S:ℝ))^(w-1) / zetaRow R *
        ∑ u ∈ range w, F u * C u R) := by
    unfold numerator
    rw [mul_sum]
    apply sweep_identity
    intro u hu
    rw [paths_scaled D F M C w hw (fun i hi j hj hj' => hc i hi j hj (by omega))
      hf hs w u hu.le hu,prod_range_succ]
    have he := hc u hu R (by omega) le_rfl
    have he' := factors_identity R u (by omega)
    have he'' : (2*(S:ℝ))^(w-1) = (2:ℝ)^u * (S:ℝ)^u * (2*(S:ℝ))^(w-1-u) := by
      rw [← mul_pow,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [he'']
    norm_num only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    apply mul_right_cancel₀ (hz R).ne'
    calc
      _ = (∏ j ∈ range u, D j) * ((S:ℝ)^u * F u) * (2*(S:ℝ))^(w-1-u) *
          (factors Nat.cast (R:ℝ) u * zetaRow R) * M u R := by ring
      _ = (∏ j ∈ range u, D j) * ((S:ℝ)^u * F u) * (2*(S:ℝ))^(w-1-u) *
          2^u * (D u * C u R) := by rw [he',← he]; ring
      _ = _ := by have := hz R; field_simp
  rw [hi] at hp
  have hd' := prod_pos (s := range w) (f := D) (fun i hi => hd i (mem_range.mp hi))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hd'.le)
    (div_pos (by positivity) (hz R)).le

theorem paths_identity (D F : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (C : ℕ → ℕ → ℝ)
    (w : ℕ) (hw : w ≤ 6)
    (hc : ∀ u < w, ∀ j, u < j → j < w →
      zetaRow (j-u) * M u j = D u * C u j)
    (hf : F 0 = 1)
    (hs : ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d) :
    ∀ i d, d ≤ i → d < w →
      paths Nat.cast 15015 D M i d = (∏ j ∈ range d, D j) * ((15015:ℝ)^d * F d) :=
  paths_scaled (S:=15015) D F M C w (fun j hj hj' => clear_step j hj (by omega)) hc hf hs

theorem numerator_positive (D F : ℕ → ℝ) (M : ℕ → ℝ → ℝ) (C : ℕ → ℕ → ℝ)
    (w R : ℕ) (hw : w ≤ 6) (hr : w ≤ R)
    (hd : ∀ u < w, 0 < D u)
    (hc : ∀ u < w, ∀ j, u < j → j ≤ R →
      zetaRow (j-u) * M u j = D u * C u j)
    (hf : F 0 = 1)
    (hs : ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d)
    (hp : 0 < numerator Nat.cast 15015 w D M R) :
    0 < ∑ u ∈ range w, F u * C u R :=
  numerator_scaled (by decide : 0 < 15015) D F M C w R
    (fun j hj hj' => clear_step j hj (by omega)) hr hd hc hf hs hp

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
