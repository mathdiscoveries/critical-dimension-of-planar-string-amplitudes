module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.ScaledRows

/-!
# Limiting recurrence at fixed depth

At the level-specific dimension the even rows retain a step of length
two. The odd rows also see the first and third preceding coefficients.
The resulting ratio between consecutive odd and even limits is affine.
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

theorem far_entry (p g : ℕ) (L B k : ℝ) (hg : g+4 ≤ p) :
    scaledEntry 2 p g L 0 B k = 0 := by
  simp [scaledEntry,normalizedWeight,zero_pow (by omega : p/2-g/2 ≠ 0),
    zero_pow (by omega : p/2-g/2-1 ≠ 0)]

set_option maxHeartbeats 1200000 in
theorem even_entries (q : ℕ) (L B k : ℝ) (hk : 3*k^2=2*B) (v : ℕ → ℝ) :
    ∑ g ∈ range (2*q+2), scaledEntry 2 (2*q+2) g L 0 B k*v g =
      (2*B-5)/45*v (2*q) := by
  rw [sum_range_succ,sum_range_succ]
  have hz (g : ℕ) (hg : g ∈ range (2*q)) :
      scaledEntry 2 (2*q+2) g L 0 B k*v g = 0 := by
    have h := mem_range.mp hg
    simp [scaledEntry,normalizedWeight,zero_pow (by omega : q+1-g/2 ≠ 0),
      zero_pow (by omega : q+1-g/2-1 ≠ 0)]
  rw [sum_eq_zero hz,zero_add]
  have he (g : ℕ) (hg : 2*q ≤ g) (hg' : g ≤ 2*q+1) :
      scaledEntry 2 (2*q+2) g L 0 B k =
      if g = 2*q then (2*B-5)/45 else 0 := by
    have : (2*q+2)/2-g/2 = 1 := by omega
    unfold scaledEntry normalizedWeight
    dsimp only
    rw [this]
    split
    · subst g
      rw [show 2*q+2+1-2*q=3 by omega]
      norm_num [Nat.factorial]
      linarith
    · rw [show g=2*q+1 by omega,show 2*q+2+1-(2*q+1)=2 by omega]
      norm_num [Nat.factorial]
      linarith
  simp [he (2*q) le_rfl (by omega),he (2*q+1) (by omega) le_rfl]

set_option maxHeartbeats 1200000 in
theorem odd_entries (q : ℕ) (L B k : ℝ) (hk : 3*k^2=2*B) (v : ℕ → ℝ) :
    ∑ g ∈ range (2*q+3), scaledEntry 2 (2*q+3) g L 0 B k*v g =
      (10*B-21)/945*v (2*q) + (2*B-5)/45*v (2*q+1) +
      (4/3)*(L-1-2*(q+1:ℝ)*(B+1))*v (2*q+2) := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,
    sum_eq_zero (fun g hg => show scaledEntry 2 (2*q+3) g L 0 B k*v g = 0 from
      mul_eq_zero_of_left (far_entry _ _ _ _ _ (by have := mem_range.mp hg; omega)) _),zero_add]
  have he : scaledEntry 2 (2*q+3) (2*q) L 0 B k = (10*B-21)/945 := by
    unfold scaledEntry normalizedWeight
    rw [show 2*q+3+1-2*q=4 by omega,show (2*q+3)/2-(2*q)/2=1 by omega]
    norm_num [Nat.factorial]
    linarith
  have hf : scaledEntry 2 (2*q+3) (2*q+1) L 0 B k = (2*B-5)/45 := by
    unfold scaledEntry normalizedWeight
    rw [show 2*q+3+1-(2*q+1)=3 by omega,show (2*q+3)/2-(2*q+1)/2=1 by omega]
    norm_num [Nat.factorial]
    linarith
  have hi : scaledEntry 2 (2*q+3) (2*q+2) L 0 B k =
      (4/3)*(L-1-2*(q+1:ℝ)*(B+1)) := by
    unfold scaledEntry normalizedWeight
    rw [show 2*q+3+1-(2*q+2)=2 by omega,show (2*q+3)/2-(2*q+2)/2=0 by omega]
    norm_num [Nat.factorial]
    linarith
  rw [he,hf,hi]

/-- Even part of the solution of the limiting system. -/
def evenTerm (B : ℝ) (q : ℕ) : ℝ :=
  ((2*B-5)/45/(8*B))^q / (Nat.factorial q : ℝ)

/-- Ratio of the term of index 2q+1 to that of index 2q. -/
def oddRatio (L B : ℝ) (q : ℕ) : ℝ :=
  (L-1)/(3*B)+q*(-2*(B+1)/(9*B)+2*((10*B-21)/945)/(3*((2*B-5)/45)))

/-- The normalized limits of all rows in the case d = 2. -/
def pairTerm (L B : ℝ) (p : ℕ) : ℝ :=
  if p % 2 = 0 then evenTerm B (p/2) else evenTerm B (p/2)*oddRatio L B (p/2)

theorem pair_even (L B : ℝ) (q : ℕ) : pairTerm L B (2*q) = evenTerm B q := by
  simp [pairTerm]

theorem pair_odd (L B : ℝ) (q : ℕ) :
    pairTerm L B (2*q+1) = evenTerm B q*oddRatio L B q := by
  unfold pairTerm
  rw [ite_eq_right (by omega),show (2*q+1)/2=q by omega]

theorem pair_positive {L : ℕ} (hL : 2 ≤ L) {B : ℝ} (hb : 3 ≤ B) (hu : B ≤ 5) :
    0 < pairTerm L B L := by
  have hB : 0 < B := by linarith
  have hm : 0 < 2*B-5 := by linarith
  have he : 0 < evenTerm B (L/2) := by unfold evenTerm; positivity
  unfold pairTerm
  split
  · exact he
  rename_i h
  have hl : (L:ℝ) = 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast (show L=2*(L/2)+1 by omega)
  have hq : 0 < ((L/2:ℕ):ℝ) := by exact_mod_cast (show 0 < L/2 by omega)
  refine mul_pos he ?_
  unfold oddRatio
  rw [hl]
  have hr : 0 < 2/(3*B)+(-2*(B+1)/(9*B)+2*((10*B-21)/945)/(3*((2*B-5)/45))) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
  convert mul_pos hq hr using 1
  ring

set_option maxHeartbeats 1200000 in
theorem pair_rows {B k : ℝ} (hB : 3 ≤ B) (hk : 3*k^2=2*B) (L : ℝ)
    (p : ℕ) (hp : 0 < p) :
    4*p*B*pairTerm L B p =
      ∑ g ∈ range p, scaledEntry 2 p g L 0 B k*pairTerm L B g := by
  have hb : 0 < B := by linarith
  have hm : 0 < 2*B-5 := by linarith
  by_cases h : p = 1
  · subst p
    norm_num [pairTerm,evenTerm,oddRatio,scaledEntry,normalizedWeight,Nat.factorial]
    field_simp
    linarith
  obtain ⟨q,hq⟩ : ∃ q : ℕ, p=2*q+2 ∨ p=2*q+3 := ⟨p/2-1,by omega⟩
  rcases hq with rfl|rfl
  · rw [even_entries q L B k hk,show 2*q+2=2*(q+1) by omega,pair_even,pair_even]
    unfold evenTerm
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [odd_entries q L B k hk,show 2*q+3=2*(q+1)+1 by omega,show 2*q+2=2*(q+1) by omega,
    pair_odd,pair_even,pair_odd,pair_even]
  have hs : evenTerm B (q+1) = evenTerm B q*((2*B-5)/45)/(8*B*(q+1)) := by
    unfold evenTerm
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
  rw [hs]
  unfold oddRatio
  push_cast
  field_simp
  ring

end CriticalDimensionCheungHillmanRemmenPlanar
