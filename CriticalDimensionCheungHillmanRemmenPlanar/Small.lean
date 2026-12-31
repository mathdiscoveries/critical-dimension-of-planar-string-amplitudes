module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.StripIdentity
public import CriticalDimensionCheungHillmanRemmenPlanar.ThreeRows
public import CriticalDimensionCheungHillmanRemmenPlanar.Assembly

/-!
# Attainment and the sign classification through λ = 3/2
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- Use the three-row identity in the exact recurrence. -/
theorem initial_strict {a : ℝ} (ha : 0 < a) (hu : a ≤ 3/2)
    (l L : ℕ) (hL : 3 ≤ L) (c : ℕ → ℝ)
    (hc : IsCoeffs a (Fcrit a) (l+2*L+1) c) : 0 < c l := by
  have he := candidate_quadratic ha (by linarith)
  have hd : Fcrit a ≤ 3*a+5+4*(3:ℕ) := by rw [he]; norm_num; nlinarith
  have h := exit_test ha (candidate_gt_three ha) l L 3 (by decide) hL (.inr hd) hc
  let b := (Fcrit a-3)/2+l+1
  let n := l+2*L+1
  let κ := ((l+2*L:ℕ):ℝ)+a
  let C := fun u R : ℕ =>
    let p := L-u
    let g := L-R
    (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
      recWeight n b κ g (p+1-(g:ℝ)) / (4*p*(p+b-1))
  let D := fun u : ℕ => 4*((L:ℝ)-u)*((L:ℝ)-u+b-1)
  let M := fun u R : ℕ => recWeight n b κ ((L:ℝ)-R) ((R:ℝ)-u+1)
  have hb : b = (l:ℝ)+(a+2)^2/2 := by unfold b; rw [he]; ring
  have hD (u : ℕ) (hu' : u < 3) : 0 < D u := by
    unfold D
    have h1 : (u:ℝ)+1 ≤ L := by exact_mod_cast (show u+1 ≤ L by omega)
    have h2 : 0 < b := by unfold b; linarith [candidate_gt_three ha,Nat.cast_nonneg (α:=ℝ) l]
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hp (R : ℕ) (hr : 3 ≤ R) (hr' : R ≤ L) :
      0 < C 0 R+C 0 1*C 1 R+(C 0 2+C 0 1*C 1 2)*C 2 R := by
    apply three_rows M D hD R hr C
    · intro u hu' j hj hj'
      dsimp only [C,D,M]
      rw [show L-u+1-(L-j) = j-u+1 by omega,
        Nat.cast_sub (by omega : u ≤ L),Nat.cast_sub (by omega : j ≤ L),
        show (L:ℝ)-u+1-((L:ℝ)-j) = (j:ℝ)-u+1 by ring]
    · have h' := strip_positive ha hu (Nat.cast_nonneg (α:=ℝ) l)
        (show (3:ℝ) ≤ R by exact_mod_cast hr) (show (R:ℝ) ≤ L by exact_mod_cast hr')
      dsimp only [M,D]
      rw [hb,show (n:ℝ) = l+2*(L:ℝ)+1 by unfold n; push_cast; ring,
        show κ = (l:ℝ)+2*L+1+a-1 by unfold κ; push_cast; ring]
      push_cast
      exact h'
  let F : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then C 0 1 else C 0 2+C 0 1*C 1 2
  apply h F rfl
  · intro j hj hj'
    change F j = ∑ u ∈ range j, F u * C u j
    interval_cases j <;> norm_num [F,sum_range_succ]
  · intro R hr hr'
    change 0 ≤ ∑ u ∈ range 3, F u * C u R
    simpa [F,sum_range_succ] using (hp R hr hr').le
  change 0 < ∑ u ∈ range 3, F u * C u L
  simpa [F,sum_range_succ] using hp L hL le_rfl

/-- The first parameter interval in the quadratic law. -/
theorem initial_dimension {a : ℝ} (ha : 0 < a) (hu : a ≤ 3/2) :
    IsLUB (goodDims a) (Fcrit a) ∧ sSup (goodDims a) = (a+2)^2+1 := by
  have h := (classification ha (initial_strict ha hu)).1
  exact ⟨h,(h.csSup_eq ⟨_,(planar_global_bounds a ha).1⟩).trans
    (candidate_quadratic ha (by linarith))⟩

theorem superstring_dimension : sSup (goodDims 1) = 10 := by
  rw [(initial_dimension (by norm_num : (0:ℝ) < 1) (by norm_num)).2]
  norm_num

end CriticalDimensionCheungHillmanRemmenPlanar
