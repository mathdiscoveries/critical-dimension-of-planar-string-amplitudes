module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Transform
public import CriticalDimensionCheungHillmanRemmenPlanar.RowLimit

/-!
# Combining rational boxes at a fixed tilt
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

open Real

def covered (h : ℕ) (l u v z y r : ℤ) : Prop :=
  ∀ t q d : ℝ, 0 < t → d < 1 → q+d ≤ 1 →
    (l:ℝ) ≤ t*scale → t*scale ≤ u → (v:ℝ) ≤ q*scale → q*scale ≤ z →
    (y:ℝ) ≤ d*scale → d*scale ≤ r →
    ∃ m P, rowChecks (slope h) t ((3+√3)*t) d q 0 m P

variable {h k : ℕ} {l u v z y r : ℤ}

theorem from_test {p : List ℕ} {ex : Bool} (hc : check h k p ex l u v z y r = true)
    (hh : 0 < h) (hy' : 0 ≤ y) : covered h l u v z y r :=
  fun _ _ _ ht hd _ hl hu hv hz hy hr => check_spec hh hl hu ht hv hz hy hr hy' hd hc

theorem vacant (hvy : scale < v+y) : covered h l u v z y r := by
  intro t q d ht hd hqd hl hu hv hz hy hr
  have hh : (scale:ℝ) < v+(y:ℝ) := by exact_mod_cast hvy
  linarith [mul_le_mul_of_nonneg_right hqd scale_pos.le]

theorem splitT (m : ℤ) (ha : covered h l m v z y r) (hb : covered h m u v z y r) :
    covered h l u v z y r := by
  intro t q d ht hd hqd hl hu hv hz hy hr
  rcases le_total (t*scale) (m:ℝ) with hm|hm
  · exact ha _ _ _ ht hd hqd hl hm hv hz hy hr
  exact hb _ _ _ ht hd hqd hm hu hv hz hy hr

theorem splitQ (m : ℤ) (ha : covered h l u v m y r) (hb : covered h l u m z y r) :
    covered h l u v z y r := by
  intro t q d ht hd hqd hl hu hv hz hy hr
  rcases le_total (q*scale) (m:ℝ) with hm|hm
  · exact ha _ _ _ ht hd hqd hl hu hv hm hy hr
  exact hb _ _ _ ht hd hqd hl hu hm hz hy hr

theorem splitD (m : ℤ) (ha : covered h l u v z y m) (hb : covered h l u v z m r) :
    covered h l u v z y r := by
  intro t q d ht hd hqd hl hu hv hz hy hr
  rcases le_total (d*scale) (m:ℝ) with hm|hm
  · exact ha _ _ _ ht hd hqd hl hu hv hz hy hm
  exact hb _ _ _ ht hd hqd hl hu hv hz hm hr

def interval (l u : ℤ) : Prop :=
  ∀ t : ℝ, 0 < t → (l:ℝ) ≤ t*scale → t*scale ≤ u → ∀ d : ℝ, 0 ≤ d → d < 1 →
    ∃ a : ℝ, 0 ≤ a ∧ ∀ q : ℝ, 0 ≤ q → q+d ≤ 1 →
      ∃ k P, rowChecks a t ((3+√3)*t) d q 0 k P

theorem full (hc : covered h l u 0 scale 0 scale) : interval l u := by
  intro t ht hl hu d hd hd'
  refine ⟨slope h,by unfold slope; positivity,?_⟩
  intro q hq hqd
  exact hc t q d ht hd' hqd hl hu (by rw [Int.cast_zero]; exact mul_nonneg hq scale_pos.le)
    (by simpa using mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith) scale_pos.le)
    (by rw [Int.cast_zero]; exact mul_nonneg hd scale_pos.le)
    (by simpa using mul_le_mul_of_nonneg_right hd'.le scale_pos.le)

theorem join {m : ℤ} (ha : interval l m) (hb : interval m u) : interval l u := by
  intro t ht hl hu
  rcases le_total (t*scale) (m:ℝ) with hm|hm
  · exact ha t ht hl hm
  exact hb t ht hm hu

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
