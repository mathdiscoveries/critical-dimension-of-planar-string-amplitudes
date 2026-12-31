module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Error
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination

/-!
# Sharp failure interval for the reciprocal estimate
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

/-- Factor out two roots. The third one lies beyond the range of interest. -/
theorem cubic_sign {a b : ℝ} (ha : 4*a*(3-a)^2 = 3) (hb : 4*b*(3-b)^2 = 3)
    (hab : a < b) (h : a+b < 3) (t : ℝ) (ht : t < 3) :
    (3 ≤ 4*t*(3-t)^2 ↔ a ≤ t ∧ t ≤ b) ∧
    (3 = 4*t*(3-t)^2 ↔ t = a ∨ t = b) ∧
    (3 < 4*t*(3-t)^2 ↔ a < t ∧ t < b) := by
  have hh : (a-b) * (a^2 + a*b + b^2 - 6*(a+b) + 9) = 0 := by
    linear_combination ha/4 - hb/4
  have he := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hab.ne)
  have hf : 4*t*(3-t)^2 - 3 = (t-a)*(b-t)*(4*(6-a-b-t)) := by
    linear_combination ha + 4*(t-a)*he
  have hp : 0 < 4*(6-a-b-t) := by linarith
  rw [← sub_nonneg, eq_comm (a := (3:ℝ)), ← sub_eq_zero, ← sub_pos, hf,
    mul_nonneg_iff_of_pos_right hp, mul_eq_zero, or_iff_left hp.ne',
    mul_pos_iff_of_pos_right hp, mul_nonneg_iff, mul_eq_zero, mul_pos_iff]
  simp only [sub_nonneg, sub_nonpos, sub_pos, sub_neg, sub_eq_zero]
  grind

theorem sqrt_enclosure :
    1.7320508 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7320509 ∧
    2.41421 < 1 + Real.sqrt 2 ∧ 1 + Real.sqrt 2 < 2.41422 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have g2 := Real.sqrt_nonneg 2
  have g3 := Real.sqrt_nonneg 3
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

/-- For λ > 1 the weaker strict estimate fails on precisely one closed
interval. The two cubic roots give its endpoints and equality cases. -/
theorem planar_error_sharp :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < Real.sqrt 6 ∧
      (∀ t : ℝ, 0 < t → t < Real.sqrt 6 → (4 * t * (3 - t)^2 = 3 ↔ t = a ∨ t = b)) ∧
      a ∈ Set.Ioo 0.08847 0.08848 ∧ b ∈ Set.Ioo 2.44629 2.44630 ∧
      1 + a / Real.sqrt 3 ∈ Set.Ioo 1.05108 1.05109 ∧
      1 + b / Real.sqrt 3 ∈ Set.Ioo 2.41237 2.41238 ∧
      1 + Real.sqrt 2 ∈ Set.Ioo 2.41421 2.41422 ∧
      ∀ lam : ℝ, 1 < lam →
        let lo := 1 + a / Real.sqrt 3
        let hi := 1 + b / Real.sqrt 3
        let bound := 1 / (4 * Real.sqrt 3 * (lam - 1))
        (bound ≤ epsilon lam ↔ lo ≤ lam ∧ lam ≤ hi) ∧
        (bound = epsilon lam ↔ lam = lo ∨ lam = hi) ∧
        (bound < epsilon lam ↔ lo < lam ∧ lam < hi) := by
  let f := fun t : ℝ => 4*t*(3-t)^2
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨a,⟨al,au⟩,ha⟩ := intermediate_value_Icc
    (show (0.0884749:ℝ) ≤ 0.0884750 by norm_num) hc.continuousOn
    (show (3:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [f])
  obtain ⟨b,⟨bl,bu⟩,hb⟩ := intermediate_value_Icc'
    (show (2.4462982:ℝ) ≤ 2.4462983 by norm_num) hc.continuousOn
    (show (3:ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num [f])
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have h6p := Real.sqrt_nonneg 6
  have h6u : Real.sqrt 6 < 3 := by nlinarith
  have hab : a < b := by linarith
  have hs := cubic_sign ha hb hab (by linarith)
  obtain ⟨hl, hu, rl, ru⟩ := sqrt_enclosure
  have hr : 0 < Real.sqrt 3 := by positivity
  have ha' : 1+a/Real.sqrt 3 ∈ Set.Ioo 1.05108 1.05109 := by
    constructor
    · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hr]; linarith
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hr]; linarith
  have hb' : 1+b/Real.sqrt 3 ∈ Set.Ioo 2.41237 2.41238 := by
    constructor
    · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hr]; linarith
    · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hr]; linarith
  refine ⟨a,b,by linarith,hab,by nlinarith,fun t _ ht => ?_,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,ha',hb',⟨rl,ru⟩,?_⟩
  · exact eq_comm.trans (hs t (ht.trans h6u)).2.1
  intro lam hlam
  dsimp only
  rcases lt_or_ge lam (1+Real.sqrt 2) with h|h
  · let t := Real.sqrt 3 * (lam-1)
    have ht : 0 < t := mul_pos hr (by linarith)
    have ht3 : t < 3 := by
      unfold t
      nlinarith
    have he : 12*t*(epsilon lam - 1/(4*Real.sqrt 3*(lam-1))) = 4*t*(3-t)^2 - 3 := by
      rw [(planar_error_small.1 lam hlam h).2.1, mul_assoc 4]
      change 12*t*((3-t)^2/3 - 1/(4*t)) = _
      field_simp
      ring
    have e1 : t - a = Real.sqrt 3 * (lam - (1+a/Real.sqrt 3)) := by
      unfold t; field_simp; ring
    have e2 : b - t = Real.sqrt 3 * ((1+b/Real.sqrt 3) - lam) := by
      unfold t; field_simp; ring
    have p : 0 < 12*t := by positivity
    obtain ⟨s1,s2,s3⟩ := hs t ht3
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left p, he, sub_nonneg, s1,
      eq_comm (b := epsilon lam), ← sub_eq_zero, ← mul_eq_zero_iff_left p.ne', he, sub_eq_zero,
      eq_comm (b := (3:ℝ)), s2, ← sub_pos, ← mul_pos_iff_of_pos_left p, he, sub_pos, s3]
    refine ⟨and_congr ?_ ?_, or_congr ?_ ?_, and_congr ?_ ?_⟩
    · rw [← sub_nonneg, e1, mul_nonneg_iff_of_pos_left hr, sub_nonneg]
    · rw [← sub_nonneg, e2, mul_nonneg_iff_of_pos_left hr, sub_nonneg]
    · rw [← sub_eq_zero, e1, mul_eq_zero_iff_left hr.ne', sub_eq_zero]
    · rw [eq_comm, ← sub_eq_zero, e2, mul_eq_zero_iff_left hr.ne', sub_eq_zero, eq_comm]
    · rw [← sub_pos, e1, mul_pos_iff_of_pos_left hr, sub_pos]
    · rw [← sub_pos, e2, mul_pos_iff_of_pos_left hr, sub_pos]
  · have hg := (planar_error_bounds lam h).2.1.trans_lt (planar_error_bounds lam h).2.2.1
    have h1 := ha'.2
    have h2 := hb'.2
    refine ⟨?_,?_,?_⟩ <;> constructor <;> intro g <;> first | linarith | rcases g with g|g <;> linarith

end CriticalDimensionCheungHillmanRemmenPlanar
