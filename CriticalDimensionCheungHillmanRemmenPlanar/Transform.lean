module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Normalization
public import CriticalDimensionCheungHillmanRemmenPlanar.Box

/-!
# Transfer of integer inequalities to formal series
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

open PowerSeries Real Finset

theorem inv_tilt_coeff (a : ℝ) (n j : ℕ) :
    coeff j ((tilt a)⁻¹^(n+1)) = (-a)^j * ((n+j).choose j : ℝ) := by
  have hu := PowerSeries.mul_inv_cancel (tilt a) (tilt_nonzero a)
  induction n generalizing j with
  | zero =>
    rw [pow_one]
    induction j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,tilt]
    | succ j ih =>
      have he := tilted_succ a (tilt a)⁻¹ j
      rw [hu,coeff_one,ite_eq_right (by omega),ih] at he
      simp at he ⊢
      rw [pow_succ]
      linarith
  | succ n ih =>
    induction j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,tilt]
    | succ j hj =>
      have he := tilted_succ a ((tilt a)⁻¹^(n+1+1)) j
      rw [show tilt a * (tilt a)⁻¹^(n+1+1) = (tilt a)⁻¹^(n+1) by
        rw [pow_succ',← mul_assoc,hu,one_mul],ih,hj] at he
      rw [show n.succ+j.succ=(n+1+j)+1 by omega,Nat.choose_succ_succ',
        Nat.cast_add]
      simp only [show n+1+j=n+j.succ by omega, Nat.succ_eq_add_one] at he ⊢
      rw [pow_succ (-a) j] at he ⊢
      linarith

/-- The unscaled polynomial multiplier, as a power series. -/
def poly (h : ℕ) (p : List ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun j => (p[j]?.getD 0 : ℕ) * slope h ^ j

theorem convolve_eq {h k j : ℕ} (hh : 0 < h) (hj : j ≤ k+7)
    (p : List ℕ) (t q d : ℝ) :
    slope h ^ j * value (convolve h k p j) t q d =
      mass h k * coeff j (poly h p * normColumn (slope h) t ((3+√3)*t) d q 0) := by
  rw [convolve,value_accumulate,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  dsimp only [poly]
  rw [value_times,atIndex_eq,coeff_mk,Int.cast_natCast]
  have he := raw_eq (k:=k) hh (show j-i ≤ k+7 by omega) t q d
  rw [show slope h^j=slope h^i*slope h^(j-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  linear_combination slope h^i * ((p[i]?.getD 0 : ℕ):ℝ) * he

theorem test_eq {h k j : ℕ} (hh : 0 < h) (hj : j ≤ k+2)
    (p : List ℕ) (t q d : ℝ) :
    slope h ^ j * value (testForm h k p j) t q d =
      mass h k * coeff j ((tilt (slope h))⁻¹^(k+3-j) *
        (poly h p * normColumn (slope h) t ((3+√3)*t) d q 0)) := by
  rw [testForm,ite_eq_left hj,value_accumulate,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [value_times,atIndex_eq,show k+3-j=k+2-j+1 by omega,inv_tilt_coeff,
    Nat.mul_comm i.factorial,← Nat.add_choose]
  push_cast
  have he := convolve_eq (k:=k) hh (show j-i ≤ k+7 by omega) p t q d
  rw [show slope h^j=slope h^i*slope h^(j-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)],
    neg_eq_neg_one_mul (slope h),mul_pow]
  linear_combination (-1:ℝ)^i*slope h^i*((k+2-j+i).choose i : ℝ)*he

theorem everyRow_spec {f : ℕ → Bool} {m : ℕ} (hs : everyRow f m = true)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m) : f j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [everyRow,Bool.and_eq_true] at hs
    rcases hj'.eq_or_lt with rfl|h
    · exact hs.2
    exact ih hs.1 (by omega)

theorem check_spec {h k : ℕ} {p : List ℕ} {ex : Bool} {l u v z y r : ℤ} {t q d : ℝ}
    (hh : 0 < h)
    (hl : (l:ℝ) ≤ t*scale) (hu : t*scale ≤ u) (ht : 0 < t)
    (hv : (v:ℝ) ≤ q*scale) (hz : q*scale ≤ z)
    (hy : (y:ℝ) ≤ d*scale) (hr : d*scale ≤ r) (hy' : 0 ≤ y) (hd : d < 1)
    (hc : check h k p ex l u v z y r = true) :
    ∃ m P, rowChecks (slope h) t ((3+√3)*t) d q 0 m P := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hpos (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ k+7) :
      0 < slope h ^ j * value (testForm h k p j) t q d := by
    refine mul_pos (by unfold slope; positivity)
      (box_pos hl hu ht hv hz hy hr hy' hd ?_ (everyRow_spec hc.2 j hj hj'))
    split
    · unfold factor
      positivity
    · exact le_rfl
  refine ⟨k,poly h p,?_,?_,?_,?_,?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply,poly,coeff_mk,pow_zero,mul_one]
    exact_mod_cast hc.1.1
  · intro j
    rw [poly,coeff_mk]
    unfold slope
    positivity
  · intro j hj
    have := hc.1.2
    simp [poly,List.getElem?_eq_none (show p.length ≤ j by omega)]
  · intro j hj hj'
    have he := hpos j hj (by omega)
    rw [test_eq hh hj'] at he
    rw [mul_zero,add_zero]
    exact pos_of_mul_pos_right he (by positivity)
  intro j hj hj'
  have he := hpos j (by omega) hj'
  rw [testForm,ite_eq_right (by omega),convolve_eq hh hj'] at he
  exact pos_of_mul_pos_right he (by positivity)

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
