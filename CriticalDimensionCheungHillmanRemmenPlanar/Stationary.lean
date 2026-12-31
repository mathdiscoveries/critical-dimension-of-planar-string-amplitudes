module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.WaveSlope

/-!
# First positive stationary point from a real slope crossing
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open scoped ComplexConjugate

theorem stationary_iff {H : ℂ → ℂ} {W z : ℂ} (hz : z ≠ 0)
    (hd : HasDerivAt H (W*H z) z) {L : ℕ} (hL : 2 ≤ L) :
    HasDerivAt (fun v : ℂ => H v / v^L) 0 z ↔ (z*W - L)*H z = 0 := by
  have h := hd.fun_div ((hasDerivAt_id' z).pow L) (pow_ne_zero L hz)
  have he : (W*H z*z^L - H z*((L:ℂ)*z^(L-1)*1))/(z^L)^2 =
      ((z*W - L)*H z)*z^(L-1)/(z^L)^2 := by
    congr 1
    have hp : z^(L-1)*z = z^L := by rw [← pow_succ,show L-1+1=L by omega]
    linear_combination -W*H z * hp
  simp only [Pi.pow_apply] at h
  rw [he] at h
  have hz' : (z^L)^2 ≠ 0 := by positivity
  constructor
  · intro hu
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp (h.unique hu)).resolve_right hz')).resolve_right
      (pow_ne_zero _ hz)
  · intro hu
    simpa only [hu,zero_mul,zero_div] using h

theorem first_stationary {H W : ℂ → ℂ} {r : ℝ} {L : ℕ} (hL : 2 ≤ L) (hr : 0 < r)
    (h0 : H 0 = 1) (hw : ∀ y : ℝ, conj (W y) = W y)
    (hc : ∀ y ∈ Set.Icc 0 r, ContinuousAt W (y:ℂ) ∧ HasDerivAt H (W y * H y) (y:ℂ))
    (hu : (L:ℝ) ≤ r*(W r).re) :
    ∃ R : ℝ, IsLeast {y : ℝ | 0 < y ∧
      HasDerivAt (fun v : ℂ => H v / v^L) 0 (y:ℂ)} R ∧ R ≤ r := by
  have cw : ContinuousOn (fun y : ℝ => W y) (Set.Icc 0 r) :=
    fun y hy => ((hc y hy).1.comp (f:=Complex.ofReal) (by fun_prop)).continuousWithinAt
  have ch : ContinuousOn (fun y : ℝ => H y) (Set.Icc 0 r) :=
    fun y hy => ((hc y hy).2.continuousAt.comp (f:=Complex.ofReal) (by fun_prop)).continuousWithinAt
  let f := fun y : ℝ => ((y:ℂ)*W y - L)*H y
  have cf : ContinuousOn f (Set.Icc 0 r) :=
    ((Complex.continuous_ofReal.continuousOn.mul cw).sub continuousOn_const).mul ch
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hr.le
    (continuousOn_id.mul (Complex.continuous_re.comp_continuousOn cw))
    (show (L:ℝ) ∈ Set.Icc (0*(W 0).re) (r*(W r).re) from ⟨by simp,hu⟩)
  have hf : f y = 0 := by
    change y*(W y).re = L at he
    have h : (y:ℂ)*W y = L := by
      rw [← Complex.conj_eq_iff_re.mp (hw y),← Complex.ofReal_mul,he,Complex.ofReal_natCast]
    simp [f,h]
  let S := Set.Icc 0 r ∩ f ⁻¹' {0}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  obtain ⟨R,hR,hmin⟩ := hs.exists_isMinOn ⟨y,hy,hf⟩ continuousOn_id
  have hpos : 0 < R := by
    refine lt_of_le_of_ne hR.1.1 ?_
    intro h
    have h' : f 0 = 0 := h.symm ▸ (show f R = 0 from hR.2)
    simp [f,h0,show L ≠ 0 by omega] at h'
  refine ⟨R,⟨⟨hpos,(stationary_iff (Complex.ofReal_ne_zero.mpr hpos.ne')
    (hc R hR.1).2 hL).mpr hR.2⟩,?_⟩,hR.1.2⟩
  rintro t ⟨ht,ht'⟩
  rcases le_total r t with h|h
  · exact hR.1.2.trans h
  have hm : t ∈ Set.Icc 0 r := ⟨ht.le,h⟩
  exact hmin (show t ∈ S from ⟨hm,(stationary_iff (Complex.ofReal_ne_zero.mpr ht.ne')
    (hc t hm).2 hL).mp ht'⟩)

end CriticalDimensionCheungHillmanRemmenPlanar
