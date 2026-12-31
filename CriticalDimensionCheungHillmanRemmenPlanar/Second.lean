module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.First
public import CriticalDimensionCheungHillmanRemmenPlanar.LevelFive
public import CriticalDimensionCheungHillmanRemmenPlanar.Lower

/-!
# Second correction and shallow positivity on the quadratic piece
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


open PowerSeries

theorem second_correction {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hb : 0 < b)
    (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    (n : ℕ) :
    let G := 3*κ^2-2*b*n-4*n
    1440*b*(b+1)*coeff 2 (P*S⁻¹^n) =
      5*G*(G+4*n)+4*n*b*(2*b+2-5*n) := by
  intro G
  have he := wave_rows hs hb hp n 2
  have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
  have h₁ : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,hp]
    simp [rise]
  norm_num [recWeight,Finset.sum_range_succ,coeff_zero_eq_constantCoeff_apply,h₀,h₁,
    Nat.factorial] at he
  rw [← PowerSeries.inv_pow,first_correction hs hb hp] at he
  unfold G
  linear_combination (norm := (field_simp; ring)) 180*b*he

theorem second_one {x : ℝ} (hx : 0 < x) (hu : x ≤ 3) :
    let n : ℝ := 6
    let b := 1+(x+2)^2/2
    let G := 3*(5+x)^2-2*b*n-4*n
    0 < 5*G*(G+4*n)+4*n*b*(2*b+2-5*n) := by
  intro n b G
  by_cases h : x ≤ 2
  · have ha : 0 ≤ 2-x := sub_nonneg.mpr h
    have he : 16*(5*G*(G+4*n)+4*n*b*(2*b+2-5*n)) =
        765*x^4+4764*x^3*(2-x)+10638*x^2*(2-x)^2+7068*x*(2-x)^3+1341*(2-x)^4 := by
      unfold G b n; ring
    apply pos_of_mul_pos_right (a:=(16:ℝ)) _ (by norm_num)
    rw [he]
    positivity
  have ha : 0 < x-2 := sub_pos.mpr (not_le.mp h)
  have hb : 0 ≤ 3-x := sub_nonneg.mpr hu
  have he : 5*G*(G+4*n)+4*n*b*(2*b+2-5*n) =
      576*(x-2)^4+1344*(x-2)^3*(3-x)+2268*(x-2)^2*(3-x)^2+
      2208*(x-2)*(3-x)^3+765*(3-x)^4 := by
    unfold G b n; ring
  rw [he]
  positivity

set_option maxHeartbeats 1200000 in
theorem second_shifted {x y : ℝ} (hx : 0 < x) (hu : x ≤ 3) (hy : 0 ≤ y) :
    let n := y+7
    let b := y+2+(x+2)^2/2
    let G := 3*(y+6+x)^2-2*b*n-4*n
    0 < 5*G*(G+4*n)+4*n*b*(2*b+2-5*n) := by
  intro n b G
  have ha : 0 ≤ 3-x := sub_nonneg.mpr hu
  let z := 3-x
  have he : 81*(5*G*(G+4*n)+4*n*b*(2*b+2-5*n)) =
      y^4*(5*x^4+20*x^3*z+30*x^2*z^2+20*x*z^3+5*z^4)+
      y^3*(78*x^4+432*x^3*z+738*x^2*z^2+492*x*z^3+108*z^4)+
      y^2*(371*x^4+3104*x^3*z+6618*x^2*z^2+4328*x*z^3+848*z^4)+
      y*(498*x^4+8352*x^3*z+24372*x^2*z^2+15960*x*z^3+2844*z^4)+
      776*x^4+5084*x^3*z+28506*x^2*z^2+20024*x*z^3+3440*z^4 := by
    unfold G b n z; ring
  apply pos_of_mul_pos_right (a:=(81:ℝ)) _ (by norm_num)
  rw [he]
  have hz : 0 ≤ z := ha
  positivity

theorem depth_two_test {x D : ℝ} (hx : 0 < x) (hd : 3 < D)
    (l : ℕ) {c : ℕ → ℝ} (hc : IsCoeffs x D (l+5) c) :
    let n := (l:ℝ)+5
    let b := (l:ℝ)+(D-1)/2
    let G := 3*(l+4+x)^2-2*b*n-4*n
    0 < 5*G*(G+4*n)+4*n*b*(2*b+2-5*n) → 0 < c l := by
  intro n b G h
  let μ := (D-3)/2
  let m := l+2*2
  let κ := (m:ℝ)+x
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ; linarith
  have hb : 0 < μ+l+1 := by positivity
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise (μ+l+1) j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have he := project_series hs hk μ hμ l 2 (P:=P) (fun j=>coeff_mk _ _)
  dsimp only at he
  change κ^m * project μ 1 l m (residue (m+x) m) = _ at he
  rw [expansion_identity.mp (show IsCoeffs x D (m+1) c from hc),
    project_extract hμ (by unfold m; omega)] at he
  have h₂ := second_correction hs (κ:=κ) hb (P:=P) (fun j=>coeff_mk _ _) (m+1)
  dsimp only at h₂
  have heq : μ+l+1 = b := by unfold μ b; ring
  rw [heq,show κ = l+4+x by unfold κ m; push_cast; ring,
    show ((m+1:ℕ):ℝ) = n by unfold m n; push_cast; ring] at h₂
  have hb' : 0 < b := heq ▸ hb
  have hp : 0 < coeff 2 (P*S⁻¹^(m+1)) :=
    pos_of_mul_pos_right (h₂.trans_gt h) (by positivity)
  have hp' : 0 < κ^m * (c l * rise μ l) := by
    rw [he]
    exact mul_pos (by positivity) hp
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hp' (by positivity)) (rise_pos hμ l).le

theorem quadratic_depth_two {x : ℝ} (hx : 0 < x) (hu : x ≤ 3) (l : ℕ)
    {c : ℕ → ℝ} (hc : IsCoeffs x (Fcrit x) (l+5) c) :
    0 ≤ c l ∧ (c l = 0 ↔ x = 2 ∧ l = 0) := by
  by_cases hl : l = 0
  · subst l
    simpa using scalar_five_sign hx hu hc
  suffices hp : 0 < c l from ⟨hp.le, iff_of_false hp.ne' (fun he => hl he.2)⟩
  apply depth_two_test hx (candidate_gt_three hx) l hc
  rw [candidate_quadratic hx hu,add_sub_cancel_right]
  by_cases h : l = 1
  · subst l
    norm_num
    convert second_one hx hu using 1; norm_num
  have hy : (2:ℝ) ≤ l := by exact_mod_cast (show 2 ≤ l by omega)
  convert second_shifted hx hu (sub_nonneg.mpr hy) using 1; ring_nf

end CriticalDimensionCheungHillmanRemmenPlanar
