module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.TiltBounds
public import CriticalDimensionCheungHillmanRemmenPlanar.LogWave

/-!
# Strict positivity close to the limiting minimizing ratio at small depth
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

theorem thin_terms {n b k d : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hb : 3.73*n ≤ b) (hb' : b+2 ≤ 3.74*n) (hk : 0 < k) (hk' : k ≤ 1.578*n)
    (hr : n*d/(3*b) ≤ k^2/(4*b)-n/6) :
    let r := k^2/(4*b)
    r ≤ b ∧ d/12 ≤ r-n/6 ∧ n*3/1000 ≤ n/90-r^2/(b+1) ∧
      -n/2000 ≤ 2*r^3/((b+1)*(b+2))-n/945 := by
  intro r
  have h : 0 < b := by linarith
  have h1 : d/12 ≤ r-n/6 := by
    apply le_trans _ hr
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : r ≤ 0.167*n := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hk.le hk' 2]
  have h3 : n/6 ≤ r := by linarith
  have h4 : r^2/(b+1) ≤ (1/90-3/1000)*n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ r) h2 2]
  have h5 : (1/945-1/2000)*n ≤ 2*r^3/((b+1)*(b+2)) := by
    rw [le_div_iff₀ (by positivity)]
    have hg : (b+1)*(b+2) ≤ (3.74*n)*(3.74*n) := by gcongr; linarith
    linarith only [mul_le_mul_of_nonneg_left hg hn.le,
      pow_le_pow_left₀ (by positivity) h3 3,show 0 < n^3 by positivity]
  exact ⟨by linarith,h1,by linarith,by linarith⟩

theorem thin_positive {S P : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    {κ b : ℝ} (hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)))
    {n L : ℕ} (hL : 2 ≤ L) (hn : 0 < (n:ℝ)) (hl : (L:ℝ)*10^24 ≤ n)
    (hb : 3.73*n ≤ b) (hb' : b+2 ≤ 3.74*n) (hk : 0 < κ) (hk' : κ ≤ 1.578*n)
    (hr : (n:ℝ)*(L-1:ℝ)/(3*b) ≤ κ^2/(4*b)-n/6) :
    0 < coeff L (P*S⁻¹^n) := by
  have hd : 0 < (L-1:ℝ) := by linarith [show (2:ℝ) ≤ L by exact_mod_cast hL]
  obtain ⟨hr',h1,h2,h3⟩ := thin_terms hn hd hb hb' hk hk' hr
  obtain ⟨Z,he,hz,hz1,hz2,hz3,hbound⟩ :=
    wave_log hs (by linarith : 0 < b) hp (n:=n) (by linarith) hr'
  have hs0 : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
  have hp0 : constantCoeff P = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hp]; simp [rise]
  obtain ⟨y,hy,hy',hy''⟩ := diagonal_rows (2/25) _ _ he (by simp [hs0,hp0]) hz L
  obtain ⟨hu,hv,hw⟩ := tilt_start hn hd hz (hz1.symm ▸ h1) (hz2.symm ▸ h2) (hz3.symm ▸ h3)
  rw [← hy']
  exact three_term_dominance hn hl hy (tilt_tail hn (by linarith : (L-1:ℝ) ≤ n) hbound)
    hu hv hw hy''

end CriticalDimensionCheungHillmanRemmenPlanar
