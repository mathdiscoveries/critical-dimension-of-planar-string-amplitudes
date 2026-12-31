module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Interpolation

/-!
# Strict positivity inside a certified box
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

open Real

theorem along_q {x : Form} {w a b v z d : ℤ} {q : ℝ}
    (hv : (v:ℝ) ≤ q) (hz : q ≤ z)
    (h : triple v z (fun i j => screen x w a b i j d) = true) :
    signAt (0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ (d:ℝ) < scale)
      (point x w alpha a b q q d) := by
  simp only [triple,Bool.and_eq_true] at h
  have hl := screen_pos h.1.1
  exact quad_interp (f:=fun i j => point x w alpha a b i j d) hv hz
    (by unfold point; ring) ⟨hl.1,fun hp => hl.2 hp.1⟩ (screen_pos h.1.2).1 (screen_pos h.2)

theorem along_t {x : Form} {w l u v z d : ℤ} {t q : ℝ}
    (hl : (l:ℝ) ≤ t) (hu : t ≤ u) (ht : 0 < t) (hv : (v:ℝ) ≤ q) (hz : q ≤ z)
    (h : triple l u (fun a b => triple v z (fun i j => screen x w a b i j d)) = true) :
    signAt ((d:ℝ) < scale) (point x w alpha t t q q d) := by
  unfold triple at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have ha := along_q hv hz h.1.1
  have hb := along_q hv hz h.2
  exact quad_interp (f:=fun a b => point x w alpha a b q q d) hl hu
    (by unfold point; ring)
    ⟨ha.1,fun hp => ha.2 ⟨hp.2 ▸ ht,hp.2 ▸ ht,hp.1⟩⟩
    (along_q hv hz h.1.2).1 ⟨hb.1,fun hp => hb.2 ⟨ht.trans_le hu,ht.trans_le hu,hp⟩⟩

theorem along_d {x : Form} {w l u v z y r : ℤ} {t q d : ℝ}
    (hl : (l:ℝ) ≤ t) (hu : t ≤ u) (ht : 0 < t) (hv : (v:ℝ) ≤ q) (hz : q ≤ z)
    (hy : (y:ℝ) ≤ d) (hr : d ≤ r) (hy' : 0 ≤ y) (hd : d < scale)
    (h : boxTest x w l u v z y r = true) :
    0 < point x w alpha t t q q d := by
  have ha : signAt ((y:ℝ) < scale) (point x w alpha t t q q y) := by
    refine along_t hl hu ht hv hz ?_
    simp only [boxTest,triple,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1.1,h.1.1.1.2.1⟩,h.1.1.2.1⟩,
      ⟨⟨h.1.2.1.1.1,h.1.2.1.2.1⟩,h.1.2.2.1⟩⟩,
      ⟨⟨h.2.1.1.1,h.2.1.2.1⟩,h.2.2.1⟩⟩
  have hb : signAt ((r:ℝ) < scale) (point x w alpha t t q q r) := by
    refine along_t hl hu ht hv hz ?_
    simp only [boxTest,triple,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1.2,h.1.1.1.2.2⟩,h.1.1.2.2⟩,
      ⟨⟨h.1.2.1.1.2,h.1.2.1.2.2⟩,h.1.2.2.2⟩⟩,
      ⟨⟨h.2.1.1.2,h.2.1.2.2⟩,h.2.2.2⟩⟩
  by_cases hpos : 0 ≤ x.b
  · apply lt_of_lt_of_le (ha.2 (hy.trans_lt hd))
    have hs : 0 ≤ (y:ℝ) := by exact_mod_cast hy'
    have hx : 0 ≤ (x.b:ℝ) := by exact_mod_cast hpos
    have h1 : 0 < alpha := by unfold alpha denom; positivity
    have h2 : 0 < (denom:ℝ) := by unfold denom; positivity
    have h3 := hs.trans hy
    dsimp [point]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ (d+y)*denom+2*alpha*t by positivity)) hx]
  rcases hr.eq_or_lt with he|he
  · rw [he] at hd ⊢
    exact hb.2 hd
  have hs : 0 ≤ (y:ℝ) := by exact_mod_cast hy'
  have hx : (x.b:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hpos)
  have h1 : 0 < alpha := by unfold alpha denom; positivity
  have h2 : 0 < (denom:ℝ) := by unfold denom; positivity
  have h3 := hs.trans hy
  have h4 := h3.trans hr
  apply lt_of_le_of_lt hb.1
  dsimp [point]
  linarith only [mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr he)
    (show 0 < (d+r)*denom+2*alpha*t by positivity)) hx]

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem box_pos {x : Form} {w l u v z y r : ℤ} {t q d : ℝ}
    (hl : (l:ℝ) ≤ t*scale) (hu : t*scale ≤ u) (ht : 0 < t)
    (hv : (v:ℝ) ≤ q*scale) (hz : q*scale ≤ z)
    (hy : (y:ℝ) ≤ d*scale) (hr : d*scale ≤ r) (hy' : 0 ≤ y) (hd : d < 1)
    (hw : 0 ≤ w) (h : boxTest x w l u v z y r = true) :
    0 < value x t q d := by
  have hh := along_d hl hu (mul_pos ht scale_pos) hv hz hy hr hy'
    (by simpa using mul_lt_mul_of_pos_right hd scale_pos) h
  have he : point x w alpha (t*scale) (t*scale) (q*scale) (q*scale) (d*scale) =
      4*denom*(scale:ℝ)^2 * (value x t q d - w*(1-√3*t)^2) := by
    unfold point alpha value
    push_cast
    linear_combination 4*(denom:ℝ)*scale^2*w*t^2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [he] at hh
  have hh' := pos_of_mul_pos_right hh (by unfold denom; positivity)
  exact lt_of_le_of_lt (mul_nonneg (by exact_mod_cast hw : 0 ≤ (w:ℝ))
    (sq_nonneg _)) (sub_pos.mp hh')

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
