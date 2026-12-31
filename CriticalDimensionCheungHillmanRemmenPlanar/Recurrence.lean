module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Bounds

/-!
# The positive part of the triangular recurrence and first exit
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset

/-- The multiplier M in (19), with g the earlier depth and r = p+1−g. -/
def recWeight (c b κ g r : ℝ) : ℝ :=
  (κ^2-c^2)*r*(2*r-1)/2 + c*(2*c-2*b+1)*r + c*(2*b-c-2) -
    2*g*(2*g-2+2*b-2*c+2*c*r)

/-- Keeping the distance q to the last row permits an additional 4q in
the dimension. The variable d is the slack in this bound. -/
theorem weight_expansion (a l g q u d : ℝ) :
    let c := l+2*(q+g+u+1)+1
    recWeight c (l+(3*a+4+4*q-d)/2) (c+a-1) g (u+2) =
      3*a^2 + 6*a*q + 3*a + g*(4*a*u^2 + 8*a*u + 4*u^2 + 8*u) +
      l^2 + l*(2*a*u^2 + 4*a*u + 3*a + 4*q + 2*u^2 + 4*u + 2) +
      4*q^2 + 4*q + u^3*(4*a+4) + u^2*(a^2 + 4*a*q + 12*a + 4*q + 11) +
      u*(7*a^2/2 + 8*a*q + 11*a + 8*q + 15/2) + d*(c*(u+1)+2*g) := by
  dsimp only [recWeight]
  ring

theorem weight_positive {a D : ℝ} (ha : 0 < a) (l L p g : ℕ) (hg : g < p) (hp : p ≤ L)
    (hd : D ≤ 3*a + 5 + 4*((L:ℝ)-p)) :
    let c := (l:ℝ)+2*L+1
    0 < recWeight c (l+(D-1)/2) (c+a-1) g (p+1-(g:ℝ)) := by
  have h1 : (p:ℝ) ≤ L := by exact_mod_cast hp
  have h2 : (g:ℝ) + 1 ≤ p := by exact_mod_cast hg
  let q := (L:ℝ)-p
  let u := (p:ℝ)-g-1
  let d := 3*a + 5 + 4*q - D
  have hq : 0 ≤ q := sub_nonneg.mpr h1
  have hu : 0 ≤ u := by unfold u; linarith
  have hd' : 0 ≤ d := sub_nonneg.mpr hd
  dsimp only
  rw [show (L:ℝ) = q+g+u+1 by unfold q u; ring,
    show D-1 = 3*a+4+4*q-d by unfold d; ring,
    show (p:ℝ)+1-g = u+2 by unfold u; ring, weight_expansion]
  positivity

/-- Induction for (19) through any initial block ending at K.
Taking K = L covers the lower line in Lemma 7. -/
theorem positive_block {a D : ℝ} (ha : 0 < a) (hd : 3 < D)
    (l L K : ℕ) (hk : K ≤ L) (hD : D ≤ 3*a + 5 + 4*((L:ℝ)-K))
    (h : ℕ → ℝ) (h0 : h 0 = 1)
    (hr : ∀ p : ℕ, 1 ≤ p → p ≤ K →
      let c := (l:ℝ)+2*L+1
      let b := (l:ℝ)+(D-1)/2
      4*p*(p+b-1)*h p = ∑ g ∈ range p,
        (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
          recWeight c b (c+a-1) g (p+1-(g:ℝ)) * h g) :
    ∀ p : ℕ, p ≤ K → 0 < h p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases he : p = 0
    · simp [he,h0]
    have h1 : 1 ≤ p := by omega
    have h2 : (p:ℝ) ≤ K := by exact_mod_cast hp
    have h3 : D ≤ 3*a + 5 + 4*((L:ℝ)-p) := by linarith
    have h4 := hr p h1 hp
    dsimp only at h4
    apply pos_of_mul_pos_right (a := 4*(p:ℝ)*(p+((l:ℝ)+(D-1)/2)-1))
    · rw [h4]
      refine sum_pos (fun g hg => ?_) (nonempty_range_iff.mpr he)
      have hgp := mem_range.mp hg
      exact mul_pos (mul_pos (by positivity)
        (weight_positive ha l L p g hgp (hp.trans hk) h3)) (ih g hgp (by omega))
    · have hi : 0 ≤ (p:ℝ)+((l:ℝ)+(D-1)/2)-1 := by
        linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) l]
      exact mul_nonneg (by positivity) hi

/-- A single rational bound suffices for a block ending nine rows from
the last one throughout the small-parameter range. -/
theorem nine_rows {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 6) :
    Fcrit lam ≤ 3*lam+5+4*9 := by
  have h := candidate_le lam (by decide : 3 ≤ 9)
  norm_num at h
  nlinarith

/-- Substitute rows in order of increasing distance from L. Here C u R
is the normalized entry in row L−u multiplying h(L−R). -/
theorem first_exit {w L : ℕ} (hw : 1 ≤ w) (hl : w ≤ L)
    (C : ℕ → ℕ → ℝ) (F h : ℕ → ℝ) (hf : F 0 = 1)
    (hs : ∀ d, 1 ≤ d → d < w → F d = ∑ u ∈ range d, F u * C u d)
    (hr : ∀ u, u < w → h (L-u) = ∑ R ∈ Ico (u+1) (L+1), C u R * h (L-R)) :
    h L = ∑ R ∈ Ico w (L+1), (∑ u ∈ range w, F u * C u R) * h (L-R) := by
  induction w, hw using Nat.le_induction with
  | base =>
    simpa [hf] using hr 0 (by decide)
  | succ w hw ih =>
    have hi := ih (by omega) (fun d h1 h2 => hs d h1 (by omega))
      (fun u hu => hr u (by omega))
    rw [hi, sum_eq_sum_Ico_succ_bot (by omega : w < L+1), ← hs w hw (by omega),
      hr w (by omega), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro R _
    rw [sum_range_succ]
    ring

theorem exit_positive {w L : ℕ} (hl : w ≤ L) {E h : ℕ → ℝ} (h0 : h 0 = 1)
    (hbulk : ∀ j, j ≤ L-w → 0 ≤ h j)
    (he : ∀ R, w ≤ R → R ≤ L → 0 ≤ E R) (ht : 0 < E L)
    (hs : h L = ∑ R ∈ Ico w (L+1), E R * h (L-R)) : 0 < h L := by
  rw [hs]
  apply sum_pos'
  · intro R hR
    obtain ⟨hr,hr'⟩ := mem_Ico.mp hR
    exact mul_nonneg (he R hr (by omega)) (hbulk _ (by omega))
  · exact ⟨L, mem_Ico.mpr ⟨hl,by omega⟩, by simpa [h0]⟩

end CriticalDimensionCheungHillmanRemmenPlanar
