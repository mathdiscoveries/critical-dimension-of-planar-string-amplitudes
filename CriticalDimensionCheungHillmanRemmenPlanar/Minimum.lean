module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Discrete minimization

The least level at which the forward difference becomes nonnegative
is a minimizer. Equality in that test gives the only possible tie.
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

theorem cost_le_iff {a b X : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a + X / a ≤ b + X / b ↔ 0 ≤ (b - a) * (a*b - X) := by
  field_simp
  constructor <;> intro h <;> linarith

/-- The two neighbor tests, with a free left endpoint for the constrained problem. -/
theorem cost_min_iff {a k : ℕ} (ha : 1 ≤ a) (hk : a ≤ k) (X : ℝ) :
    (∀ j : ℕ, a ≤ j → (k : ℝ) + X / k ≤ (j : ℝ) + X / j) ↔
      (k = a ∨ (k : ℝ) * (k - 1 : ℝ) ≤ X) ∧ X ≤ (k : ℝ) * (k + 1 : ℝ) := by
  have pos (j : ℕ) (hj : a ≤ j) : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  constructor
  · intro h
    constructor
    · by_cases e : k = a
      · exact Or.inl e
      right
      have hl : a ≤ k - 1 := by omega
      have g := (cost_le_iff (pos k hk) (pos _ hl)).mp (h _ hl)
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at g
      linarith
    · have hl : a ≤ k + 1 := by omega
      have g := (cost_le_iff (pos k hk) (pos _ hl)).mp (h _ hl)
      push_cast at g
      linarith
  · rintro ⟨hl, hu⟩ j hj
    rw [cost_le_iff (pos k hk) (pos j hj)]
    rcases lt_trichotomy j k with h|h|h
    · have he : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      have hm := hl.resolve_left (by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ k - 1)
          (pos k hk).le).trans hm))
    · simp [h]
    · have he : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact mul_nonneg (by linarith)
        (sub_nonneg.mpr (hu.trans (mul_le_mul_of_nonneg_left he (pos k hk).le)))

theorem minimum_exists (lam : ℝ) : ∃ k : ℕ, Minimizer lam k := by
  let X := 3 * (lam - 1)^2
  have he : ∃ k : ℕ, 3 ≤ k ∧ X ≤ (k : ℝ) * (k + 1 : ℝ) := by
    obtain ⟨k,hk⟩ := exists_nat_gt X
    exact ⟨k+3, by omega, by push_cast; nlinarith [sq_nonneg (k : ℝ)]⟩
  let k := Nat.find he
  obtain ⟨hk, hu⟩ : 3 ≤ k ∧ X ≤ (k : ℝ) * (k + 1 : ℝ) := Nat.find_spec he
  have hl : k = 3 ∨ (k : ℝ) * (k - 1 : ℝ) ≤ X := by
    by_cases h : k = 3
    · exact .inl h
    right
    have g := Nat.find_min he (show k - 1 < k by omega)
    have h' := lt_of_not_ge (fun hx => g ⟨by omega, hx⟩)
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
    linarith
  have hm : IsLeast {y : ℝ | ∃ M : ℕ, 3 ≤ M ∧ y = M + X / M} (k + X / k) := by
    refine ⟨⟨k,hk,rfl⟩, ?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact (cost_min_iff (by decide) hk X).mpr ⟨hl,hu⟩ j hj
  exact ⟨k,hk,congrArg (1 + 6 * lam + ·) hm.csInf_eq⟩

theorem candidate_le (lam : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    Fcrit lam ≤ 1 + 6 * lam + ((n : ℝ) + 3 * (lam - 1)^2 / n) := by
  apply add_le_add_right
  refine csInf_le ⟨0, ?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨k,_,rfl⟩
  positivity

theorem minimizer_iff (lam : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    Minimizer lam k ↔ (k = 3 ∨ (k : ℝ) * (k - 1 : ℝ) ≤ 3 * (lam - 1)^2) ∧
      3 * (lam - 1)^2 ≤ (k : ℝ) * (k + 1 : ℝ) := by
  rw [← cost_min_iff (by decide) hk]
  constructor
  · intro h j hj
    exact le_of_add_le_add_left (h.2 ▸ candidate_le lam hj : 1 + 6 * lam +
      ((k : ℝ) + 3 * (lam - 1)^2 / k) ≤ _)
  · intro h
    obtain ⟨j,hj,he⟩ := minimum_exists lam
    exact ⟨hk, (candidate_le lam hk).antisymm (by linarith [h j hj])⟩

theorem candidate_gt_three {lam : ℝ} (h : 0 < lam) : 3 < Fcrit lam := by
  obtain ⟨k,hk,he⟩ := minimum_exists lam
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [show 0 ≤ 3 * (lam - 1)^2 / (k : ℝ) by positivity]

theorem minimizers_adjacent {lam : ℝ} {i j : ℕ} (hi : Minimizer lam i)
    (hj : Minimizer lam j) : j ≤ i + 1 := by
  by_contra! h
  have hu := ((minimizer_iff lam hi.1).mp hi).2
  have hl := ((minimizer_iff lam hj.1).mp hj).1.resolve_left (by have := hi.1; omega)
  have h' : (i : ℝ) + 1 < j := by exact_mod_cast h
  nlinarith [show (0 : ℝ) ≤ i by positivity]

/-- Exactly one or two admissible levels attain the infimum. -/
theorem planar_minimizers (lam : ℝ) (hlam : 0 < lam) :
    (∃! M : ℕ, Minimizer lam M) ∨
    ∃ M N : ℕ, M < N ∧ ∀ k : ℕ, Minimizer lam k ↔ k = M ∨ k = N := by
  have _ := hlam
  obtain ⟨i,hi⟩ := minimum_exists lam
  by_cases h : ∀ j, Minimizer lam j → j = i
  · exact .inl ⟨i,hi,h⟩
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  right
  refine ⟨min i j, max i j, by omega, fun k => ⟨fun hk => ?_, ?_⟩⟩
  · have h1 := minimizers_adjacent hi hk
    have h2 := minimizers_adjacent hj hk
    have h3 := minimizers_adjacent hk hi
    have h4 := minimizers_adjacent hk hj
    have h5 := minimizers_adjacent hi hj
    have h6 := minimizers_adjacent hj hi
    omega
  · intro h
    rcases (show k = i ∨ k = j by omega) with rfl|rfl <;> assumption

theorem candidate_quadratic {lam : ℝ} (h : 0 < lam) (hl : lam ≤ 3) :
    Fcrit lam = (lam + 2)^2 + 1 := by
  have hm : Minimizer lam 3 := (minimizer_iff lam le_rfl).mpr
    ⟨Or.inl rfl, by norm_num; nlinarith⟩
  rw [hm.2]
  push_cast
  ring

end CriticalDimensionCheungHillmanRemmenPlanar
