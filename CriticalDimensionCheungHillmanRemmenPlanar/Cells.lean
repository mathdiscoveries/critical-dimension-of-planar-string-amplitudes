module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Main
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Set.Finite.Powerset

/-!
# Finite unions of intervals cut out by polynomial sign conditions
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Polynomial Set

theorem negative_cells (Q : ℝ[X]) (s : Set ℝ) (hs : OrdConnected s) :
    ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, OrdConnected I) ∧
      {x | x ∈ s ∧ Q.eval x < 0} = ⋃₀ A := by
  by_cases h : Q = 0
  · exact ⟨∅,finite_empty,by simp,by simp [h]⟩
  let R := {x | Q.IsRoot x}
  have hr : R.Finite := finite_setOfPred_isRoot h
  let cell := fun t : Set ℝ => {x | x ∈ s ∧ Q.eval x < 0 ∧ R ∩ Iic x = t}
  refine ⟨cell '' (𝒫 R), hr.powerset.image cell, ?_, ?_⟩
  · rintro _ ⟨t,_,rfl⟩
    constructor
    rintro x ⟨hx,hqx,hex⟩ y ⟨hy,_,hey⟩ z ⟨hxz,hzy⟩
    have eq (u : ℝ) (hxu : x ≤ u) (huy : u ≤ y) : R ∩ Iic u = t := by
      apply Subset.antisymm
      · exact (inter_subset_inter_right _ (Iic_subset_Iic.mpr huy)).trans hey.subset
      · exact hex.symm.subset.trans (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxu))
    refine ⟨hs.out hx hy ⟨hxz,hzy⟩, ?_, eq z hxz hzy⟩
    by_contra! hn
    obtain ⟨u,⟨hxu,huz⟩,hu⟩ := intermediate_value_Icc hxz Q.continuousOn
      (show (0:ℝ) ∈ Icc (Q.eval x) (Q.eval z) from ⟨hqx.le,hn⟩)
    have hu' : u ∈ R ∩ Iic x := by
      rw [hex, ← eq u hxu (huz.trans hzy)]
      exact ⟨hu, le_rfl⟩
    exact hqx.ne (hxu.antisymm hu'.2 ▸ hu)
  · ext x
    constructor
    · rintro ⟨hx,hq⟩
      exact ⟨cell (R ∩ Iic x), ⟨_,inter_subset_left,rfl⟩,hx,hq,rfl⟩
    · rintro ⟨_,⟨t,_,rfl⟩,hx,hq,_⟩
      exact ⟨hx,hq⟩

theorem cells_union {ι : Type} {s : Set ι} (hs : s.Finite) (f : ι → Set ℝ)
    (hf : ∀ i ∈ s, ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, OrdConnected I) ∧
      f i = ⋃₀ A) :
    ∃ A : Set (Set ℝ), A.Finite ∧ (∀ I ∈ A, OrdConnected I) ∧
      (⋃ i ∈ s, f i) = ⋃₀ A := by
  choose! A hA ho he using hf
  refine ⟨⋃ i ∈ s, A i, hs.biUnion hA, ?_, ?_⟩
  · intro I h
    obtain ⟨i,hi,hI⟩ := mem_iUnion₂.mp h
    exact ho i hi I hI
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
      rw [he i hi] at hx
      obtain ⟨I,hI,hx⟩ := hx
      exact ⟨I,mem_iUnion₂.mpr ⟨i,hi,hI⟩,hx⟩
    · rintro ⟨I,hI,hx⟩
      obtain ⟨i,hi,hI⟩ := mem_iUnion₂.mp hI
      exact mem_iUnion₂.mpr ⟨i,hi, by rw [he i hi]; exact ⟨I,hI,hx⟩⟩

theorem minimizer_cell (Λ : ℝ) (M : ℕ) :
    OrdConnected {x | 6 < x ∧ x < Λ ∧ Minimizer x M} := by
  constructor
  rintro x ⟨hx,_,hm⟩ y ⟨_,hy,hn⟩ z ⟨hxz,hzy⟩
  refine ⟨hx.trans_le hxz, hzy.trans_lt hy, (minimizer_iff z hm.1).mpr ⟨?_,?_⟩⟩
  · rcases ((minimizer_iff x hm.1).mp hm).1 with h|h
    · exact .inl h
    right
    nlinarith
  · have hu := ((minimizer_iff y hn.1).mp hn).2
    nlinarith

end CriticalDimensionCheungHillmanRemmenPlanar
