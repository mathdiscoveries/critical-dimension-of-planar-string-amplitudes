module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Digits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Kronecker substitution with bounds for four variables
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing

open Finset

/-- Slot for a monomial. The last variable can have a larger degree. -/
def slot (d : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  e.1+d*(e.2.1+d*(e.2.2.1+d*e.2.2.2))

theorem radix {a b x y d : ℕ} (ha : a < d) (hb : b < d) (he : a+d*x = b+d*y) :
    a = b ∧ x = y := by
  have h := congrArg (· % d) he
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_left_cancel he)⟩

/-- A certificate represents a finite expansion before collecting terms.
The bound k counts absolute values with multiplicity. -/
def Packed (w d : ℕ) (x y z t r : ℝ) (v k : ℤ) (a jbound b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → ℤ) (e : I → ℕ × ℕ × ℕ × ℕ),
    (∀ i, (e i).1 ≤ a ∧ (e i).2.1 ≤ jbound ∧ (e i).2.2.1 ≤ a ∧ (e i).2.2.2 ≤ b) ∧
    (∑ i, |f i|) ≤ k ∧
    v = ∑ i, f i * (2^(w+1))^(slot d (e i)) ∧
    r = ∑ i, (f i:ℝ) * (x^(e i).1 * y^(e i).2.1 * z^(e i).2.2.1 * t^(e i).2.2.2)

variable {w d a b s a' b' s' : ℕ} {x y z t r r' : ℝ} {v k v' k' : ℤ}

theorem Packed.single (w d : ℕ) (x y z t : ℝ) (f : ℤ) (i j l m a s : ℕ)
    (hi : i ≤ a) (hj : j ≤ s) (hl : l ≤ a) :
    Packed w d x y z t (f*(x^i*y^j*z^l*t^m)) (f * (2^(w+1))^slot d (i,j,l,m)) |f| a s m := by
  refine ⟨Unit,inferInstance,fun _ => f,fun _ => (i,j,l,m),?_⟩
  simp [hi,hj,hl]

theorem Packed.add (h : Packed w d x y z t r v k a s b) (h' : Packed w d x y z t r' v' k' a' s' b') :
    Packed w d x y z t (r+r') (v+v') (k+k') (max a a') (max s s') (max b b') := by
  obtain ⟨I,_,f,e,he,hk,rfl,rfl⟩ := h
  obtain ⟨J,_,g,u,hu,hl,rfl,rfl⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,Sum.elim e u,?_,?_,?_,?_⟩
  · rintro (i|j)
    · specialize he i
      simp only [Sum.elim_inl]
      omega
    · specialize hu j
      simp only [Sum.elim_inr]
      omega
  · simpa [Fintype.sum_sum_type] using add_le_add hk hl
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]

theorem Packed.neg (h : Packed w d x y z t r v k a s b) :
    Packed w d x y z t (-r) (-v) k a s b := by
  obtain ⟨I,_,f,e,he,hk,rfl,rfl⟩ := h
  exact ⟨I,inferInstance,fun i => -f i,e,he,by simpa using hk,by simp,by simp⟩

theorem Packed.mul (h : Packed w d x y z t r v k a s b) (h' : Packed w d x y z t r' v' k' a' s' b') :
    Packed w d x y z t (r*r') (v*v') (k*k') (a+a') (s+s') (b+b') := by
  obtain ⟨I,_,f,e,he,hk,rfl,rfl⟩ := h
  obtain ⟨J,_,g,u,hu,hl,rfl,rfl⟩ := h'
  refine ⟨I × J,inferInstance,fun ij => f ij.1*g ij.2,fun ij => e ij.1 + u ij.2,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    specialize he i
    specialize hu j
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  · simp only [Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hk hl (by positivity) (le_trans (by positivity) hk)
  · rw [sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h : slot d (e i+u j) = slot d (e i) + slot d (u j) := by
      simp only [slot,Prod.fst_add,Prod.snd_add]
      ring
    rw [h,pow_add]
    ring
  · rw [sum_mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Prod.fst_add,Prod.snd_add,pow_add,Int.cast_mul]
    ring

end Packing
end CriticalDimensionCheungHillmanRemmenPlanar
