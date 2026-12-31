module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Collect

/-!
# Arithmetic of polynomial certificates
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing

/-- A real polynomial value, its integer evaluation and the bounds for
reading its coefficients. Here w counts bits below the sign bit. -/
structure Cert (w d : ℕ) where
  val : ℝ → ℝ → ℝ → ℝ → ℝ
  num : ℤ
  norm : ℤ
  deg : ℕ
  middle : ℕ
  last : ℕ
  proof : ∀ x y z t, Packed w d x y z t (val x y z t) num norm deg middle last

namespace Cert
variable {w d : ℕ} {x y z t : ℝ}

instance (n : ℕ) : OfNat (Cert w d) n where
  ofNat := ⟨fun _ _ _ _ => n,n,n,0,0,0,by
    intro x y z t
    simpa [slot] using Packed.single w d x y z t n 0 0 0 0 0 0 le_rfl le_rfl le_rfl⟩

instance : Add (Cert w d) where
  add a b := ⟨fun x y z t => a.val x y z t+b.val x y z t,a.num+b.num,a.norm+b.norm,max a.deg b.deg,max a.middle b.middle,max a.last b.last,
    fun x y z t => (a.proof x y z t).add (b.proof x y z t)⟩

instance : Sub (Cert w d) where
  sub a b := ⟨fun x y z t => a.val x y z t-b.val x y z t,a.num-b.num,a.norm+b.norm,max a.deg b.deg,max a.middle b.middle,max a.last b.last,
    by intro x y z t; rw [sub_eq_add_neg,sub_eq_add_neg]; exact (a.proof x y z t).add (b.proof x y z t).neg⟩

instance : Mul (Cert w d) where
  mul a b := ⟨fun x y z t => a.val x y z t*b.val x y z t,a.num*b.num,a.norm*b.norm,a.deg+b.deg,a.middle+b.middle,a.last+b.last,
    fun x y z t => (a.proof x y z t).mul (b.proof x y z t)⟩

/-- The highest power of two in each digit serves as an offset.
Testing each of these bits at once avoids enumerating the slots. -/
def passes (p : Cert w d) : Prop :=
  let n := d*(d*(d*(p.last+1)))
  let hi : ℕ := 1 <<< w
  let base : ℕ := 1 <<< (w+1)
  let top : ℕ := 1 <<< ((w+1)*n)
  let mask := hi*(top-1)/(base-1)
  p.deg < d ∧ p.middle < d ∧ p.norm < (hi:ℤ) ∧ mask*(base-1) = hi*(top-1) ∧
    (p.num+mask).toNat &&& mask = mask

instance (p : Cert w d) : Decidable p.passes := by
  unfold passes
  dsimp only
  infer_instance

theorem sound (p : Cert w d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : p.passes) : 0 ≤ p.val x y z t := by
  simp only [passes,Nat.shiftLeft_eq,one_mul,pow_mul 2 (w+1),Int.natCast_pow] at h
  exact (p.proof x y z t).check hx hy hz ht h.1 h.2.1 h.2.2.1 _ h.2.2.2.1 h.2.2.2.2

end Cert
end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
