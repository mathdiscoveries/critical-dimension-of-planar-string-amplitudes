module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Arithmetic
public import CriticalDimensionCheungHillmanRemmenPlanar.Recurrence

/-!
# The three-row exit polynomial in nonnegative coordinates
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar


namespace Packing

namespace Cert

variable {w d : ℕ}

/-- Coordinate x of the polynomial certificate. -/
def varX : Cert w d :=
  ⟨fun x _ _ _ => x,((1 : ℕ) <<< ((w+1)*slot d (1,0,0,0)) : ℕ),1,1,0,0,by
    intro x y z t
    have h := Packed.single w d x y z t 1 1 0 0 0 1 0 (by decide) (by decide) (by decide)
    simpa [Nat.shiftLeft_eq,pow_mul] using h⟩

/-- Coordinate y of the polynomial certificate. -/
def varY : Cert w d :=
  ⟨fun _ y _ _ => y,((1 : ℕ) <<< ((w+1)*slot d (0,1,0,0)) : ℕ),1,0,1,0,by
    intro x y z t
    have h := Packed.single w d x y z t 1 0 1 0 0 0 1 (by decide) (by decide) (by decide)
    simpa [Nat.shiftLeft_eq,pow_mul] using h⟩

/-- Coordinate z of the polynomial certificate. -/
def varZ : Cert w d :=
  ⟨fun _ _ z _ => z,((1 : ℕ) <<< ((w+1)*slot d (0,0,1,0)) : ℕ),1,1,0,0,by
    intro x y z t
    have h := Packed.single w d x y z t 1 0 0 1 0 1 0 (by decide) (by decide) (by decide)
    simpa [Nat.shiftLeft_eq,pow_mul] using h⟩

/-- Coordinate t of the polynomial certificate. -/
def varT : Cert w d :=
  ⟨fun _ _ _ t => t,((1 : ℕ) <<< ((w+1)*slot d (0,0,0,1)) : ℕ),1,0,0,1,by
    intro x y z t
    have h := Packed.single w d x y z t 1 0 0 0 1 0 0 (by decide) (by decide) (by decide)
    simpa [Nat.shiftLeft_eq,pow_mul] using h⟩

end Cert

/-- With U = 2(1+y), A = 3y the parameter is A/U. The four
coordinates x,y,z,t encode spin, parameter, L−R and R−3.
The endpoint uses U = 2 and A = 3 separately. -/
def strip {T : Type} [Add T] [Sub T] [Mul T] [OfNat T 0] [OfNat T 1] [OfNat T 2] [OfNat T 3] [OfNat T 4] [OfNat T 5] [OfNat T 30] [OfNat T 180]
    (x U A z t : T) : T :=
  let R := t+3
  let L := R+z
  let c := x+2*L+1
  let V := U*U
  let B := 2*x*V+(A+2*U)*(A+2*U)
  let K := (c-1)*U+A
  let D := fun u => 4*(L-u)*(2*(L-u-1)*V+B)
  let M := fun u h =>
    let g := L-h
    let r := h-u+1
    (K*K-c*c*V)*r*(2*r-1)+2*c*((2*c+1)*V-B)*r+2*c*(B-(c+2)*V)-
      4*g*((2*g-2-2*c+2*c*r)*V+B)
  let G := (R+1)*(2*R+1)
  180*M 0 R*D 1*D 2+30*G*M 0 1*M 1 R*D 2+
    G*R*(2*R-1)*M 2 R*(2*M 0 2*D 1+5*M 0 1*M 1 2)

open Cert


theorem strip_test :
    (strip (varX : Cert 79 13) (2*(1+varY)) (3*varY) varZ varT - 1).passes := by
  decide +kernel

theorem endpoint_test :
    (strip (varX : Cert 79 13) 2 3 varZ varT - 1).passes := by
  decide +kernel

theorem strip_sign {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    0 < strip x (2*(1+y)) (3*y) z t ∧ 0 < strip x 2 3 z t := by
  have a := Cert.sound _ hx hy hz ht strip_test
  have b := Cert.sound _ hx hy hz ht endpoint_test
  have val_add (A B : Cert 79 13) : (A+B).val x y z t = A.val x y z t+B.val x y z t := rfl
  have val_mul (A B : Cert 79 13) : (A*B).val x y z t = A.val x y z t*B.val x y z t := rfl
  have val_sub (A B : Cert 79 13) : (A-B).val x y z t = A.val x y z t-B.val x y z t := rfl
  have val0 : (0 : Cert 79 13).val x y z t = (0 : ℝ) := by
    change ((0:ℕ):ℝ) = 0
    norm_num
  have val1 : (1 : Cert 79 13).val x y z t = (1 : ℝ) := by
    change ((1:ℕ):ℝ) = 1
    norm_num
  have val2 : (2 : Cert 79 13).val x y z t = (2 : ℝ) := by
    change ((2:ℕ):ℝ) = 2
    norm_num
  have val3 : (3 : Cert 79 13).val x y z t = (3 : ℝ) := by
    change ((3:ℕ):ℝ) = 3
    norm_num
  have val4 : (4 : Cert 79 13).val x y z t = (4 : ℝ) := by
    change ((4:ℕ):ℝ) = 4
    norm_num
  have val5 : (5 : Cert 79 13).val x y z t = (5 : ℝ) := by
    change ((5:ℕ):ℝ) = 5
    norm_num
  have val30 : (30 : Cert 79 13).val x y z t = (30 : ℝ) := by
    change ((30:ℕ):ℝ) = 30
    norm_num
  have val180 : (180 : Cert 79 13).val x y z t = (180 : ℝ) := by
    change ((180:ℕ):ℝ) = 180
    norm_num
  simp only [strip,val_add,val_mul,val_sub,val0,val1,val2,val3,val4,val5,val30,val180,
    varX,varY,varZ,varT] at a b
  exact ⟨lt_of_lt_of_le zero_lt_one (sub_nonneg.mp a),lt_of_lt_of_le zero_lt_one (sub_nonneg.mp b)⟩

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
