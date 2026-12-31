module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Sweep

/-!
# Evaluation of first-exit polynomials at real coordinates
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Packing

variable {w d : ℕ} (x y z t : ℝ)


theorem eval_sweep (D f : ℕ → Cert w d) :
    ∀ j, (sweep constant D f j).val x y z t =
      sweep Nat.cast (fun u => (D u).val x y z t) (fun u => (f u).val x y z t) j := by
  intro j
  induction j with
  | zero => rw [sweep,sweep]; rfl
  | succ j ih =>
    rw [sweep,sweep]
    exact congrArg (fun q => q * (D j).val x y z t + (f j).val x y z t) ih

theorem eval_paths (S : ℕ) (D : ℕ → Cert w d) (M : ℕ → Cert w d → Cert w d)
    (m : ℕ → ℝ → ℝ) (hm : ∀ u r, (M u r).val x y z t = m u (r.val x y z t)) :
    ∀ i j, (paths constant S D M i j).val x y z t =
      paths Nat.cast S (fun u => (D u).val x y z t) m i j := by
  intro i
  induction i with
  | zero => intro j; rw [paths,paths]; rfl
  | succ i ih =>
    rintro (_|j)
    · rw [paths,paths]; rfl
    rw [paths,paths,eval_sweep]
    apply congrArg (fun f => sweep Nat.cast (fun u => (D u).val x y z t) f (j+1))
    funext u
    exact congrArg₂ (fun q r => q * (scaledStep S (j+1-u):ℝ) * r)
      (ih u) (hm u (constant (j+1)))

theorem eval_factors (R : Cert w d) :
    ∀ u, (factors constant R u).val x y z t = factors Nat.cast (R.val x y z t) u := by
  intro u
  induction u with
  | zero => rw [factors,factors]; rfl
  | succ u ih =>
    rw [factors,factors]
    exact congrArg (fun q => q * (R.val x y z t + ((1:ℕ):ℝ) - (u:ℝ)) *
      (((2:ℕ):ℝ)*R.val x y z t + ((1:ℕ):ℝ) - ((2*u:ℕ):ℝ))) ih

theorem eval_numerator (S k : ℕ) (D : ℕ → Cert w d) (M : ℕ → Cert w d → Cert w d)
    (m : ℕ → ℝ → ℝ) (hm : ∀ u r, (M u r).val x y z t = m u (r.val x y z t))
    (R : Cert w d) :
    (numerator constant S k D M R).val x y z t =
      numerator Nat.cast S k (fun u => (D u).val x y z t) m (R.val x y z t) := by
  unfold numerator
  rw [eval_sweep]
  apply congrArg (fun f => sweep Nat.cast (fun u => (D u).val x y z t) f k)
  funext u
  exact congrArg₂ (· * ·) (congrArg₂ (fun q r => q * (((2*S)^(k-1-u):ℕ):ℝ) * r)
    (eval_paths x y z t S D M m hm k u) (eval_factors x y z t R u)) (hm u R)

theorem eval_quad (k : ℕ) (X U A L R : Cert w d) :
    (quad constant k X U A L R).val x y z t =
      quad Nat.cast k (X.val x y z t) (U.val x y z t) (A.val x y z t) (L.val x y z t)
        (R.val x y z t) := by
  unfold quad
  apply eval_numerator
  intros
  rfl

end Packing

end CriticalDimensionCheungHillmanRemmenPlanar
