module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.RowChecks

/-!
# Integer evaluation of the limiting row tests
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

namespace Stencil

/-- The coefficients correspond to 1, d²+2Atd, t(2+t)/2, At, q, Atq and q²
with A = 3+√3. -/
structure Form where
  c : ℤ
  b : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

def plus (x y : Form) : Form :=
  ⟨x.c+y.c,x.b+y.b,x.e+y.e,x.f+y.f,x.g+y.g,x.h+y.h,x.i+y.i⟩

def times (s : ℤ) (x : Form) : Form :=
  ⟨s*x.c,s*x.b,s*x.e,s*x.f,s*x.g,s*x.h,s*x.i⟩

def zeroForm : Form := ⟨0,0,0,0,0,0,0⟩

def accumulate (f : ℕ → Form) : ℕ → Form
  | 0 => zeroForm
  | n+1 => plus (accumulate f n) (f n)

def mass (h k : ℕ) := (2*(k+8)).factorial * h^(k+7)

/-- Scaled coefficients in the variable y = (h/1000) X. -/
def factor (h k j : ℕ) : ℤ :=
  ↑(mass h k * 2 * 4000^j / (h^j * (2*(j+1)).factorial))

def base (h k j : ℕ) : Form :=
  let z := factor h k j
  let r : ℤ := j+1
  ⟨if j=0 then -z else 0,z,if j=0 then 0 else z*r*(2*r-1),-2*z*r,0,0,0⟩

def outer (h k j : ℕ) : Form :=
  let z := factor h k j
  plus (base h k j) ⟨0,0,0,0,2*z*(j+1),2*z,-z⟩

def middle (h k j : ℕ) : Form :=
  let z := factor h k j
  plus (times 2 (base h k j)) ⟨0,0,0,0,2*z*(j+1),2*z,0⟩

def raw (h k j : ℕ) : Form :=
  plus (outer h k j) (plus (if 1 ≤ j then middle h k (j-1) else zeroForm)
    (if 2 ≤ j then base h k (j-2) else zeroForm))

/-- Expose a successor index before applying an expensive coefficient function.
Equal indices then give the kernel the same reduction problem. -/
def atIndex (f : ℕ → Form) : ℕ → Form
  | 0 => f 0
  | n+1 => f (n+1)

@[simp] theorem atIndex_eq (f : ℕ → Form) (i : ℕ) : atIndex f i = f i := by
  cases i <;> rfl

def convolve (h k : ℕ) (p : List ℕ) (j : ℕ) :=
  accumulate (fun i => times (p[i]?.getD 0) (atIndex (raw h k) (j-i))) (j+1)

def testForm (h k : ℕ) (p : List ℕ) (j : ℕ) :=
  if j ≤ k+2 then
    accumulate (fun i => times ((-1:ℤ)^i * (((k+2-j+i).factorial / (i.factorial * (k+2-j).factorial) : ℕ) : ℤ))
      (atIndex (convolve h k p) (j-i))) (j+1)
  else convolve h k p j

def scale : ℤ := 10^12
def denom : ℤ := 10^21
def low : ℤ := 4732050807568877293527

/-- Evaluation at a quadratic Bernstein control point, with optional
subtraction of a nonnegative multiple of (1-√3 t)². -/
def sample (x : Form) (w a t u q s d : ℤ) : ℤ :=
  let T := t+u
  let Q := q+s
  4*denom*scale^2*x.c + 4*d*(d*denom+a*T)*x.b + 2*denom*(T*scale+t*u)*x.e +
    2*a*T*scale*x.f + 2*denom*scale*Q*x.g + a*T*Q*x.h + 4*denom*q*s*x.i -
    4*w*(denom*scale^2-(a-3*denom)*T*scale+3*t*u*denom)

def screen (x : Form) (w t u q s d : ℤ) : Bool :=
  let bound : ℤ := if 0 < t ∧ 0 < u ∧ d < scale then 1 else 0
  decide (bound ≤ sample x w low t u q s d) &&
    decide (bound ≤ sample x w (low+1) t u q s d)

def triple (a b : ℤ) (f : ℤ → ℤ → Bool) : Bool := f a a && f a b && f b b

def boxTest (x : Form) (w l u v z y r : ℤ) : Bool :=
  triple l u fun a b => triple v z fun c d =>
    screen x w a b c d y && screen x w a b c d r

def everyRow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => everyRow f n && f (n+1)

def check (h k : ℕ) (p : List ℕ) (ex : Bool) (l u v z y r : ℤ) : Bool :=
  decide (0 < (p[0]?.getD 0)) && decide (p.length ≤ k+1) &&
    everyRow (fun j => boxTest (testForm h k p j)
      (if ex && j == 1 then factor h k 1 * (p[0]?.getD 0 : ℕ) else 0) l u v z y r) (k+7)

end Stencil

end CriticalDimensionCheungHillmanRemmenPlanar
