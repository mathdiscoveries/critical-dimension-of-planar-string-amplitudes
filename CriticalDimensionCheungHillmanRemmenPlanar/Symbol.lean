module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Multiplier
public import CriticalDimensionCheungHillmanRemmenPlanar.Window
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Normalized coefficients of the transformed equation
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open PowerSeries

/-- Zeroth order term with sign chosen for the triangular test. -/
def potential (S A : PowerSeries ℝ) (n b κ : ℝ) :=
  -(C n*(X*S^2-S*A+S^2) + C (n*(n-1))*(1+X*S^2-(S*A+S*A)+S^2) +
    C ((2*b-2)*n)*(S*A-S^2) - C (κ^2)*(X*S^2))

/-- First order term of the Euler equation. -/
def drift (S A : PowerSeries ℝ) (n b : ℝ) :=
  C (2*n)*(S*A-S^2) + C (2*b-2)*S^2

/-- The exact normalization uses t=(λ−1)/n, D=(F−1)/(2n), d=l/n,
q=2(L−1−g)/n and r=1/n. Setting r to zero gives the limit. -/
def entry (t D d q r : ℝ) (j : ℕ) :=
  (if j = 0 then 0 else
    t*(2+t)*((j:ℝ)+1)*(2*(j+1)-1)/2 + (2-2*(d+D)+r)*(j+1) + 2*(d+D)-1-2*r)
    - (1-q-d-3*r)*(1-q+d-5*r+2*D+2*j)

/-- Universal factorial factor. -/
def waveFactor (j : ℕ) : ℝ := 2^(2*(j+1)-1)/(Nat.factorial (2*(j+1)) : ℝ)

/-- Normalized symbol as a series. -/
def normSymbol (t D d q r : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => waveFactor j * entry t D d q r j)

/-- Normalized column, with z=aX. -/
def normColumn (a t D d q r : ℝ) : PowerSeries ℝ :=
  let z := C a * X
  let u := normSymbol t D d q r
  let v := normSymbol t D d 0 r
  u + z*(u+v+C (q*(q-2*r))*PowerSeries.mk waveFactor) + z^2*v

theorem symbol_coeff {S A : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (h₃ : A^2 = 1 + X*S^2)
    (n b κ : ℝ) (g j : ℕ) :
    coeff j (symbolAt (potential S A n b κ) (drift S A n b) (S^2) g) =
    waveFactor j * (if j=0 then -4*(g:ℝ)*(g+b-1)
      else recWeight n b κ g (j+1)) := by
  obtain ⟨ha,hx,hw⟩ := square_coeff hs h₁ h₂ h₃ j
  unfold symbolAt potential drift waveFactor
  simp only [map_neg (coeff j),map_sub (coeff j),map_add (coeff j),coeff_C_mul,ha,hx,hw,coeff_one]
  split
  · subst j
    norm_num
    ring
  unfold recWeight
  ring

theorem norm_symbol_eq {S A : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (h₃ : A^2 = 1 + X*S^2)
    {n b κ d t D q : ℝ} {g : ℕ} (hn : 0 < n)
    (hb : b/n=d+D) (hk : κ/n=1+t) (hg : 2*g/n=1-q-d-3*n⁻¹) :
    C (n⁻¹^2) * symbolAt (potential S A n b κ) (drift S A n b) (S^2) g =
      normSymbol t D d q n⁻¹ := by
  ext j
  rw [coeff_C_mul,symbol_coeff hs h₁ h₂ h₃,normSymbol,coeff_mk,entry]
  have hb' := (div_eq_iff hn.ne').mp hb
  have hk' := (div_eq_iff hn.ne').mp hk
  have hg' : (g:ℝ) = ((1-q-d-3*n⁻¹)*n)/2 := by linarith [(div_eq_iff hn.ne').mp hg]
  rw [hb',hk',hg']
  split
  · subst j
    push_cast
    field_simp
    ring
  unfold recWeight
  field_simp
  ring

theorem norm_column_eq {S A : PowerSeries ℝ}
    (hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ))
    (h₁ : euler S = A-S) (h₂ : euler A = X*S) (h₃ : A^2 = 1 + X*S^2)
    {n b κ d t D q : ℝ} {g Q : ℕ} (hn : 0 < n)
    (hb : b/n=d+D) (hk : κ/n=1+t) (hg : 2*g/n=1-q-d-3*n⁻¹)
    (hq : 2*Q/n=q) (a : ℝ) :
    C (n⁻¹^2) * column (potential S A n b κ) (drift S A n b) (S^2) a g Q =
      normColumn a t D d q n⁻¹ := by
  have he : PowerSeries.mk waveFactor = S^2 := by
    ext j
    rw [coeff_mk,(square_coeff hs h₁ h₂ h₃ j).2.2]
    rfl
  have hu := norm_symbol_eq hs h₁ h₂ h₃ hn hb hk hg
  have hv := norm_symbol_eq hs h₁ h₂ h₃ hn hb hk
    (show 2*((g+Q:ℕ):ℝ)/n=1-0-d-3*n⁻¹ by push_cast; rw [mul_add,add_div,hg,hq];ring)
  have hc : q*(q-2*n⁻¹) = n⁻¹^2*(4*Q*((Q:ℝ)-1)) := by rw [← hq]; field_simp; ring
  dsimp only [column,normColumn]
  rw [← hu,← hv,he,hc,map_mul C (n⁻¹^2)]
  ring

open scoped PowerSeries.WithPiTopology
open Filter Topology

theorem norm_column_limit {a t D d q : ℝ} {T E f g r : ℕ → ℝ}
    (ht : Tendsto T atTop (𝓝 t)) (he : Tendsto E atTop (𝓝 D))
    (hf : Tendsto f atTop (𝓝 d)) (hg : Tendsto g atTop (𝓝 q))
    (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => normColumn a (T i) (E i) (f i) (g i) (r i)) atTop
      (𝓝 (normColumn a t D d q 0)) := by
  have aux {p : ℕ → ℝ} {v : ℝ} (hp : Tendsto p atTop (𝓝 v)) :
      Tendsto (fun i => normSymbol (T i) (E i) (f i) (p i) (r i)) atTop
        (𝓝 (normSymbol t D d v 0)) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]
    intro j
    simp only [normSymbol,coeff_mk,entry]
    split <;> repeat' first | assumption | exact tendsto_const_nhds | apply Tendsto.mul | apply Tendsto.sub | apply Tendsto.add
  have hh := aux hg
  have hh' := aux (tendsto_const_nhds (x:=(0:ℝ)))
  have hc := (WithPiTopology.continuous_C (R:=ℝ)).continuousAt.tendsto.comp
    (hg.mul (hg.sub (hr.const_mul 2)))
  simp only [Function.comp_def] at hc
  dsimp only [normColumn]
  exact ((hh.add (tendsto_const_nhds.mul ((hh.add hh').add
    (hc.mul tendsto_const_nhds)))).add (tendsto_const_nhds.mul hh'))

end CriticalDimensionCheungHillmanRemmenPlanar
