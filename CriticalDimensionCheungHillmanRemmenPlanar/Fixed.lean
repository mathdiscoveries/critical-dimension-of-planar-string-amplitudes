module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.LimitRows
public import CriticalDimensionCheungHillmanRemmenPlanar.Bounded

/-!
# Partial waves of bounded depth along sequences of levels

When the ratio (λ−1)/n has a limit, use the level-specific dimension
near the critical ratio and the affine dimension further away.
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset Filter Topology PowerSeries

set_option maxHeartbeats 1200000 in
theorem ordinary_rows {B : ℝ} (hb : 0 < B) (L k : ℝ) :
    let v := fun p : ℕ => ((3*k^2-2*B)/(12*B))^p/(Nat.factorial p : ℝ)
    ∀ p : ℕ, 0 < p → 4*p*B*v p = ∑ g ∈ range p, scaledEntry 1 p g L 0 B k*v g := by
  intro v p hp
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hz (g : ℕ) (hg : g ∈ range q) :
      scaledEntry 1 (q+1) g L 0 B k*v g = 0 := by
    have h := mem_range.mp hg
    simp [scaledEntry,normalizedWeight,zero_pow (by omega : q+1-g ≠ 0),
      zero_pow (by omega : q+1-g-1 ≠ 0)]
  have he : scaledEntry 1 (q+1) q L 0 B k = (3*k^2-2*B)/3 := by
    unfold scaledEntry normalizedWeight
    rw [show q+1+1-q=2 by omega,show (q+1)/1-q/1=1 by omega]
    norm_num [Nat.factorial]
    ring
  rw [sum_range_succ,sum_eq_zero hz,zero_add,he]
  unfold v
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
/-- Produce one normalized solution, with the endpoint sign implication. -/
theorem normalized_solution {a D : ℝ} (ha : 0 < a) (hd : 3 < D)
    (l L d : ℕ) {B k : ℝ} (h : d = 1 ∨ d = 2 ∧ 3*k^2=2*B)
    (hb : (D-3)/2+l+1 = ((l+2*L+1:ℕ):ℝ)*B+2-2*L)
    (hk' : ((l+2*L:ℕ):ℝ)+a = ((l+2*L+1:ℕ):ℝ)*k) :
    let n := l+2*L+1
    let x := (n:ℝ)⁻¹
    ∃ u : ℕ → ℝ, u 0 = 1 ∧
      (∀ p : ℕ, 4*p*(B+x*((p:ℝ)+1-2*L))*u p =
        ∑ g ∈ range p, scaledEntry d p g L x B k*u g) ∧
      (0 < u L → ∀ c, IsCoeffs a D n c → 0 < c l) := by
  intro n x
  let μ := (D-3)/2
  let b := μ+l+1
  let m := l+2*L
  let κ := (m:ℝ)+a
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hk : 0 < κ := by unfold κ; positivity
  have hμ : 0 < μ := by unfold μ; linarith
  have hb' : 0 < b := by unfold b; positivity
  let S : PowerSeries ℝ := PowerSeries.mk fun j=> 1/(Nat.factorial (2*j+1) : ℝ)
  let P : PowerSeries ℝ := PowerSeries.mk fun j=> (κ^2/4)^j /
    (rise b j * (Nat.factorial j : ℝ))
  have hs : ∀ j, coeff j S = 1 / (Nat.factorial (2*j+1) : ℝ) :=
    fun j => coeff_mk _ _
  have hp : ∀ j, coeff j P = (κ^2/4)^j / (rise b j * (Nat.factorial j : ℝ)) :=
    fun j => coeff_mk _ _
  let H := P*S⁻¹^n
  refine ⟨fun p => x^(p/d)*coeff p H,?_,?_,?_⟩
  · have h₀ : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply,hs]; norm_num
    have h₁ : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply,hp]
      simp [rise]
    simp [H,coeff_zero_eq_constantCoeff_apply,h₀,h₁]
  · intro p
    have he := wave_rows hs hb' hp n p
    change b = (n:ℝ)*B+2-2*L at hb
    change κ = (n:ℝ)*k at hk'
    rw [show B+x*((p:ℝ)+1-2*L)=x*(p+b-1) by rw [hb]; unfold x; field_simp; ring]
    rw [show 4*p*(x*(p+b-1))*(x^(p/d)*coeff p H) =
      x*x^(p/d)*(4*p*(p+b-1)*coeff p H) by ring]
    dsimp only at he
    unfold H
    rw [he,mul_sum]
    refine sum_congr rfl (fun g hg => ?_)
    have hr := normalize_weight (B:=B) (k:=k) (L:=L) (mem_range.mp hg) hn h
    rw [← hb,← hk'] at hr
    unfold scaledEntry x
    dsimp only
    rw [mul_assoc _ (normalizedWeight ..),← mul_assoc (normalizedWeight ..),hr]
    ring
  intro hpos c hc
  have ht := project_series hs hk μ hμ l L (P:=P) hp
  dsimp only at ht
  change κ^m * project μ 1 l m (residue (m+a) m) = _ at ht
  rw [expansion_identity.mp hc,project_extract hμ (by unfold m; omega)] at ht
  have hu : 0 < coeff L H := pos_of_mul_pos_right hpos (by unfold x; positivity)
  have hv : 0 < κ^m * (c l * rise μ l) := by
    rw [ht]
    exact mul_pos (by positivity) hu
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hv (by positivity)) (rise_pos hμ l).le

theorem fixed_aux {d : ℕ} {a : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {t : ℝ} (ht : Tendsto
      (fun i => (a i-1)/(n i:ℝ)) atTop (𝓝 t))
    (ha : ∀ i, 6 < a i) {B : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hB : 0 < B) (h1 : ∀ i, 1 ≤ b i)
    (hd : ∀ i, d = 1 ∨ d = 2 ∧ 3*(1+(a i-1)/(n i:ℝ))^2=2*b i)
    (L : ℕ) (v : ℕ → ℝ) (h0 : v 0 = 1) (hv : 0 < v L)
    (hr : ∀ p : ℕ, 0 < p → 4*p*B*v p =
      ∑ g ∈ range p, scaledEntry d p g L 0 B (1+t)*v g) :
    ∀ᶠ i in atTop, ∀ l : ℕ, n i = l+2*L+1 → ∀ c,
      IsCoeffs (a i) (7+(n i:ℝ)*(2*b i-2)) (n i) c → 0 < c l := by
  let x := fun i => (n i:ℝ)⁻¹
  let k := fun i => 1+(a i-1)/(n i:ℝ)
  have hs (i : ℕ) : ∃ u : ℕ → ℝ, 2*L+1 ≤ n i →
      u 0 = 1 ∧ (∀ p : ℕ, 4*p*(b i+x i*((p:ℝ)+1-2*L))*u p =
        ∑ g ∈ range p, scaledEntry d p g L (x i) (b i) (k i)*u g) ∧
      (0 < u L → ∀ l : ℕ, n i = l+2*L+1 → ∀ c,
        IsCoeffs (a i) (7+(n i:ℝ)*(2*b i-2)) (n i) c → 0 < c l) := by
    by_cases hi : 2*L+1 ≤ n i
    · let j := n i-(2*L+1)
      have he : n i = j+2*L+1 := by unfold j; omega
      have hn' : 0 < (n i:ℝ) := by exact_mod_cast (show 0 < n i by omega)
      have hj : (n i:ℝ) = (j:ℝ)+2*L+1 := by exact_mod_cast he
      have hD : 3 < 7+(n i:ℝ)*(2*b i-2) := by nlinarith [h1 i]
      obtain ⟨u,hu,hp,hc⟩ := normalized_solution (by linarith [ha i] : 0 < a i)
        hD j L d (hd i) (by rw [← he,hj]; ring)
        (by rw [← he]; push_cast; field_simp; linarith)
      rw [← he] at hp hc
      refine ⟨u,fun _ => ⟨hu,hp,fun hp' l hl => ?_⟩⟩
      rw [show l=j by omega]
      exact hc hp'
    exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose u hu using hs
  have he := hn.eventually (eventually_ge_atTop (2*L+1))
  have hx : Tendsto x atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have hw := scaled_limit (d:=d) hB hx hb (ht.const_add 1) u v
    (he.mono (fun i hi => (hu i hi).1.trans h0.symm))
    (fun p _ => he.mono (fun i hi => (hu i hi).2.1 p)) hr L
  filter_upwards [he,hw.eventually (lt_mem_nhds hv)] with i hi hi'
  exact (hu i hi).2.2 hi'

end CriticalDimensionCheungHillmanRemmenPlanar
