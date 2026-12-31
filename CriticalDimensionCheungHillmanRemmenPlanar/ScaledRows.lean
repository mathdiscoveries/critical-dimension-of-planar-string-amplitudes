module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import CriticalDimensionCheungHillmanRemmenPlanar.Lower

/-!
# Normalizing the triangular recurrence for bounded depths

The divisor d = 1 gives ordinary scaling by n to the power p.
At the level-specific upper bound d = 2 gives scaling by n to
the power ⌊p/2⌋. The arguments x, B and k stand for 1/n, the
leading part of b/n and κ/n respectively.
-/

@[expose] public noncomputable section

namespace CriticalDimensionCheungHillmanRemmenPlanar

open Finset Filter Topology

/-- Continuous extension of the row multiplier after scaling the unknowns
and dividing the recurrence by the level. -/
def normalizedWeight (d p g : ℕ) (L x B k : ℝ) : ℝ :=
  let r := (p:ℝ)+1-g
  let U := (k^2-1)*r*(2*r-1)/2 + (2-2*B)*r + 2*B-1
  let V := (4*L-3)*r+2-4*L-2*g*(x*(2*g+2-4*L)+2*B-2+2*r)
  x^(p/d-g/d)*V + x^(p/d-g/d-1)*U

set_option maxHeartbeats 1200000 in
theorem normalize_weight {d p g : ℕ} (hg : g < p) {n L B k : ℝ} (hn : 0 < n)
    (hd : d = 1 ∨ d = 2 ∧ 3*k^2 = 2*B) :
    normalizedWeight d p g L n⁻¹ B k * (n⁻¹)^(g/d) =
      n⁻¹ * (n⁻¹)^(p/d) * recWeight n (n*B+2-2*L) (n*k) g (p+1-(g:ℝ)) := by
  let r := (p:ℝ)+1-g
  let U := (k^2-1)*r*(2*r-1)/2 + (2-2*B)*r + 2*B-1
  let V := (4*L-3)*r+2-4*L-2*g*(n⁻¹*(2*g+2-4*L)+2*B-2+2*r)
  change ((n⁻¹)^(p/d-g/d)*V+(n⁻¹)^(p/d-g/d-1)*U) * _ = _
  have he : recWeight n (n*B+2-2*L) (n*k) g (p+1-(g:ℝ)) = n*(V+n*U) := by
    unfold recWeight V U r
    field_simp
    ring
  have hle : g/d ≤ p/d := by rcases hd with rfl|⟨rfl,_⟩ <;> omega
  rw [he,add_mul,mul_right_comm _ V,mul_right_comm _ U,← pow_add,← pow_add,
    Nat.sub_add_cancel hle]
  rcases hle.eq_or_lt with h|h
  · have hu : U = 0 := by
      rcases hd with rfl|⟨rfl,hk⟩
      · omega
      have hr : r = 2 := by
        unfold r
        rw [show p = g+1 by omega]
        push_cast
        ring
      unfold U
      rw [hr]
      linarith
    rw [hu]
    field_simp
    ring
  generalize p/d = P, g/d = G at h ⊢
  rw [show P-G-1+G=P-1 by omega]
  have he' : (n⁻¹)^(P) = (n⁻¹)^(P-1)*n⁻¹ := by
    rw [← pow_succ,show P-1+1=P by omega]
  rw [he']
  field_simp

/-- The scalar multiplying the earlier coefficient, including the factorial. -/
def scaledEntry (d p g : ℕ) (L x B k : ℝ) : ℝ :=
  (2:ℝ)^(2*(p+1-g)-1) / (Nat.factorial (2*(p+1-g)) : ℝ) *
    normalizedWeight d p g L x B k

set_option maxHeartbeats 1200000 in
theorem scaled_limit {d : ℕ} {L B k : ℝ} (hB : 0 < B)
    {x b a : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 B)) (ha : Tendsto a atTop (𝓝 k))
    (u : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (h0 : ∀ᶠ i in atTop, u i 0 = v 0)
    (hu : ∀ p : ℕ, 0 < p → ∀ᶠ i in atTop,
      4*p*(b i+x i*(p+1-2*L))*u i p =
        ∑ g ∈ range p, scaledEntry d p g L (x i) (b i) (a i)*u i g)
    (hv : ∀ p : ℕ, 0 < p → 4*p*B*v p = ∑ g ∈ range p, scaledEntry d p g L 0 B k*v g)
    (p : ℕ) : Tendsto (fun i => u i p) atTop (𝓝 (v p)) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact tendsto_const_nhds.congr' (EventuallyEq.symm h0)
    have hp' := Nat.pos_of_ne_zero hp
    have ht : Tendsto (fun i => ∑ g ∈ range p,
        scaledEntry d p g L (x i) (b i) (a i)*u i g) atTop
        (𝓝 (∑ g ∈ range p, scaledEntry d p g L 0 B k*v g)) := by
      apply tendsto_finsetSum
      intro g hg
      refine Tendsto.mul ?_ (ih g (mem_range.mp hg))
      have hc : Continuous (fun w : ℝ × ℝ × ℝ =>
          scaledEntry d p g L w.1 w.2.1 w.2.2) := by
        unfold scaledEntry normalizedWeight
        fun_prop
      exact (hc.tendsto (0,B,k)).comp (hx.prodMk_nhds (hb.prodMk_nhds ha))
    have hd : Tendsto (fun i => 4*(p:ℝ)*(b i+x i*(p+1-2*L))) atTop (𝓝 (4*p*B)) := by
      simpa only [zero_mul,add_zero] using
        (hb.add (hx.mul_const ((p:ℝ)+1-2*L))).const_mul (4*(p:ℝ))
    have hpos : 0 < 4*(p:ℝ)*B := by positivity
    rw [← hv p hp'] at ht
    have h := ht.div hd hpos.ne'
    rw [mul_div_cancel_left₀ _ hpos.ne'] at h
    refine h.congr' ?_
    filter_upwards [hu p hp',hd.eventually (lt_mem_nhds hpos)] with i hi h'
    exact (div_eq_iff (ne_of_gt h')).mpr (hi.symm.trans (mul_comm _ _))

end CriticalDimensionCheungHillmanRemmenPlanar
