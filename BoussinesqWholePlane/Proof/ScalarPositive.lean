/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarBoundary

/-! # Recover the integrating-factor hypotheses from elementary scalar data

The weighted scalar inverse for the transverse equation `(p y')' - q y = f` on `[0,T]` is built
in `ScalarMode` from a `Mode`: a positive homogeneous solution `b` with flux `u = p b'` and the
integrating factor `j = 1/(p b²)`. This module starts instead from elementary data, the structure
`Positive T L`: globally continuous, positive `p` and `b`, the equations `b' = u/p`, `u' = q b`
on `[0,T]` with `u 0 = 0`, and a single constant `L ≥ max 1 T` bounding `1/p`, `|p'|`, `|q|` and
the ratios `b s / b t` for `s ≤ t`. From such data it produces the `Mode` and the first
estimates on it needed for the regularity of `j`.

In the companion, `Positive T L` is the standing choice of `Λ ≥ max(1, S)` made in the subsection
"An inverse that retains small early values" (`L` is `Λ`, `T` is `S`, `b` is `B`), and
`Positive.bound_u` is the first estimate `|p B'| ≤ Λ³ B` of the subsection "Bounding the endpoint
adjustment" (PDF page 28). The bound `|j'| ≤ 3 L⁴ j` that follows it there is `Positive.slope` in
`ScalarData`.

## Main definitions

* `Positive`: the elementary scalar data with one comparison constant `L`.
* `Positive.data`: the associated `Mode T`, with `j = 1/(p b²)` on all of `ℝ`.
* `Positive.derivJ`: the explicit formula `-(p' b² + 2 u b) j²` for the derivative of `j`.

## Main results

* `Positive.bound_u`: `|u t| ≤ L³ b t` on `[0,T]`.
* `Positive.continuousJ`, `Positive.derivativeJ`: `derivJ` is continuous and is the derivative
  of `j` at every point of `[0,T]`.
-/
namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}

variable {L : ℝ}

/-- Elementary data for the transverse scalar equation `(p y')' - q y = f` on `[0,T]`, with one
comparison constant `L`: a coefficient `p` with derivative `dp`, a potential `q`, a positive
homogeneous solution `b` and its flux `u = p b'` (so `(p b')' = q b`), with `u 0 = 0`.
All five functions are defined and continuous on the whole line and `p`, `b` are positive
everywhere, while the differential equations and the bounds by `L` are only required on `[0,T]`.
So for coefficients given on `[0,T]` it suffices to extend them continuously outside the interval,
keeping `p` and `b` positive, with two-sided differentiability of `p`, `b`, `u` at the two
endpoints. -/
structure Positive (T L : ℝ) where
  /-- The leading coefficient `p` of the equation `(p y')' - q y = f`. -/
  p : ℝ → ℝ
  /-- The function serving as the derivative `p'` of `p` on `[0,T]` (see `deriv`). -/
  dp : ℝ → ℝ
  /-- The potential `q` of the equation. -/
  q : ℝ → ℝ
  /-- The positive homogeneous solution `b`, i.e. `(p b')' = q b` on `[0,T]`. -/
  b : ℝ → ℝ
  /-- The flux `u = p b'` of the homogeneous solution. -/
  u : ℝ → ℝ
  /-- `p` is continuous on `ℝ`. -/
  cp : Continuous p
  /-- `dp` is continuous on `ℝ`. -/
  cd : Continuous dp
  /-- `q` is continuous on `ℝ`. -/
  cq : Continuous q
  /-- `b` is continuous on `ℝ`. -/
  cb : Continuous b
  /-- `u` is continuous on `ℝ`. -/
  cu : Continuous u
  /-- `p` is positive at every real `t`, not only on `[0,T]`. -/
  hp : ∀ t, 0 < p t
  /-- `b` is positive at every real `t`, not only on `[0,T]`. -/
  hb : ∀ t, 0 < b t
  /-- The time horizon `T` is positive. -/
  time : 0 < T
  /-- The comparison constant satisfies `1 ≤ L`. -/
  one : 1 ≤ L
  /-- The comparison constant bounds the time horizon: `T ≤ L`. -/
  span : T ≤ L
  /-- At every `t ∈ [0,T]`, `p` has (two-sided) derivative `dp t`. -/
  deriv : ∀ t ∈ Icc 0 T, HasDerivAt p (dp t) t
  /-- At every `t ∈ [0,T]`, `b` has (two-sided) derivative `u t / p t`, i.e. `u = p b'`. -/
  mode : ∀ t ∈ Icc 0 T, HasDerivAt b (u t/p t) t
  /-- At every `t ∈ [0,T]`, `u` has (two-sided) derivative `q t * b t`, i.e. `(p b')' = q b`. -/
  flux : ∀ t ∈ Icc 0 T, HasDerivAt u (q t*b t) t
  /-- The flux vanishes initially: `u 0 = 0`, i.e. `b' 0 = 0`. -/
  init : u 0=0
  /-- Lower bound `p t ≥ 1/L` on `[0,T]`, stated as `1 ≤ L * p t`. -/
  lower : ∀ t ∈ Icc 0 T, 1 ≤ L*p t
  /-- Bound `|p' t| ≤ L` on `[0,T]`. -/
  change : ∀ t ∈ Icc 0 T, |dp t| ≤ L
  /-- Bound `|q t| ≤ L` on `[0,T]`. -/
  potential : ∀ t ∈ Icc 0 T, |q t| ≤ L
  /-- Forward comparison of the homogeneous solution: `b s ≤ L * b t` for `0 ≤ s ≤ t ≤ T`. -/
  compare : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → b s ≤ L*b t

namespace Positive
variable (d : Positive T L)

/-- The `Mode T` (positive homogeneous solution with its integrating factor) determined by
`d : Positive T L`: the same `p`, `q`, `b`, `u`, together with `j t = 1/(p t * b t²)`, defined by
this formula for every real `t` and continuous because `p` and `b` are positive everywhere. -/
def data : Mode T where
  p := d.p
  q := d.q
  b := d.b
  u := d.u
  j t := 1/(d.p t*d.b t^2)
  time := d.time
  cb := d.cb
  cj := continuous_const.div (d.cp.mul (d.cb.pow 2))
    (fun t => by have := d.hp t; have := d.hb t; positivity)
  pp t _ := d.hp t
  bp t _ := d.hb t
  db := d.mode
  du := d.flux
  factor _ _ := rfl

include d in
/-- The comparison constant of a `Positive T L` is positive: `0 < L` (from `1 ≤ L`). -/
lemma lp : 0 < L := zero_lt_one.trans_le d.one

/-- For `d : Positive T L` and `t ∈ [0,T]`, the flux `u = p b'` satisfies `|u t| ≤ L³ * b t`.
Indeed `u t = ∫₀ᵗ q b` because `u' = q b` and `u 0 = 0`, and on `[0,t]` one has `|q| ≤ L`,
`b s ≤ L * b t` and `t ≤ T ≤ L`. -/
lemma bound_u (t : ℝ) (ht : t ∈ Icc 0 T) : |d.u t| ≤ L^3*d.b t := by
  have k := d.lp
  have b := d.hb t
  have v : (∫ s in (0:ℝ)..t, d.q s * d.b s) = d.u t := by
    have e := integral_eq_sub_of_hasDerivAt (f:=d.u) (f':=fun s => d.q s * d.b s)
      (a:=0) (b:=t)
      (by rw [uIcc_of_le ht.1]; exact fun s h => d.flux s ⟨h.1,h.2.trans ht.2⟩)
      ((d.cq.mul d.cb).intervalIntegrable _ _)
    rwa [d.init,sub_zero] at e
  rw [←v,←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=L*(L*d.b t)) (a:=0) (b:=t) (f:=fun s => d.q s*d.b s) ?_).trans
  · rw [sub_zero,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (ht.2.trans d.span)
      (by positivity : 0 ≤ L*(L*d.b t))).trans_eq (by ring)
  rw [uIoc_of_le ht.1]
  intro s hs
  have e : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (d.hb s)]
  exact mul_le_mul (d.potential _ e) (d.compare _ e _ ht hs.2) (d.hb s).le k.le

/-- The candidate derivative of the integrating factor `j = 1/(p b²)` of `d : Positive T L`:
`derivJ s = -(p' s * b s² + 2 * u s * b s) * j s²`, where `p'` is the field `dp`. This is the
quotient rule, using `(p b²)' = p' b² + 2 u b` since `p b' = u`. -/
def derivJ (s : ℝ) := -(d.dp s*d.b s^2+2*d.u s*d.b s) * d.data.j s^2

/-- For `d : Positive T L`, the function `d.derivJ` is continuous on the whole real line. -/
lemma continuousJ : Continuous d.derivJ :=
  (((d.cd.mul (d.cb.pow 2)).add
    ((continuous_const.mul d.cu).mul d.cb)).neg).mul (d.data.cj.pow 2)

/-- For `d : Positive T L` and `t ∈ [0,T]`, the integrating factor `j = 1/(p b²)` of `d.data`
has derivative `d.derivJ t` at `t`. -/
lemma derivativeJ (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt d.data.j (d.derivJ t) t := by
  have hp := d.hp t
  have hb := d.hb t
  convert (hasDerivAt_const t (1:ℝ)).div
    ((d.deriv t ht).mul ((d.mode t ht).pow 2))
    (by simp only [Pi.mul_apply,Pi.pow_apply]; positivity) using 1 <;> try rfl
  unfold derivJ
  simp only [data,Pi.pow_apply,Pi.mul_apply]
  field_simp
  ring
end Positive

end
end BoussinesqWholePlane.Transverse
