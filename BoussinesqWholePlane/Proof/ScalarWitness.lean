/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarDomain

/-! # Recovering the prescribed jet from the canonical solution

A `Datum T K bc` packages a scalar mode `m` (coefficients `p > 0`, `q` and a positive homogeneous
solution on `[0, T]`), a positive continuous weight `gauge.w` on `[0, T]` and the coefficient
jet `a = (-q, p', p)`, so that the pointwise pairing `scalar a x = a₀ x₀ + a₁ x₁ + a₂ x₂`
applied to a jet `x = (Y, Y', Y'')` is the transverse operator `(p Y')' - q Y`. The Boolean
`bc` selects the boundary condition: `bc = true` is the two-endpoint problem `Y 0 = Y T = 0`,
`bc = false` the initial-value problem `Y 0 = Y' 0 = 0`.

This module translates between the two descriptions of a solution of `(p Y')' - q Y = g` for a
continuous right-hand side `g` on `[0, T]`: as a jet `x` in `Domain bc` with `scalar a x = g`,
and as a pair `(y, z)` of value and flux `z = p y'` solving the first-order system
`Mode.Equation` (`y' = z / p`, `z' = q y + g`), where `g` is extended to `ℝ` by its endpoint
values (`Endpoint.extend`).

## Main results

* `Datum.canonical`: for `A ≥ 0` and `|g| ≤ A * gauge.w` there is a solution `(y, z)` of the
  system with the boundary condition selected by `bc`, satisfying the weighted estimates `Bounds`,
  and unique on `[0, T]`; it is `Weight.initial_value` (`bc = false`) resp. `Weight.endpoints`
  (`bc = true`) of `Proof/ScalarBoundary.lean`, applied to the hypotheses stored in the datum.
* `Datum.to_flux`: a jet in `Domain bc` with `scalar a x = g` yields a solution `(Y, Z)` of the
  system with the same boundary condition, with `Y = x 0` and `Z / p = x 1` on `[0, T]`.
* `Datum.recover_jet`: conversely a solution `(y, z)` of the system with the boundary condition
  yields a jet `x = (y, z / p, (z / p)')` in `Domain bc` with `scalar a x = g`.

The three are combined in `Proof/ScalarControl.lean` into the well-posedness of the weighted
scalar problem (companion section "Bounding the endpoint adjustment", page 28; the solution
operator itself is that of "An inverse that retains small early values", page 27).
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open Endpoint
open scoped ContDiff
variable {bc : Bool}
namespace Datum
variable (d : Datum T K bc) {g : Line T} {y z : ℝ → ℝ}

/-- Existence, weighted bounds and uniqueness for the scalar transverse problem of a datum `d`,
with either boundary condition. Let `A ≥ 0` and let `g` be continuous on `[0, T]` with
`|g t| ≤ A * d.gauge.w t` for all `t ∈ [0, T]`. Then there are `y z : ℝ → ℝ` solving the system
`y' = z / p`, `z' = q y + g` on `[0, T]` (with `g` extended to `ℝ` by its endpoint values), with
`y 0 = 0` in both cases and in addition `y T = 0` if `bc = true`, resp. `z 0 = 0` if `bc = false`,
such that the weighted estimates `Bounds d.m K A` hold with respect to the weight `d.gauge.w`
(pointwise bounds on `[0, T]` for `y`, `z / p` and `(z / p)'` by explicit constants, linear in
`A`, times the weight); and every solution `(Y, Z)` of the same system with the same boundary
conditions agrees with `(y, z)` on `[0, T]`. -/
lemma canonical (a : 0 ≤ A) (g : Line T)
    (h : ∀ t, |g t| ≤ A * d.gauge.w t) :
    ∃ y z, d.m.Equation (extend d.m.time g) y z ∧ y 0=0 ∧
      (if bc then y T=0 else z 0=0) ∧
      Bounds d.m K A (extend d.m.time d.gauge.w) y z ∧
      ∀ Y Z, d.m.Equation (extend d.m.time g) Y Z → Y 0=0 →
        (if bc then Y T=0 else Z 0=0) →
        EqOn Y y (Icc 0 T) ∧ EqOn Z z (Icc 0 T) := by
  have t := d.m.time
  have u (s) (hs : s ∈ Icc 0 T) :
      |extend t g s| ≤ A * extend t d.gauge.w s := by
    rw [extend_eq t _ _ hs,extend_eq t _ _ hs]
    exact h _
  cases bc
  · exact d.weight.initial_value d.coef d.extra a (extend_c t g) u
  · exact d.weight.endpoints d.coef d.extra a (extend_c t g) u

/-- From a jet to a solution in value-flux form. Let `d` be a datum and `g` continuous on
`[0, T]`. If the jet `x` lies in `Domain bc` (so `x = (Y, Y', Y'')` on `[0, T]` with `Y 0 = 0`
and in addition `Y T = 0` if `bc = true`, resp. `Y' 0 = 0` if `bc = false`) and
`scalar d.a x = g`, i.e. `-q x₀ + p' x₁ + p x₂ = g` on `[0, T]`, then there are `Y Z : ℝ → ℝ`
solving `Y' = Z / p`, `Z' = q Y + g` on `[0, T]` (with `g` extended to `ℝ` by its endpoint
values), with `Y 0 = 0` and in addition `Y T = 0` if `bc = true`, resp. `Z 0 = 0` if
`bc = false`, and such that `Y = x 0` and `Z / p = x 1` (i.e. `Z = p x₁`, the flux) at every
point of `[0, T]`. -/
lemma to_flux (x : Jet T) (hx : Domain bc x) (k : scalar d.a x = g) :
    ∃ Y Z, d.m.Equation (extend d.m.time g) Y Z ∧ Y 0=0 ∧
      (if bc then Y T=0 else Z 0=0) ∧
      ∀ s : Icc (0:ℝ) T, Y s=x 0 s ∧ Z s/d.m.p s=x 1 s := by
  obtain ⟨Y,V,l,r,h⟩ := hx
  refine ⟨Y,d.m.p*V,?_,l,?_,?_⟩
  · intro t ht
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    obtain ⟨e,w,v,u⟩ := h s
    have hp := d.m.pp _ ht
    constructor
    · rw [Pi.mul_apply,mul_div_cancel_left₀ _ hp.ne']
      exact v
    · change HasDerivAt (d.m.p*V) (d.m.q s*Y s+extend d.m.time g s) s
      convert (d.dp s).mul u using 1
      rw [extend_eq d.m.time _ _ s.property,← k,apply_scalar,d.low,d.high,e,w]
      change d.m.q s * x 0 s + (-d.m.q s*x 0 s+d.a 1 s*x 1 s+d.m.p s*x 2 s) =
        d.a 1 s*x 1 s+d.m.p s*x 2 s
      ring
  · cases bc
    · change V 0=0 at r
      change d.m.p 0 * V 0=0
      rw [r,mul_zero]
    · exact r
  · intro s
    rw [Pi.mul_apply,mul_div_cancel_left₀ _ (d.m.pp s s.property).ne']
    exact ⟨(h s).1,(h s).2.1⟩

/-- From a solution in value-flux form back to a jet. Let `d` be a datum. If `y z : ℝ → ℝ` solve
`y' = z / p`, `z' = q y + g` on `[0, T]` (with `g` continuous on `[0, T]`, extended to `ℝ` by its
endpoint values), `y 0 = 0`, and in addition `y T = 0` if `bc = true`, resp. `z 0 = 0` if
`bc = false`, then there is a jet `x` in `Domain bc` with `scalar d.a x = g`, i.e.
`-q x₀ + p' x₁ + p x₂ = g` on `[0, T]`, such that at every `s ∈ [0, T]`: `y s = x 0 s`,
`z s / p s = x 1 s`, and `z / p` has (two-sided) derivative `x 2 s` at `s`. In the proof the
jet is `(y, z / p, d.last y (z / p) g)` restricted to `[0, T]`. -/
lemma recover_jet (eq : d.m.Equation (extend d.m.time g) y z)
    (l : y 0=0) (r : if bc then y T=0 else z 0=0) :
    ∃ x : Jet T, Domain bc x ∧ scalar d.a x = g ∧
      ∀ s : Icc (0:ℝ) T, y s=x 0 s ∧ (z/d.m.p) s=x 1 s ∧
        HasDerivAt (z/d.m.p) (x 2 s) s := by
  let u : Line T := ⟨_,(show ContinuousOn y (Icc 0 T) from
    fun t ht => (eq t ht).1.continuousAt.continuousWithinAt).domRestrict⟩
  have v' (s : Icc (0:ℝ) T) :=
    (eq _ s.property).2.div (d.dp s) (d.m.pp _ s.property).ne'
  let v : Line T := ⟨_,(show ContinuousOn (z/d.m.p) (Icc 0 T) from
    fun t ht => (v' ⟨t,ht⟩).continuousAt.continuousWithinAt).domRestrict⟩
  have j (s : Icc (0:ℝ) T) : HasDerivAt (z/d.m.p) (d.last u v g s) s := by
    convert v' s using 1
    change (g s-d.a 0 s*y s-d.a 1 s*(z s/d.m.p s))/d.a 2 s = _
    rw [d.low,d.high,extend_eq d.m.time _ _ s.property]
    have := d.m.pp _ s.property
    change (g s - -d.m.q s *y s-d.a 1 s*(z s/d.m.p s))/d.m.p s =
      ((d.m.q s*y s + g s)*d.m.p s-z s*d.a 1 s)/d.m.p s^2
    field_simp
    ring
  refine ⟨![u,v,d.last u v g],⟨y,z/d.m.p,l,?_,fun s =>
    ⟨rfl,rfl,(eq _ s.property).1,j s⟩⟩,d.last_eq _ _ _,fun s => ⟨rfl,rfl,j s⟩⟩
  split
  · simpa [‹bc=true›] using r
  · have c : z 0=0 := by simpa [‹¬bc=true›] using r
    rw [Pi.div_apply,c,zero_div]

end Datum

end
end BoussinesqWholePlane.Transverse
