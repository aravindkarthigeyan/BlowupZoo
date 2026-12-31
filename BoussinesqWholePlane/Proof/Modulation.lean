/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Fourth

/-! # Spatial and time derivatives on a modulated slice

A space-time field `f(t,x)` on `ℝ × ℝ²`, periodic in `x`, is localized by the slow modulation
`F(ε,t,x,X) = a(X)^k f(a(X) t, x)`, where `a` is a cutoff in the slow variable `X` (physically
`X = εx`, see `BoussinesqWholePlane.Proof.Slow`): the amplitude is scaled by `a(X)^k` and the
clock is slowed by the factor `a(X)`. This module defines the modulation and computes, on the
slice `ε = 0`, the derivatives of a modulated field along the multiscale directions of
`Slow.D`: a space derivative keeps the weight `a^k`, a time derivative raises it to `a^(k+1)`.
These rules are what `slice_transport` in `BoussinesqWholePlane.Proof.Transport` uses to turn
the material derivative of the modulated fields into the modulated material derivative.

## Main definitions

* `Field`: real functions of `(t,x) ∈ ℝ × ℝ²`.
* `baseD`: derivative of a `Field` along a constant space-time direction.
* `PeriodicField`: smooth and `L`-periodic in both space coordinates.
* `Cutoff`: smooth, valued in `[0,1]`, equal to `1` near the origin and to `0` far from it.
* `modulate`: the modulated field `a(X)^k f(a(X) t, x)`.
* `Slice`: the relation `F(0,t,x,X) = a(X)^k f(a(X) t, x)`.

## Main results

* `modulated`: a modulation with exponent `k ≥ 1` of a periodic field is `Nice`.
* `Slice.space`, `Slice.dt`: space and time derivatives of a slice.
-/

namespace BoussinesqWholePlane.Slow
open Set Filter Topology ContDiff MeasureTheory
noncomputable section

/-- Real-valued space-time fields `f(t,x)`: functions on `ℝ × Pt` with the time `t ∈ ℝ` first
and the position `x ∈ Pt = ℝ × ℝ` second. -/
abbrev Field := (ℝ × Pt) → ℝ

/-- Derivative of the space-time field `f` along the constant direction `(d.dt, d.dx)` of the
axis `d`: `baseD d f (t,x)` is the Fréchet derivative of `f` at `(t,x)` applied to `(d.dt, d.dx)`.
Thus `baseD time f = ∂ₜ f`, `baseD hor f = ∂₁ f` and `baseD ver f = ∂₂ f`. -/
def baseD (d : Axis) (f : Field) : Field := fun z => fderiv ℝ f z (d.dt,d.dx)

/-- `PeriodicField L f` says that the space-time field `f` is `C^∞` on all of `ℝ × ℝ²` and
`L`-periodic in each of the two space coordinates (no condition is imposed on the sign of `L`
and no periodicity in time is assumed). -/
structure PeriodicField (L : ℝ) (f : Field) : Prop where
  /-- `f` is jointly `C^∞` in `(t,x)`. -/
  smooth : ContDiff ℝ ∞ f
  /-- `f(t, x + (mL, nL)) = f(t,x)` for all times `t`, points `x` and integers `m`, `n`. -/
  period : ∀ t x (m n : ℤ), f (t,x+((m:ℝ)*L,(n:ℝ)*L)) = f (t,x)

/-- `Cutoff a` says that `a : ℝ² → ℝ` is a `C^∞` cutoff of the unit ball: it takes values in
`[0,1]`, equals `1` where `‖X‖ < 1/2` and vanishes where `‖X‖ > 1`. The norm is the sup norm of
`ℝ × ℝ`, so the balls are squares. -/
structure Cutoff (a : Pt → ℝ) : Prop where
  /-- `a` is `C^∞` on `ℝ²`. -/
  smooth : ContDiff ℝ ∞ a
  /-- `0 ≤ a X ≤ 1` for every `X`. -/
  values : ∀ x, a x ∈ Icc (0:ℝ) 1
  /-- `a X = 1` whenever `‖X‖ < 1/2`. -/
  core : ∀ x, ‖x‖ < 1/2 → a x = 1
  /-- `a X = 0` whenever `‖X‖ > 1`. -/
  outside : ∀ x, 1 < ‖x‖ → a x = 0

/-- The slow modulation of the space-time field `f` by the profile `a` with exponent `k`: the
function `(ε,t,x,X) ↦ a(X)^k f(a(X) t, x)` on the multiscale domain `Box`. It does not depend on
`ε`; the amplitude is scaled by `a(X)^k` and the time by `a(X)`. -/
def modulate (a : Pt → ℝ) (k : ℕ) (f : Field) : Scalar :=
  fun z => a z.2.2.2 ^ k * f (a z.2.2.2 * z.2.1, z.2.2.1)

/-- `Slice a k F f` says that on the slice `ε = 0` the multiscale function `F` is the
modulation of `f` with exponent `k`: `F(0,t,x,X) = a(X)^k f(a(X) t, x)` for all `t`, `x`, `X`. -/
def Slice (a : Pt → ℝ) (k : ℕ) (F : Scalar) (f : Field) : Prop :=
  ∀ t x X, F (0,t,x,X) = a X^k * f (a X*t,x)

variable {L : ℝ} {a : Pt → ℝ} {f : Field} {F : Scalar} {k : ℕ}

/-- If `a` is a cutoff and `f` is a smooth `L`-periodic field, then for every exponent `n ≥ 1`
the modulation `modulate a n f` is `Nice L`: it is `C^∞` on `Box`, `L`-periodic in the two fast
space coordinates, and vanishes where `‖X‖ > 1`. -/
theorem modulated (c : Cutoff a) (p : PeriodicField L f) (n : ℕ) (hn : 0 < n) :
    Nice L (modulate a n f) := by
  constructor
  · have v : ContDiff ℝ ∞ (fun z : Box => a z.2.2.2) := c.smooth.comp (by fun_prop)
    exact (v.pow n).mul (p.smooth.comp ((v.mul (by fun_prop)).prodMk (by fun_prop)))
  · rintro ⟨e,t,x,X⟩ m q
    simp [modulate,off,Prod.mk_add_mk,p.period]
  · intro z hz
    simp [modulate,c.outside _ hz,zero_pow hn.ne']

/-- The modulation `modulate a k f` satisfies `Slice a k (modulate a k f) f`, by definition
(for an arbitrary profile `a` and field `f`). -/
theorem mod_slice : Slice a k (modulate a k f) f := fun _ _ _ => rfl

/-- For a `C^∞` field `f`, the function `r ↦ f(t + r d.dt, x + r d.dx)` has derivative
`baseD d f (t,x)` at `r = 0`: `baseD d` is the derivative along the straight line through
`(t,x)` with velocity `(d.dt, d.dx)`. -/
theorem base_line (h : ContDiff ℝ ∞ f) (t : ℝ) (x : Pt) (d : Axis) :
    HasDerivAt (fun r : ℝ => f (t+r*d.dt,x+r • d.dx)) (baseD d f (t,x)) 0 := by
  have l := (h.differentiable (by simp) (t,x)).hasFDerivAt.hasLineDerivAt (d.dt,d.dx)
  exact l

/-- A space derivative preserves a slice with the same exponent: if `F` is `Nice L`, `f` is
`C^∞` and `F(0,t,x,X) = a(X)^k f(a(X) t, x)`, then for every vector `v ∈ ℝ²` the multiscale
derivative `D (axis v) F` satisfies
`D (axis v) F (0,t,x,X) = a(X)^k (∂ᵥ f)(a(X) t, x)`, where `∂ᵥ f = baseD (axis v) f` is the
derivative of `f` in the space direction `v`. (At `ε = 0` the direction of `D (axis v)` has no
slow component, so `a(X)` is not differentiated.) No hypothesis on `a` is needed. -/
theorem Slice.space (hs : Slice a k F f) (h : Nice L F) (hf : ContDiff ℝ ∞ f) (v : Pt) :
    Slice a k (D (axis v) F) (baseD (axis v) f) := by
  intro t x X
  have eq : (fun r : ℝ => F ((0,t,x,X) + r • path (axis v) (0,t,x,X))) =
      fun r : ℝ => a X ^ k * f (a X*t+r*(axis v).dt,x+r • (axis v).dx) := by
    funext r
    simp [path,axis,Prod.mk_add_mk,hs _ _ _]
  exact (line h.smooth (axis v) (0,t,x,X)).unique
    (((base_line hf (a X*t) x (axis v)).const_mul (a X^k)).congr_of_eventuallyEq
      (EventuallyEq.of_eq eq))

/-- A time derivative raises the exponent of a slice by one: if `F` is `Nice L`, `f` is `C^∞`
and `F(0,t,x,X) = a(X)^k f(a(X) t, x)`, then
`D time F (0,t,x,X) = a(X)^(k+1) (∂ₜ f)(a(X) t, x)`, the extra factor `a(X)` coming from the
slowed clock. No hypothesis on `a` is needed. -/
theorem Slice.dt (hs : Slice a k F f) (h : Nice L F) (hf : ContDiff ℝ ∞ f) :
    Slice a (k+1) (D time F) (baseD time f) := by
  intro t x X
  have dd := base_line hf (a X*t) x time
  rw [← mul_zero (a X)] at dd
  have dv := dd.comp 0
    ((hasDerivAt_id' (0:ℝ)).const_mul (a X))
  have eq : (fun r : ℝ => F ((0,t,x,X) + r • path time (0,t,x,X))) =
      fun r => a X^k * f (a X*t+(a X*r)*time.dt,x+(a X*r) • time.dx) := by
    funext r
    simp [path,time,Prod.mk_add_mk,hs _ _ _,mul_add]
  have t' := (line h.smooth time (0,t,x,X)).unique
    ((dv.const_mul (a X^k)).congr_of_eventuallyEq (EventuallyEq.of_eq eq))
  rw [t']; ring

end
end BoussinesqWholePlane.Slow
