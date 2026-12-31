/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-! # Finite-time localization of periodic flows by slow modulation

Two-scale calculus for fields that are periodic in a fast space variable and compactly
supported in a slow one. A profile is a scalar function of `(ε,t,x,X) ∈ ℝ × ℝ × ℝ² × ℝ²`
(`Box`), where `ε` is the modulation parameter, `t` the time, `x` the fast (physical) position
and `X` the slow position; the physical field is obtained by evaluating at `X = εx` (`eval`).
Spatial differentiation of the physical field therefore becomes a fast derivative plus `ε` times
a slow derivative of the profile, and this is the operator `D`. Smoothness, compact slow support
and fast periodicity (the class `Nice`) are preserved by sums, differences, negation, products
and by `D`, and so is vanishing at `ε = 0` on a time interval (`Frozen`) under the spatial `D`.

Throughout, `ℝ²` is `ℝ × ℝ` with Mathlib's product (sup) norm, and likewise for `Box`.

## Main definitions

* `Pt`, `Box`, `Scalar`: the plane, the extended variable space `(ε,t,x,X)`, and profiles on it.
* `eval`: the physical evaluation `(ε,t,x) ↦ (ε,t,x,εx)`.
* `Nice`: smooth, `L`-periodic in both components of `x`, and supported in `‖X‖ ≤ 1`.
* `Axis`, `time`, `hor`, `ver`, `axis`: physical differentiation directions `(dt,dx)`.
* `D`: the two-scale derivative of a profile along an `Axis`.
* `Frozen`: vanishing on the slice `ε = 0`, `t ∈ [0,T]`.

## Main results

* `line`: `D d f z` is the derivative of `f` along the line through `z` in the direction `path d z`.
* `Nice.add`, `Nice.sub`, `Nice.neg`, `Nice.mul`, `Nice.diff`: closure properties of `Nice`.
* `Frozen.diff`: spatial two-scale derivatives of a `Nice`, `Frozen` profile are `Frozen`.
-/
namespace BoussinesqWholePlane.Slow
open Filter Set Topology ContDiff
noncomputable section

/-- A point of the plane, `ℝ × ℝ`, carrying the product (sup) norm. -/
abbrev Pt := ℝ × ℝ
/-- The extended variable space of two-scale profiles: a point is `(ε,t,x,X)` with modulation
parameter `ε : ℝ`, time `t : ℝ`, fast (physical) position `x : Pt` and slow position `X : Pt`. -/
abbrev Box := ℝ × ℝ × Pt × Pt
/-- A two-scale scalar profile: a real function of `(ε,t,x,X) : Box`. -/
abbrev Scalar := Box → ℝ

/-- Physical evaluation point: `eval ε t x = (ε,t,x,εx)`, i.e. the slow variable is set to
`X = εx`. A profile `f` represents the physical field `(t,x) ↦ f (eval ε t x)`. -/
def eval (ε t : ℝ) (x : Pt) : Box := (ε,t,x,ε • x)
/-- The lattice translation `(0,0,(mL,nL),0)` of `Box`: it shifts the fast position `x` by
`(mL,nL)` with `m n : ℤ`, and leaves `ε`, `t` and the slow position `X` unchanged. -/
def off (L : ℝ) (m n : ℤ) : Box := (0,0,(m*L,n*L),0)

/-- `Nice L f`: the profile `f` is `C^∞` on `Box`, is `L`-periodic in each component of the fast
position `x`, and vanishes wherever the slow position `X` has sup norm greater than `1`. -/
structure Nice (L : ℝ) (f : Scalar) : Prop where
  /-- `f` is infinitely differentiable jointly in `(ε,t,x,X)`. -/
  smooth : ContDiff ℝ ∞ f
  /-- Fast periodicity: `f (ε,t,x+(mL,nL),X) = f (ε,t,x,X)` for all integers `m`, `n`. -/
  period : ∀ z m n, f (z+off L m n) = f z
  /-- Compact slow support: `f (ε,t,x,X) = 0` whenever `1 < ‖X‖` (sup norm on `ℝ × ℝ`). -/
  support : ∀ z, 1 < ‖z.2.2.2‖ → f z = 0

/-- A constant direction of differentiation in physical space-time `(t,x)`, with time component
`dt` and space component `dx`. -/
structure Axis where
  /-- The time component of the direction. -/
  dt : ℝ
  /-- The space component of the direction, a vector of the plane. -/
  dx : Pt

/-- The time direction `(dt,dx) = (1,(0,0))`, so that `D time` is `∂_t`. -/
def time : Axis := ⟨1,0⟩
/-- The horizontal space direction `(dt,dx) = (0,(1,0))`, so that `D hor` is `∂_{x₁} + ε ∂_{X₁}`. -/
def hor : Axis := ⟨0,(1,0)⟩
/-- The vertical space direction `(dt,dx) = (0,(0,1))`, so that `D ver` is `∂_{x₂} + ε ∂_{X₂}`. -/
def ver : Axis := ⟨0,(0,1)⟩
/-- The purely spatial direction `(dt,dx) = (0,v)` for a vector `v` of the plane. -/
def axis (v : Pt) : Axis := ⟨0,v⟩
/-- The velocity in `Box` of the physical evaluation point when `(t,x)` moves in the direction
`d` at fixed `ε`: at `z = (ε,t,x,X)` it is `(0,d.dt,d.dx,ε • d.dx)`. It depends on `z` only
through `ε`. -/
def path (d : Axis) (z : Box) : Box := (0,d.dt,d.dx,z.1 • d.dx)
/-- The two-scale derivative of a profile `f` along `d`: `D d f z` is the Fréchet derivative of
`f` at `z = (ε,t,x,X)` applied to `path d z`, i.e. formally
`d.dt ∂_t f + d.dx · ∇_x f + ε d.dx · ∇_X f`. This is the chain-rule expression for the
derivative along `d` of the physical field `(t,x) ↦ f (ε,t,x,εx)`. (As a Fréchet derivative it
is `0` by convention where `f` is not differentiable.) -/
def D (d : Axis) (f : Scalar) : Scalar := fun z => fderiv ℝ f z (path d z)

/-- For a `C^∞` profile `f`, a direction `d` and a point `z` of `Box`, the function
`r ↦ f (z + r • path d z)` of one real variable has derivative `D d f z` at `r = 0`. This is
`HasFDerivAt.hasLineDerivAt` specialized to `f` at `z` in the direction `path d z`. -/
theorem line {f : Scalar} (h : ContDiff ℝ ∞ f) (d : Axis) (z : Box) :
    HasDerivAt (fun r : ℝ => f (z + r • path d z)) (D d f z) 0 :=
  (h.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt (path d z)

variable {L : ℝ} {f g : Scalar}

/-- If `f` and `g` are `Nice L` (smooth, `L`-periodic in the fast variable, supported in
`‖X‖ ≤ 1`), then so is their pointwise sum `f + g`. -/
theorem Nice.add (h : Nice L f) (k : Nice L g) : Nice L (f+g) :=
  ⟨h.smooth.add k.smooth,fun z m n => by simp [h.period,k.period],
    fun z a => by simp [h.support z a,k.support z a]⟩
/-- If `f` and `g` are `Nice L`, then so is their pointwise difference `f - g`. -/
theorem Nice.sub (h : Nice L f) (k : Nice L g) : Nice L (f-g) :=
  ⟨h.smooth.sub k.smooth,fun z m n => by simp [h.period,k.period],
    fun z a => by simp [h.support z a,k.support z a]⟩
/-- If `f` is `Nice L`, then so is `-f`. -/
theorem Nice.neg (h : Nice L f) : Nice L (-f) :=
  ⟨h.smooth.neg, fun z m n => by simp [h.period],fun z a => by simp [h.support z a]⟩
/-- If `f` and `g` are `Nice L`, then so is their pointwise product `f * g`. -/
theorem Nice.mul (h : Nice L f) (k : Nice L g) : Nice L (f*g) :=
  ⟨h.smooth.mul k.smooth,fun z m n => by simp [h.period,k.period],
    fun z a => by simp [h.support z a]⟩

/-- If `f` is `Nice L`, then for every direction `d` its two-scale derivative `D d f` is again
`Nice L`: it is smooth, `L`-periodic in the fast variable, and vanishes where `1 < ‖X‖`. -/
theorem Nice.diff (h : Nice L f) (d : Axis) : Nice L (D d f) := by
  constructor
  · have t : ContDiff ℝ ∞ (path d) := by unfold path; fun_prop
    exact (h.smooth.fderiv_right (m:=∞) (by simp)).clm_apply t
  · intro z m n
    have s : path d (z+off L m n) = path d z := by simp [path,off]
    have t : (fun r : ℝ => f (z + off L m n + r • path d (z+off L m n))) =
        fun r : ℝ => f (z + r • path d z) := by
      funext r
      rw [s,add_right_comm,h.period]
    rw [← (line h.smooth d _).deriv,t,(line h.smooth d _).deriv]
  · intro z hz
    have t : (fun r : ℝ => f (z+r • path d z)) =ᶠ[𝓝 0] fun _ => 0 := by
      have c : Continuous (fun r : ℝ => ‖(z+r • path d z).2.2.2‖) := by fun_prop
      apply (continuousAt_const.eventually_lt (c.continuousAt (x:=0))
        (by simp [hz] : 1 < ‖(z+(0:ℝ) • path d z).2.2.2‖)).mono
      exact fun r hr => h.support _ hr
    rw [← (line h.smooth d _).deriv,t.deriv_eq,deriv_const]

/-- `Frozen T f`: the profile `f` vanishes on the slice `ε = 0` for all times `t ∈ [0,T]`,
i.e. `f (0,t,x,X) = 0` for every fast position `x` and slow position `X`. -/
def Frozen (T : ℝ) (f : Scalar) := ∀ t ∈ Icc (0:ℝ) T, ∀ x X, f (0,t,x,X) = 0

/-- If `f` is `Nice L` and vanishes at `ε = 0` for `t ∈ [0,T]` (`Frozen T f`), then for every
vector `v` of the plane the purely spatial two-scale derivative `D (axis v) f` also vanishes at
`ε = 0` for `t ∈ [0,T]`. (At `ε = 0` this derivative is the fast derivative `v · ∇_x f`.) -/
theorem Frozen.diff {T : ℝ} (h : Nice L f) (b : Frozen T f) (v : Pt) :
    Frozen T (D (axis v) f) := by
  intro t ht x X
  have t' : (fun r : ℝ => f ((0,t,x,X) + r • path (axis v) (0,t,x,X))) = fun _ => 0 := by
    funext r
    simp [path,axis,Prod.mk_add_mk,b t ht]
  rw [← (line h.smooth _ _).deriv,t',deriv_const]

end
end BoussinesqWholePlane.Slow
