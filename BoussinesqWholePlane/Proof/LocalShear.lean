/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.CovectorSign
/-!
# From entrywise shear accuracy and the covector equation to the perturbation estimates

On a return window, parametrized by the window variable `x ∈ [0, 3]`, the incident covector
`k = (v, w)` is transported by `k' = -Mᵀ k/(δ ρ)`, where `M = [[a, b], [c, d]]` is the normalized
velocity gradient. The geometric input is that each entry of `M` is within `δ^10` of the
corresponding entry of the nilpotent shear `(x/ρ) ν^⊥ ⊗ ν`, with `ν = (δ, L)` a unit vector,
`ν^⊥ = (L, -δ)` and `ρ = √L`. This module packages that input as `LocalShear` and converts it
into the abstract perturbed system `Covector δ L ρ` of `Covector.lean` for the rescaled covector
`(X, Y) = δ (v, w)`, so that all estimates proved for `Covector` (the subsection "Controlling
the covector without exponential loss" of the companion, page 37) apply to it.

## Main definitions

* `LocalShear δ L ρ`: the entries `a, b, c, d`, the covector `(v, w)` with `(v, w)(0) = (1, 0)`,
  its transport equation on `[0, 3]`, and the four entrywise `δ^10` accuracy bounds.
* `LocalShear.remainder`: the contribution of one column of the matrix error to the equation
  for `δ (v, w)`.
* `LocalShear.cov`: the `Covector δ L ρ` system built from a `LocalShear`.
* `LocalShear.work`: the quadratic form `k · M k^⊥` with `k^⊥ = (-w, v)`.

## Main results

* `LocalShear.first`, `LocalShear.second`: the components of `cov` are `v` and `w`.
* `LocalShear.stress`: `cov.stress = δ² · work`.
* `LocalShear.size`: `cov.P = δ² (v² + w²)`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}

/-- Local data of a nearly nilpotent shear on a return window, in the window variable
`x ∈ [0, 3]`: the entries `a, b, c, d` of the normalized velocity gradient `M = [[a, b], [c, d]]`
and the components `v, w` of the incident covector. The covector starts at `(1, 0)` and solves
`(v, w)' = -Mᵀ (v, w)/(δ ρ)` on `[0, 3]`, and each entry of `M` is within `δ^10` of the
corresponding entry of `(x/ρ) (L, -δ) ⊗ (δ, L)`. The parameters satisfy `0 < δ ≤ 1/1000`,
`L ≥ 9/10`, `δ² + L² = 1` and `ρ = √L`. -/
structure LocalShear (δ L ρ : ℝ) where
  /-- Entry `M₁₁` of the normalized velocity gradient, as a function of the window variable; it
  multiplies `v` in the equation for `v`. Close to `(x/ρ) L δ`. -/
  a : ℝ → ℝ
  /-- Entry `M₁₂` of the normalized velocity gradient; it multiplies `v` in the equation for `w`.
  Close to `(x/ρ) L²`. -/
  b : ℝ → ℝ
  /-- Entry `M₂₁` of the normalized velocity gradient; it multiplies `w` in the equation for `v`.
  Close to `-(x/ρ) δ²`. -/
  c : ℝ → ℝ
  /-- Entry `M₂₂` of the normalized velocity gradient; it multiplies `w` in the equation for `w`.
  Close to `-(x/ρ) δ L`. -/
  d : ℝ → ℝ
  /-- First component of the incident covector, as a function of the window variable `x`. -/
  v : ℝ → ℝ
  /-- Second component of the incident covector, as a function of the window variable `x`. -/
  w : ℝ → ℝ
  /-- The small component `δ` of the shear direction is positive. -/
  pos : 0 < δ
  /-- Smallness of the parameter: `δ ≤ 1/1000`. -/
  small : δ ≤ 1/1000
  /-- The large component of the shear direction satisfies `L ≥ 9/10`. -/
  up : 9/10 ≤ L
  /-- The shear direction `(δ, L)` is a unit vector: `δ² + L² = 1`. -/
  circle : δ^2+L^2=1
  /-- `ρ` squares to `L`. -/
  root : ρ^2=L
  /-- `ρ` is positive, so that `ρ = √L`. -/
  rt : 0 < ρ
  /-- Initial value `v 0 = 1`: the covector starts at `(1, 0)`. -/
  left : v 0=1
  /-- Initial value `w 0 = 0`. -/
  zero : w 0=0
  /-- For every `x ∈ [0, 3]`, `v` is differentiable at `x` with
  `v' x = -(a x v x + c x w x)/(δ ρ)`. -/
  dv : ∀ x ∈ Icc (0:ℝ) 3, HasDerivAt v (-(a x*v x+c x*w x)/(δ*ρ)) x
  /-- For every `x ∈ [0, 3]`, `w` is differentiable at `x` with
  `w' x = -(b x v x + d x w x)/(δ ρ)`. -/
  dw : ∀ x ∈ Icc (0:ℝ) 3, HasDerivAt w (-(b x*v x+d x*w x)/(δ*ρ)) x
  /-- Entrywise accuracy `|a x - (x/ρ) L δ| ≤ δ^10` for `x ∈ [0, 3]`. -/
  A : ∀ x ∈ Icc (0:ℝ) 3, |a x - x/ρ*L*δ| ≤ δ^10
  /-- Entrywise accuracy `|b x - (x/ρ) L²| ≤ δ^10` for `x ∈ [0, 3]`. -/
  B : ∀ x ∈ Icc (0:ℝ) 3, |b x - x/ρ*L*L| ≤ δ^10
  /-- Entrywise accuracy `|c x + (x/ρ) δ²| ≤ δ^10` for `x ∈ [0, 3]`. -/
  C : ∀ x ∈ Icc (0:ℝ) 3, |c x + x/ρ*δ*δ| ≤ δ^10
  /-- Entrywise accuracy `|d x + (x/ρ) δ L| ≤ δ^10` for `x ∈ [0, 3]`. -/
  D : ∀ x ∈ Icc (0:ℝ) 3, |d x + x/ρ*δ*L| ≤ δ^10

namespace LocalShear
variable (h : LocalShear δ L ρ)

/-- The remainder produced by one column of the matrix error in the equation for the rescaled
covector `δ (v, w)`: for real numbers `a`, `c` (a column of `M` at window time `x`) and `r` (the
matching component of the shear direction, `δ` or `L`),
`remainder x a c r = -((a - (x/ρ) L r) (δ v x) + (c + (x/ρ) δ r) (δ w x))`. -/
def remainder (x a c r : ℝ) :=
  -((a-x/ρ*L*r)*(δ*h.v x)+(c+x/ρ*δ*r)*(δ*h.w x))

/-- If the column `(a, c)` is `δ^10`-accurate, i.e. `|a - (x/ρ) L r| ≤ δ^10` and
`|c + (x/ρ) δ r| ≤ δ^10`, then
`|remainder x a c r| ≤ δ^10 (|δ v x| + |δ w x|)`. No restriction on `x` is needed. -/
lemma re_bound (x a c r : ℝ) (e : |a-x/ρ*L*r| ≤ δ^10)
    (f : |c+x/ρ*δ*r| ≤ δ^10) :
    |h.remainder x a c r| ≤ δ^10*(|δ*h.v x|+|δ*h.w x|) := by
  rw [remainder,abs_neg,mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul (a-_),abs_mul (c+_)]
  exact add_le_add (mul_le_mul_of_nonneg_right e (abs_nonneg _))
    (mul_le_mul_of_nonneg_right f (abs_nonneg _))

/-- Algebraic splitting of the transport rate into shear term plus remainder: for all real
`x, a, c, r`, using only `δ > 0`, `ρ > 0` and `ρ² = L`,
`δ · (-(a v x + c w x)/(δ ρ)) = x r (-L (δ v x) + δ (δ w x))/(δ L) + remainder x a c r/(δ ρ)`.
With `(a, c, r)` equal to `(a x, c x, δ)` or `(b x, d x, L)` this turns the equations for `v`
and `w` into the two equations of the `Covector` system. -/
lemma rate (x a c r : ℝ) :
    δ*(-(a*h.v x+c*h.w x)/(δ*ρ)) =
      x*r*(-L*(δ*h.v x)+δ*(δ*h.w x))/(δ*L) + h.remainder x a c r/(δ*ρ) := by
  have n := h.pos
  have p := h.rt
  unfold remainder
  generalize h.v x = v
  generalize h.w x = w
  rw [←h.root]
  field_simp
  ring

/-- The abstract perturbed shear system `Covector δ L ρ` determined by a `LocalShear`: the
unknowns are `X = δ v`, `Y = δ w`, and the remainders are
`E x = remainder x (a x) (c x) δ`, `F x = remainder x (b x) (d x) L`. The differential
equations come from `rate` and the bounds `|E|, |F| ≤ δ^10 (|X| + |Y|)` from `re_bound` and the
entrywise accuracy of `a, b, c, d`. -/
def cov : Covector δ L ρ where
  X x := δ*h.v x
  Y x := δ*h.w x
  E x := h.remainder x (h.a x) (h.c x) δ
  F x := h.remainder x (h.b x) (h.d x) L
  pos := h.pos
  small := h.small
  up := h.up
  circle := h.circle
  root := h.root
  rt := h.rt
  start := by rw [h.left,mul_one]
  zero := by rw [h.zero,mul_zero]
  dx x hx := ((h.dv x hx).const_mul δ).congr_deriv (h.rate _ _ _ _)
  dy x hx := ((h.dw x hx).const_mul δ).congr_deriv (h.rate _ _ _ _)
  err₁ x hx := h.re_bound _ _ _ δ (h.A x hx) (h.C x hx)
  err₂ x hx := h.re_bound _ _ _ L (h.B x hx) (h.D x hx)

/-- The horizontal component `X/δ` of the system `cov` is the first covector component: for
every real `x`, `h.cov.horizontal x = v x`. -/
lemma first (x : ℝ) : h.cov.horizontal x = h.v x := by
  exact mul_div_cancel_left₀ _ h.pos.ne'

/-- The vertical component `Y/δ` of the system `cov` is the second covector component: for
every real `x`, `h.cov.vertical x = w x`. -/
lemma second (x : ℝ) : h.cov.vertical x = h.w x := by
  exact mul_div_cancel_left₀ _ h.pos.ne'

/-- The quadratic form `k · M k^⊥` of the normalized velocity gradient `M = [[a, b], [c, d]]` on
the covector `k = (v, w)`, with `k^⊥ = (-w, v)`, at window time `x`:
`work x = v x (-a x w x + b x v x) + w x (-c x w x + d x v x)`. -/
def work (x : ℝ) :=
  h.v x*(-h.a x*h.w x+h.b x*h.v x)+h.w x*(-h.c x*h.w x+h.d x*h.v x)

/-- For every real `x`, the stress `(x/ρ) J² + (E Y - F X)` of the system `cov`, where
`J = -L X + δ Y`, equals `δ² · work x`. This is a polynomial identity: the model shear
contributions to `E Y - F X` cancel against `(x/ρ) J²`. -/
lemma stress (x : ℝ) : h.cov.stress x = δ^2 * h.work x := by
  simp only [Covector.stress,Covector.cross,Covector.rot,cov,work,remainder]
  ring

/-- For every real `x`, the squared length `P = X² + Y²` of the rescaled covector of `cov` is
`δ² (v x ² + w x ²)`. -/
lemma size (x : ℝ) : h.cov.P x = δ^2 * (h.v x^2+h.w x^2) := by
  simp only [Covector.P,cov]
  ring

end LocalShear

end
end BoussinesqWholePlane.Return
