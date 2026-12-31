/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Gauge
import BoussinesqWholePlane.Proof.Leray

/-!
# The two-dimensional Piola identity on the label plane

Scalar fields `S` and vector fields `V = S × S` on the label plane `ℝ × ℝ`, the directional
derivatives `D v` (with `dx = D (1,0)`, `dy = D (0,1)`), and the pointwise algebra of smooth
fields needed to expand the Jacobian determinant of a sum of two vector fields.

A determinant error in divergence form can be propagated as part of
the Newton step. The intermediate maps need not be area preserving.
The derivatives below are on an actual two-dimensional label plane.

## Main definitions

* `D`, `dx`, `dy`: directional and coordinate derivatives of a scalar field.
* `div`, `grad`, `jac`: divergence `∂ₓX₁ + ∂ᵧX₂`, gradient, and Jacobian determinant
  `∂ₓX₁ ∂ᵧX₂ - ∂ᵧX₁ ∂ₓX₂` of a vector field `X`.
* `tangent X W = (DX) W`, `coflux X Z = adj(DX) Z`, and the quadratic flux
  `flux Z = (Z₁ ∂ᵧZ₂, -(Z₁ ∂ₓZ₂))`.

## Main results

* `coflux_tangent`: `adj(DX) ((DX) W) = (det DX) W`.
* `div_flux`: `div (flux Z) = det DZ` for `Z` with `C^∞` components.
* `piola`: `det D(X+Z) = det DX + div (adj(DX) Z) + det DZ` for `X`, `Z` with `C^∞` components;
  the term linear in `Z` and (by `div_flux`) the quadratic term are both divergences. It is used
  in `BoussinesqWholePlane.Proof.Residual` (`area_update`: if `div W = 1 - jac X` then the
  defect `1 - jac (X + (DX) W)` of the corrected map is a divergence) and in
  `BoussinesqWholePlane.Proof.Lagrange` (`determinant_series`: expansion of `jac (X + ρ (DX) W)`
  when `jac X = 1`).
-/
namespace BoussinesqWholePlane.Label
open ContDiff
noncomputable section

/-- Points of the label plane `ℝ × ℝ`, with coordinates written `(x, y)`. -/
abbrev Pt := ℝ × ℝ
/-- Real-valued scalar fields on the label plane (arbitrary functions; no regularity is built
in). Sums and products of scalar fields are pointwise. -/
abbrev S := Pt → ℝ
/-- Vector fields on the label plane, stored as the pair `(X.1, X.2)` of their scalar components. -/
abbrev V := S × S
/-- `Reg f`: the scalar field `f` is `C^∞` on the label plane. -/
abbrev Reg (f : S) := ContDiff ℝ ∞ f
/-- `Good f`: both components of the vector field `f` are `C^∞`. -/
abbrev Good (f : V) := Reg f.1 ∧ Reg f.2

/-- The directional derivative of the scalar field `f` along the constant vector `v`: the field
`x ↦ (Df(x)) v`, where `Df` is the Fréchet derivative (which is `0` by Lean convention at points
where `f` is not differentiable). This is `Fiber.column` on the label plane. -/
def D (v : Pt) (f : S) : S := Fiber.column v f
/-- The partial derivative `∂ₓ` in the first coordinate, i.e. `D (1,0)`. -/
abbrev dx := D (1,0)
/-- The partial derivative `∂ᵧ` in the second coordinate, i.e. `D (0,1)`. -/
abbrev dy := D (0,1)

/-- Every directional derivative `D v f` of a `C^∞` scalar field `f` is `C^∞`. -/
theorem d_reg (v : Pt) {f : S} (h : Reg f) : Reg (D v f) :=
  Fiber.column_smooth h v

/-- For a `C^∞` scalar field `f` and vectors `v`, `w`, the iterated directional derivative
`D v (D w f)` at `x` is the second Fréchet derivative of `f` at `x` evaluated on `v` and then
on `w`. -/
theorem second (v w : Pt) {f : S} (h : Reg f) (x : Pt) :
    D v (D w f) x = (fderiv ℝ (fderiv ℝ f) x v) w :=
  Fiber.column_next h v w x

/-- Mixed partial derivatives of a `C^∞` scalar field commute: `∂ₓ ∂ᵧ f = ∂ᵧ ∂ₓ f`. -/
theorem commute {f : S} (h : Reg f) : D (1,0) (D (0,1) f) = D (0,1) (D (1,0) f) :=
  funext (Fiber.column_swap h (1,0) (0,1))

variable {f g : S} {X Z W : V}

/-- The pointwise product of two `C^∞` scalar fields is `C^∞`. -/
theorem mul_reg (h : Reg f) (k : Reg g) : Reg (f*g) := h.mul k

/-- Additivity of the directional derivative: `D v (f + g) = D v f + D v g` for `C^∞` scalar
fields `f`, `g`. -/
theorem d_add (v : Pt) (h : Reg f) (k : Reg g) :
    D v (f+g) = D v f + D v g := Fiber.column_add h k v

/-- The directional derivative of a difference: `D v (f - g) = D v f - D v g` for `C^∞` scalar
fields `f`, `g`. -/
theorem d_sub (v : Pt) (h : Reg f) (k : Reg g) :
    D v (f-g) = D v f - D v g := Fiber.column_sub h k v

/-- Leibniz rule for the directional derivative: `D v (f g) = (D v f) g + f (D v g)` for `C^∞`
scalar fields `f`, `g`. -/
theorem d_mul (v : Pt) (h : Reg f) (k : Reg g) :
    D v (f*g) = D v f * g + f * D v g := Fiber.column_mul h k v

/-- The divergence `∂ₓX₁ + ∂ᵧX₂` of the vector field `X`. -/
def div (X : V) : S := dx X.1 + dy X.2
/-- The gradient `(∂ₓf, ∂ᵧf)` of the scalar field `f`. -/
def grad (f : S) : V := (dx f,dy f)
/-- The Jacobian determinant `det DX = ∂ₓX₁ ∂ᵧX₂ - ∂ᵧX₁ ∂ₓX₂` of the vector field `X`, where
`DX` is the matrix with rows `(∂ₓX₁, ∂ᵧX₁)` and `(∂ₓX₂, ∂ᵧX₂)`. Here `X` is the map itself, not
a displacement from the identity: no identity matrix is added to `DX`. -/
def jac (X : V) : S := dx X.1 * dy X.2 - dy X.1 * dx X.2
/-- The Jacobian matrix of `X` applied pointwise to the vector field `W`:
`tangent X W = (DX) W = (∂ₓX₁ W₁ + ∂ᵧX₁ W₂, ∂ₓX₂ W₁ + ∂ᵧX₂ W₂)`. -/
def tangent (X W : V) : V :=
  (dx X.1 * W.1 + dy X.1 * W.2, dx X.2 * W.1 + dy X.2 * W.2)
/-- The adjugate (transposed cofactor matrix) of the Jacobian matrix of `X` applied pointwise to
the vector field `Z`: `coflux X Z = adj(DX) Z = (∂ᵧX₂ Z₁ - ∂ᵧX₁ Z₂, ∂ₓX₁ Z₂ - ∂ₓX₂ Z₁)`. When
`X` and `Z` have `C^∞` components, its divergence is the part of `jac (X + Z)` that is linear in
`Z` (see `piola`). -/
def coflux (X Z : V) : V :=
  (dy X.2 * Z.1 - dy X.1 * Z.2, dx X.1 * Z.2 - dx X.2 * Z.1)
/-- The quadratic flux `(Z₁ ∂ᵧZ₂, -(Z₁ ∂ₓZ₂))` of the vector field `Z`; when `Z` has `C^∞`
components its divergence is the Jacobian determinant of `Z` (see `div_flux`). -/
def flux (Z : V) : V := (Z.1 * dy Z.2, -(Z.1 * dx Z.2))

/-- If the vector fields `X` and `W` have `C^∞` components, then so does `tangent X W = (DX) W`. -/
theorem tangent_reg (x : Good X) (w : Good W) : Good (tangent X W) :=
  ⟨((d_reg _ x.1).mul w.1).add ((d_reg _ x.1).mul w.2),
   ((d_reg _ x.2).mul w.1).add ((d_reg _ x.2).mul w.2)⟩

/-- The pointwise identity `adj(DX) ((DX) W) = (det DX) W`, for arbitrary vector fields `X`, `W`
(no regularity is needed): `coflux X (tangent X W) = (jac X * W₁, jac X * W₂)`. -/
theorem coflux_tangent (X W : V) :
    coflux X (tangent X W) = (jac X * W.1, jac X * W.2) := by
  ext <;> simp [coflux,tangent,jac] <;> ring

/-- The Jacobian determinant is a divergence: if `Z` has `C^∞` components, then
`div (Z₁ ∂ᵧZ₂, -(Z₁ ∂ₓZ₂)) = ∂ₓZ₁ ∂ᵧZ₂ - ∂ᵧZ₁ ∂ₓZ₂`, i.e. `div (flux Z) = jac Z`. -/
theorem div_flux (z : Good Z) : div (flux Z) = jac Z := by
  have neg (v : Pt) (p : S) : D v (-p) = -D v p := by funext a; simp [D,Fiber.column,fderiv_neg]
  unfold div flux jac dx dy
  simp only [neg,d_mul _ z.1 (d_reg _ z.2),commute z.2]
  ring

/-- Piola identity in two dimensions: if the vector fields `X` and `Z` have `C^∞` components,
then `det D(X+Z) = det DX + div (adj(DX) Z) + det DZ`, i.e.
`jac (X + Z) = jac X + div (coflux X Z) + jac Z`. The part of the determinant that is linear in
`Z` is thus an exact divergence, because the rows of the cofactor matrix of `DX` are
divergence free. -/
theorem piola (x : Good X) (z : Good Z) :
    jac (X+Z) = jac X + div (coflux X Z) + jac Z := by
  unfold jac div coflux dx dy
  simp only [Prod.fst_add,Prod.snd_add,d_add _ x.1 z.1,d_add _ x.2 z.2,
    d_sub _ (mul_reg (d_reg _ x.2) z.1) (mul_reg (d_reg _ x.1) z.2),
    d_sub _ (mul_reg (d_reg _ x.1) z.2) (mul_reg (d_reg _ x.2) z.1),
    d_mul _ (d_reg _ x.2) z.1,d_mul _ (d_reg _ x.1) z.2,commute x.1,commute x.2]
  ring
end
end BoussinesqWholePlane.Label
