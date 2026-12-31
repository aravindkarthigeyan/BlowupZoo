/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Residual

/-!
# Exact identities for the displacement expansion on the label plane

This module works with scalar fields `S = ℝ × ℝ → ℝ` and pairs of them `V = S × S` on a
two-dimensional label plane; `Reg f` and `Good X` say that `f`, respectively both components of
`X`, are `C^∞` (notation of `Proof/Piola.lean` and `Proof/Residual.lean`: `dx`, `dy` are the
partial derivatives, `jac X` the Jacobian determinant of `X`, `tangent X W` the field `DX · W`,
`pull X H` the covector `(DX)ᵀ H`). It records two untruncated identities, exact polynomials in
a real parameter `ρ`: the Jacobian determinant of the displaced map `X + ρ · DX · W` when
`jac X = 1`, and the covector `(D(X + ρ Z))ᵀ (H + ρ J)` for arbitrary smooth `X`, `H`, `Z`.
The parameter `ρ` is an arbitrary real number in every statement; the original comment of this
module says that `ρ` equals `1/N`, but no `N` occurs in this file or its imports.

## Main definitions

* `κ`, `times`: constant scalar fields and multiplication of a pair of fields by a constant.
* `skewFlux`: the antisymmetrized flux of a pair `Z`, whose divergence is `jac Z`.
* `rot`: the rotated gradient `(-∂_y f, ∂_x f)` of a scalar field.
* `scaledFlux`: the field `W + ρ · skewFlux (DX · W)`, whose divergence times `ρ` is
  `jac (X + ρ DX·W) - 1` when `jac X = 1`.
* `momentumSeries`: the field `(DX)ᵀ J - (DH)ᵀ Y + ρ (DY)ᵀ J`, the part of the momentum
  expansion that is not written as a gradient.

## Main results

* `div_skew`: `div (skewFlux Z) = jac Z`.
* `determinant_series`: `jac (X + ρ DX·W) = 1 + ρ div (scaledFlux ρ X W)` when `jac X = 1`.
* `determinant_tail`: the area defect `1 - jac (X + ρ DX·W)` is the divergence of
  `ρ (H - scaledFlux ρ X W)` for every divergence-free `H`.
* `momentum_series`: the expansion of `(D(X + ρ Z))ᵀ (H + ρ J)`.

The definitions `κ`, `times`, `skewFlux` and `scaledFlux` are used in
`BoussinesqWholePlane.Proof.Orthogonal`, the only module importing this one; the theorems
of this module are not used elsewhere in the library.
-/
namespace BoussinesqWholePlane.Label
open ContDiff
noncomputable section

/-- The constant scalar field on the label plane `ℝ × ℝ` with value `r`. -/
def κ (r : ℝ) : S := fun _ => r
/-- The pair of scalar fields `Z = (Z₁, Z₂)` multiplied by the real constant `r`, i.e.
`(r Z₁, r Z₂)`, written as pointwise products with the constant field `κ r`. -/
def times (r : ℝ) (Z : V) : V := (κ r * Z.1,κ r * Z.2)
/-- The antisymmetrized flux of a pair `Z = (Z₁, Z₂)`: half the difference of `flux Z` and
`flux Z.swap`, i.e. `½ (Z₁ ∂_y Z₂ - Z₂ ∂_y Z₁, -(Z₁ ∂_x Z₂ - Z₂ ∂_x Z₁))`. Its divergence is the
Jacobian determinant `jac Z` (`div_skew`). -/
def skewFlux (Z : V) : V := times (1/2) (flux Z - flux Z.swap)
/-- The rotated gradient `(-∂_y f, ∂_x f)` of a scalar field `f` on the label plane. -/
def rot (f : S) : V := (-dy f,dx f)

variable {f : S} {X Z W H : V}

/-- Every constant scalar field `κ c` is `C^∞`. -/
theorem reg_const (c : ℝ) : Reg (κ c) := contDiff_const

/-- Constants commute with directional derivatives: for a `C^∞` scalar field `f`, a real `c`
and a vector `v`, the derivative of `c f` along `v` is `c` times that of `f`:
`D v (κ c * f) = κ c * D v f`. -/
theorem d_times (c : ℝ) (v : Pt) (h : Reg f) :
    D v (κ c * f) = κ c * D v f := by
  funext x
  exact (DFunLike.congr_fun (fderiv_const_mul (h.differentiable (by simp) x) c) v :)

/-- If both components of `Z` are `C^∞`, so are both components of the constant multiple
`times c Z`. -/
theorem regular_times (c : ℝ) (z : Good Z) : Good (times c Z) :=
  ⟨mul_reg (reg_const c) z.1,mul_reg (reg_const c) z.2⟩

/-- If both components of `Z` are `C^∞`, so are both components of
`flux Z = (Z₁ ∂_y Z₂, -(Z₁ ∂_x Z₂))`. -/
theorem reg_flux (z : Good Z) : Good (flux Z) :=
  ⟨z.1.mul (d_reg _ z.2),(z.1.mul (d_reg _ z.2)).neg⟩

/-- If both components of `Z` are `C^∞`, so are both components of `skewFlux Z`. -/
theorem reg_skew (z : Good Z) : Good (skewFlux Z) := by
  have b := reg_flux (Z:=Z.swap) ⟨z.2,z.1⟩
  exact regular_times _ ⟨(reg_flux z).1.sub b.1,(reg_flux z).2.sub b.2⟩

/-- The divergence is homogeneous: for `Z` with `C^∞` components and a real `c`,
`div (c Z) = c div Z`. -/
theorem div_times (c : ℝ) (z : Good Z) :
    div (times c Z) = κ c * div Z := by
  unfold div times dx dy
  simp only [d_times c _ z.1,d_times c _ z.2,mul_add]

/-- The divergence is additive: for `X`, `Z` with `C^∞` components,
`div (X + Z) = div X + div Z`. -/
theorem div_plus (x : Good X) (z : Good Z) :
    div (X+Z) = div X + div Z := by
  unfold div dx dy
  simp only [Prod.fst_add,Prod.snd_add,d_add _ x.1 z.1,d_add _ x.2 z.2]
  ring

/-- The rotated gradient `rot f = (-∂_y f, ∂_x f)` of a `C^∞` scalar field `f` is
divergence-free, by symmetry of second derivatives. -/
theorem div_rot (h : Reg f) : div (rot f) = 0 := by
  have e (v : Pt) (g : S) : D v (-g) = -D v g := by funext y; simp [D,Fiber.column,fderiv_neg]
  unfold div rot dx dy
  simp only [e,commute h,neg_add_cancel]

/-- For `Z` with `C^∞` components, the divergence of the antisymmetrized flux `skewFlux Z` is
the Jacobian determinant `jac Z = ∂_x Z₁ ∂_y Z₂ - ∂_y Z₁ ∂_x Z₂`. -/
theorem div_skew (z : Good Z) : div (skewFlux Z) = jac Z := by
  have y : Good Z.swap := ⟨z.2,z.1⟩
  have v := reg_flux y
  unfold skewFlux
  rw [div_times _ (show Good (flux Z-flux Z.swap) from
      ⟨(reg_flux z).1.sub v.1,(reg_flux z).2.sub v.2⟩),
    div_sub (reg_flux z) v,div_flux z,div_flux y]
  funext x
  simp [jac,κ]
  ring

/-- The field `W + ρ · skewFlux (DX · W)`, where `DX · W = tangent X W`; it depends on `ρ`. For
smooth `X`, `W` with `jac X = 1` its divergence satisfies
`jac (X + ρ DX·W) = 1 + ρ div (scaledFlux ρ X W)` (`determinant_series`). -/
def scaledFlux (ρ : ℝ) (X W : V) : V :=
  W + times ρ (skewFlux (tangent X W))

/-- If `X` and `W` have `C^∞` components, then for every real `ρ` so does
`scaledFlux ρ X W = W + ρ · skewFlux (DX · W)`. -/
theorem regular_scaled (ρ : ℝ) (x : Good X) (w : Good W) : Good (scaledFlux ρ X W) := by
  have r := regular_times ρ (reg_skew (tangent_reg x w))
  exact ⟨w.1.add r.1,w.2.add r.2⟩

/-- The Jacobian determinant is homogeneous of degree two: for `Z` with `C^∞` components and a
real `ρ`, `jac (ρ Z) = ρ² jac Z`. -/
theorem jac_scale (ρ : ℝ) (z : Good Z) :
    jac (times ρ Z) = (κ ρ)^2 * jac Z := by
  unfold jac times dx dy
  simp only [d_times ρ _ z.1,d_times ρ _ z.2]
  ring

/-- Exact determinant expansion. Let `X` and `W` have `C^∞` components and let `X` be area
preserving, `jac X = 1`. Then for every real `ρ` the displaced map `X + ρ DX·W` has Jacobian
determinant `1 + ρ div (scaledFlux ρ X W) = 1 + ρ div W + ρ² jac (DX·W)`; the quadratic term is
written in divergence form using `div_skew`. -/
theorem determinant_series (ρ : ℝ) (x : Good X) (w : Good W) (area : jac X = 1) :
    jac (X + times ρ (tangent X W)) = 1 + κ ρ * div (scaledFlux ρ X W) := by
  have z := tangent_reg x w
  have c : coflux X (times ρ (tangent X W)) = times ρ W := calc
    _ = times ρ (coflux X (tangent X W)) := by
      apply Prod.ext <;> simp [coflux,times] <;> ring
    _ = _ := by rw [coflux_tangent,area,one_mul,one_mul]
  unfold scaledFlux
  rw [piola x (regular_times ρ z),area,c,div_times _ w,jac_scale ρ z,
    div_plus w (regular_times _ (reg_skew z)),div_times _ (reg_skew z),div_skew z]
  ring

/-- Divergence form of the area defect. Let `X`, `W`, `H` have `C^∞` components, with
`jac X = 1` and `div H = 0`. Then for every real `ρ` the field `ρ (H - scaledFlux ρ X W)` has
divergence `1 - jac (X + ρ DX·W)`: subtracting `scaledFlux` from any divergence-free field
leaves a flux for the area error of the displaced map. -/
theorem determinant_tail (ρ : ℝ) (x : Good X) (w : Good W) (area : jac X = 1)
    (h : Good H) (d : div H = 0) :
    div (times ρ (H-scaledFlux ρ X W)) = 1 - jac (X + times ρ (tangent X W)) := by
  have r := regular_scaled ρ x w
  rw [determinant_series ρ x w area,div_times _ (show Good (H-scaledFlux ρ X W) from
    ⟨h.1.sub r.1,h.2.sub r.2⟩),div_sub h r,d]
  ring

/-- The field `(DX)ᵀ J - (DH)ᵀ Y + ρ (DY)ᵀ J`, where `pull A B = (DA)ᵀ B` has components
`∂_x A₁ B₁ + ∂_x A₂ B₂` and `∂_y A₁ B₁ + ∂_y A₂ B₂`. In `momentum_series` (with `Y = Z`) it is
the part of the terms of order `ρ` and `ρ²` that is not written as a gradient. -/
def momentumSeries (ρ : ℝ) (X H Y J : V) : V :=
  pull X J - pull H Y + times ρ (pull Y J)

/-- Exact momentum expansion. Let `X`, `H`, `Z` have `C^∞` components and let `J` be any pair of
scalar fields. Then for every real `ρ`,
`(D(X + ρ Z))ᵀ (H + ρ J) = (DX)ᵀ H + ρ ∇(H · Z) + ρ ((DX)ᵀ J - (DH)ᵀ Z + ρ (DZ)ᵀ J)`,
where `H · Z = pair H Z` and the last bracket is `momentumSeries ρ X H Z J`. -/
theorem momentum_series (ρ : ℝ) (x : Good X) (h : Good H) (z : Good Z) (J : V) :
    pull (X + times ρ Z) (H + times ρ J) =
      pull X H + times ρ (grad (pair H Z)) + times ρ (momentumSeries ρ X H Z J) := by
  rw [grad_pair h z]
  unfold momentumSeries pull times dx dy
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    d_add _ x.1 (mul_reg (reg_const ρ) z.1),d_add _ x.2 (mul_reg (reg_const ρ) z.2),
    d_times ρ _ z.1,d_times ρ _ z.2] <;> ring

end
end BoussinesqWholePlane.Label
