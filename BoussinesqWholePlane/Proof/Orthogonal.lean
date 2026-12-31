/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Lagrange

/-!
# Complementary directions of the two nonlinear terms of the displacement expansion

On a label plane `Pt = ℝ × ℝ`, with scalar fields `S = Pt → ℝ` and vector fields `V = S × S`, let
`X` be a vector field with `det DX = 1`, `W` a vector field and `ρ` an arbitrary real parameter
(according to `Proof/Lagrange.lean` it is meant to be `1/N`). Put `Y = DX W` and assume that
`ρ ∂ₓY = n₁ DX Z + μ D₁` and `ρ ∂ᵧY = n₂ DX Z + μ D₂` for a constant vector `n = (n₁, n₂)` (the
frequency factors), a real `μ` and vector fields `Z`, `D₁`, `D₂`. Then the two nonlinear terms
at the same order of the expansion take values in complementary lines, including their signs and
their frequency factors: the part of the antisymmetric flux `ρ · skewFlux Y` without the factor
`μ` is a multiple of `n^⊥ = (-n₂, n₁)`, and the part of the pulled back covector `ρ (DY)ᵀ J`
without the factor `μ` is a multiple of `n`. All identities are pointwise and algebraic; no
regularity is assumed.

This module is supplementary: it is imported only by `Proof/Overview.lean` and is not in the
dependency closure of the main theorem `finite_time_blowup`.

## Main definitions

* `along n p`, `perp n`, `normal n H`: the field `p n`, the rotated vector `n^⊥`, the component
  `n · H`.
* `cross`, `col₁`, `col₂`, `halfSkew`, `contraction`: the planar cross product, the two columns of
  a Jacobian matrix, and the two bilinear expressions into which `skewFlux` and `pull` factor.

## Main results

* `orthogonal_expansion`: the splitting of both nonlinear terms into a part along `n^⊥`,
  respectively `n`, and a term carrying the factor `μ`.
* `perpendicular`, `transverse`, `recover`: the components along `n` and `n^⊥` annihilate the
  fields along `n^⊥` and `n`, and for `n ≠ 0` they determine a vector field.
-/
namespace BoussinesqWholePlane.Label
noncomputable section

/-- The vector field `p n` in the constant direction `n = (n₁, n₂)` with scalar amplitude `p`:
`along n p = (n₁ p, n₂ p)`. Here `κ r` is the constant scalar field with value `r`. -/
def along (n : Pt) (p : S) : V := (κ n.1 * p,κ n.2 * p)
/-- The rotation of `n = (n₁, n₂)` by a quarter turn counterclockwise: `perp n = (-n₂, n₁)`. -/
def perp (n : Pt) : Pt := (-n.2,n.1)
/-- The pointwise planar cross product of two vector fields: `cross X Z = X₁ Z₂ - X₂ Z₁`, the
determinant of the matrix with columns `X` and `Z`. -/
def cross (X Z : V) : S := X.1*Z.2-X.2*Z.1
/-- The derivative `∂ₓZ = (∂ₓZ₁, ∂ₓZ₂)` of the vector field `Z` in the first coordinate, i.e. the
first column of the Jacobian matrix `DZ`. -/
def col₁ (Z : V) : V := (dx Z.1,dx Z.2)
/-- The derivative `∂ᵧZ = (∂ᵧZ₁, ∂ᵧZ₂)` of the vector field `Z` in the second coordinate, i.e. the
second column of the Jacobian matrix `DZ`. -/
def col₂ (Z : V) : V := (dy Z.1,dy Z.2)
/-- The vector field `½ (Y × D₂, -(Y × D₁))`, where `×` is `cross`. It is bilinear in `Y` and
`(D₁, D₂)`; with `D₁ = ρ ∂ₓY`, `D₂ = ρ ∂ᵧY` it equals `ρ skewFlux Y` (`scaled_skew`). -/
def halfSkew (Y D₁ D₂ : V) : V := times (1/2) (cross Y D₂,-cross Y D₁)
/-- The vector field `(D₁ · H, D₂ · H)` of the pointwise Euclidean products of `H` with `D₁` and
`D₂`. With `D₁ = ρ ∂ₓY`, `D₂ = ρ ∂ᵧY` it is `ρ pull Y H = ρ (DY)ᵀ H` (`scaled_pull`). -/
def contraction (D₁ D₂ H : V) : V := (pair D₁ H,pair D₂ H)
/-- The component `n · H = n₁ H₁ + n₂ H₂` of the vector field `H` along the constant vector
`n` (not normalized by `|n|`). -/
def normal (n : Pt) (H : V) : S := κ n.1*H.1 + κ n.2*H.2

/-- The cross product scales by the Jacobian determinant under the pointwise linear map `DX`:
`(DX W) × (DX U) = det(DX) (W × U)` for all vector fields `X`, `W`, `U`, where
`tangent X W = DX W` and `jac X = det DX`. No regularity is assumed. -/
theorem cross_tangent (X W U : V) :
    cross (tangent X W) (tangent X U) = jac X * cross W U := by
  simp [cross,tangent,jac]
  ring

/-- For every real `ρ` and vector field `Y`, the antisymmetric flux
`skewFlux Y = ½ (Y × ∂ᵧY, -(Y × ∂ₓY))` multiplied by `ρ` is `halfSkew` evaluated at `Y` and the
scaled derivatives `ρ ∂ₓY`, `ρ ∂ᵧY`. -/
theorem scaled_skew (ρ : ℝ) (Y : V) :
    times ρ (skewFlux Y) = halfSkew Y (times ρ (col₁ Y)) (times ρ (col₂ Y)) := by
  apply Prod.ext <;> simp [times,skewFlux,flux,halfSkew,cross,col₁,col₂] <;> ring

/-- For every real `ρ` and vector fields `Y`, `J`, the field
`pull Y J = (∂ₓY · J, ∂ᵧY · J) = (DY)ᵀ J` multiplied by `ρ` is `contraction` evaluated at the
scaled derivatives `ρ ∂ₓY`, `ρ ∂ᵧY` and `J`. -/
theorem scaled_pull (ρ : ℝ) (Y J : V) :
    times ρ (pull Y J) = contraction (times ρ (col₁ Y)) (times ρ (col₂ Y)) J := by
  apply Prod.ext <;> simp [times,contraction,pull,pair,col₁,col₂] <;> ring

/-- Splitting of the two nonlinear terms into complementary directions. Let `ρ`, `μ` be reals,
`n = (n₁, n₂)` a vector and `X`, `W`, `Z`, `D₁`, `D₂`, `J` vector fields on the plane with
`det DX = 1`, and put `Y = DX W`. Assume `ρ ∂ₓY = n₁ DX Z + μ D₁` and `ρ ∂ᵧY = n₂ DX Z + μ D₂`.
Then
* `scaledFlux ρ X W = W + ρ skewFlux Y` equals `W + ½ (Z × W) n^⊥ + μ halfSkew Y D₁ D₂`, and
* `ρ (DY)ᵀ J = ρ pull Y J` equals `((DX Z) · J) n + μ (D₁ · J, D₂ · J)`.

So, apart from `W` itself in the first identity, the terms without the factor `μ` point along
`n^⊥ = perp n` and along `n` respectively. No regularity is assumed. In the intended use `Z` is
the fast derivative of `W` and `D₁`, `D₂` are the two normalized old derivatives of `Y = DX W`;
the two hypotheses on columns are then just the chain rule along the translated phases. -/
theorem orthogonal_expansion (ρ μ : ℝ) (n : Pt) (X W Z D₁ D₂ J : V)
    (area : jac X = 1)
    (h₁ : times ρ (col₁ (tangent X W)) = times n.1 (tangent X Z) + times μ D₁)
    (h₂ : times ρ (col₂ (tangent X W)) = times n.2 (tangent X Z) + times μ D₂) :
    scaledFlux ρ X W = W + along (perp n) (κ (1/2) * cross Z W) +
                              times μ (halfSkew (tangent X W) D₁ D₂) ∧
    times ρ (pull (tangent X W) J) =
       along n (pair (tangent X Z) J) + times μ (contraction D₁ D₂ J) := by
  unfold scaledFlux
  rw [scaled_skew,scaled_pull,h₁,h₂]
  have e := cross_tangent X Z W
  rw [area,one_mul] at e
  rw [← e]
  constructor
  · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,halfSkew,along,perp,cross,times,
      show κ (-n.2) = -κ n.2 by rfl] <;> ring
  · apply Prod.ext <;> simp [contraction,along,pair,times] <;> ring

/-- A field along `n^⊥` has no component along `n`: `n · (g n^⊥) = 0` for every vector `n` and
scalar field `g`. -/
theorem perpendicular (n : Pt) (g : S) : normal n (along (perp n) g) = 0 := by
  simp only [normal,along,perp,show κ (-n.2) = -κ n.2 by rfl]
  ring

/-- A field along `n` has no component along `n^⊥`: `n^⊥ · (g n) = 0` for every vector `n` and
scalar field `g`. -/
theorem transverse (n : Pt) (g : S) : normal (perp n) (along n g) = 0 := by
  simp only [normal,along,perp,show κ (-n.2) = -κ n.2 by rfl]
  ring

/-- For `n ≠ 0` (stated as `n₁² + n₂² ≠ 0`), a vector field is determined by its components
along `n` and `n^⊥`: if `n · X = n · Y` and `n^⊥ · X = n^⊥ · Y` as scalar fields, then
`X = Y`. -/
theorem recover (n : Pt) (X Y : V) (hn : n.1^2 + n.2^2 ≠ 0)
    (h₁ : normal n X = normal n Y) (h₂ : normal (perp n) X = normal (perp n) Y) : X = Y := by
  apply Prod.ext <;> funext x
  · have p := congrFun h₁ x
    have q := congrFun h₂ x
    simp [normal,perp,κ] at p q
    apply mul_left_cancel₀ hn
    linarith [congrArg (fun t => n.1 * t) p,congrArg (fun t => n.2 * t) q]
  · have p := congrFun h₁ x
    have q := congrFun h₂ x
    simp [normal,perp,κ] at p q
    apply mul_left_cancel₀ hn
    linarith [congrArg (fun t => n.2 * t) p,congrArg (fun t => n.1 * t) q]

end
end BoussinesqWholePlane.Label
