/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Solution
import PDE.Common.Euclidean.SpaceTime.Scalar
import PDE.FDeriv.Operators

/-!
# The Euclidean formulation of whole-plane blowup: change of coordinates

The blowup theorem is proved for scalar fields `u, v, θ, p : ℝ × (ℝ × ℝ) → ℝ` in the coordinate
order `(t,(x,y))`, with the sup norm on the plane `ℝ × ℝ`. This file sets up the dictionary to the
vector formulation on `E = EuclideanSpace ℝ (Fin 2)`, where fields are functions of `(x,t)` with
`x : E`, the velocity is the `E`-valued field `(u,v)`, and one uses the Euclidean gradient, the
time derivative `deriv`, the Fréchet directional derivative and Euclidean Lebesgue volume. It
proves the pointwise calculus identities relating the two pictures; the vector equations
themselves are derived from them in `VectorEquations`.

## Main definitions

* `VectorForm.E`: the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `VectorForm.coords`: the continuous linear equivalence `x ↦ (x 0, x 1)` from `E` to `ℝ × ℝ`.
* `VectorForm.axis`: the standard basis vectors of `E`.
* `VectorForm.read`: a scalar space-time field read in Euclidean variables, `(x,t) ↦ f (t, x)`.
* `VectorForm.vel`: the `E`-valued velocity field with components `u` and `v`.

## Main results

* `VectorForm.coords_vol`: `coords` preserves Lebesgue measure.
* `VectorForm.grad_component`: the `i`-th component of the Euclidean gradient is the derivative
  in the direction `axis i`.
* `VectorForm.read_c`, `VectorForm.vel_c`: smoothness on a time strip is transferred to the
  Euclidean picture.
* `VectorForm.time_d`, `VectorForm.spatial0`, `VectorForm.spatial1`: the time derivative and the
  two axis derivatives of `read f` are `dt f`, `dx f`, `dy f`.
* `VectorForm.advection`: `∂ₜ f + Df · (u,v)` in the Euclidean picture is the scalar material
  derivative `material u v f`.

Companion: "The vector formulation on the Euclidean plane" (page 85).
-/

namespace BoussinesqWholePlane
noncomputable section
open MeasureTheory Set Filter Topology
open scoped _root_.Gradient ContDiff RealInnerProductSpace

namespace VectorForm

open BoussinesqWholePlane.Cauchy

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)`: pairs of reals indexed by `Fin 2` with the
`ℓ²` norm and inner product, the space variable of the vector formulation. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The coordinate map `x ↦ (x 0, x 1)` from the Euclidean plane `E` to `Plane = ℝ × ℝ` (which
carries the sup norm), as a continuous linear equivalence. It is not an isometry. This is the map
`pointPairEquiv` of PDEAtlas under a short name. -/
def coords : E ≃L[ℝ] Plane :=
  PDE.Common.pointPairEquiv

/-- Formula for the coordinate map: `coords x = (x 0, x 1)` for every `x : E`. -/
lemma coords_pair (x : E) : coords x = (x 0,x 1) :=
  PDE.Common.pointPairEquiv_apply x

/-- The coordinate map `coords : E → ℝ × ℝ` is measure preserving from Euclidean Lebesgue volume
on `E` to Lebesgue measure on `ℝ × ℝ`. -/
lemma coords_vol : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The `i`-th standard basis vector of the Euclidean plane `E`, for `i : Fin 2`: the vector with
`i`-th component `1` and the other component `0`. -/
def axis (i : Fin 2) : E := EuclideanSpace.single i 1

/-- The first basis vector `axis 0` of `E` has coordinates `(1,0)`. -/
lemma coords_ax0 : coords (axis 0) = (1,0) := by simp [coords_pair,axis]
/-- The second basis vector `axis 1` of `E` has coordinates `(0,1)`. -/
lemma coords_ax1 : coords (axis 1) = (0,1) := by simp [coords_pair,axis]

/-- For any `g : E → ℝ`, any point `x` and `i : Fin 2`, the `i`-th component of the Euclidean
gradient `∇ g x` equals the Fréchet derivative of `g` at `x` applied to the basis vector
`axis i`. No differentiability is assumed (both sides are `0` at a point where `g` is not
differentiable, by Mathlib's conventions). -/
lemma grad_component (g : E → ℝ) (x : E) (i : Fin 2) :
    (∇ g x) i = fderiv ℝ g x (axis i) :=
  (PDE.fderiv_apply_single_one_eq_gradient_apply g x i).symm

/-- The scalar space-time field `f : ℝ × (ℝ × ℝ) → ℝ` read in Euclidean variables:
`read f x t = f (t, coords x)` for `x : E` and `t : ℝ`. Note the change of argument order from
`(t,(x,y))` to (space, time). -/
def read (f : Cauchy.Field) (x : E) (t : ℝ) := f (t,coords x)

/-- The Euclidean velocity field of the scalar components `u`, `v`: `vel u v x t` is the vector
of `E` whose components are `u (t, coords x)` and `v (t, coords x)`. -/
def vel (u v : Cauchy.Field) (x : E) (t : ℝ) := coords.symm (read u x t,read v x t)

/-- The coordinates of the velocity vector `vel u v x t` are the pair
`(read u x t, read v x t)`. -/
lemma read_pair (u v : Cauchy.Field) (x : E) (t : ℝ) :
    coords (vel u v x t) = (read u x t,read v x t) := coords.apply_symm_apply _

/-- The component of index `0` of `vel u v x t` is `read u x t = u (t, coords x)`. -/
lemma read_fst (u v : Cauchy.Field) (x : E) (t : ℝ) :
    vel u v x t 0 = read u x t := congrArg Prod.fst (read_pair u v x t)

/-- The component of index `1` of `vel u v x t` is `read v x t = v (t, coords x)`. -/
lemma read_snd (u v : Cauchy.Field) (x : E) (t : ℝ) :
    vel u v x t 1 = read v x t := congrArg Prod.snd (read_pair u v x t)

variable {f u v θ p : Cauchy.Field} {t a T : ℝ} {x : E}

/-- If `f` is `C^∞` on the open strip `Limit.slab a T = {(t,p) | -a < t < T}`, then
`(x,t) ↦ read f x t = f (t, coords x)` is `C^∞` on `E × (-a,T)`. -/
lemma read_c (c : ContDiffOn ℝ ∞ f (Limit.slab a T)) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => read f z.1 z.2) (univ ×ˢ Ioo (-a) T) := by
  apply c.comp (f:=fun z : E × ℝ => (z.2,coords z.1))
    (contDiff_snd.prodMk (coords.contDiff.comp contDiff_fst)).contDiffOn
  exact fun _ i => i.2

/-- If `u` and `v` are `C^∞` on the open strip `Limit.slab a T = {(t,p) | -a < t < T}`, then the
`E`-valued velocity `(x,t) ↦ vel u v x t` is `C^∞` on `E × (-a,T)`. -/
lemma vel_c (cu : ContDiffOn ℝ ∞ u (Limit.slab a T))
    (cv : ContDiffOn ℝ ∞ v (Limit.slab a T)) :
    ContDiffOn ℝ ∞ (fun z : E × ℝ => vel u v z.1 z.2) (univ ×ˢ Ioo (-a) T) :=
  coords.symm.contDiff.comp_contDiffOn ((read_c cu).prodMk (read_c cv))

/-- If `f` is differentiable at `(t, coords x)`, then `s ↦ read f x s = f (s, coords x)` has
derivative `dt f (t, coords x)` at `t`, where `dt f` is the Fréchet derivative of `f` applied to
the time direction `(1,(0,0))`. -/
lemma time_d (c : DifferentiableAt ℝ f (t,coords x)) :
    HasDerivAt (read f x) (dt f (t,coords x)) t :=
  c.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

/-- The inclusion of the Euclidean plane into space-time as the spatial directions: the
continuous linear map `w ↦ (0, coords w)` from `E` to `ℝ × (ℝ × ℝ)`. -/
def inc : E →L[ℝ] ℝ × Plane :=
  (ContinuousLinearMap.inr ℝ ℝ Plane).comp coords.toContinuousLinearMap

/-- If `f` is differentiable at `(t, coords x)`, then the time slice `y ↦ read f y t` on `E` has
Fréchet derivative `Df(t, coords x) ∘ inc` at `x`, i.e. `w ↦ Df(t, coords x) (0, coords w)`. -/
lemma spatial_d (c : DifferentiableAt ℝ f (t,coords x)) :
    HasFDerivAt (fun y => read f y t) ((fderiv ℝ f (t,coords x)).comp inc) x :=
  c.hasFDerivAt.comp x ((hasFDerivAt_const _ _).prodMk (coords.hasFDerivAt))

/-- If `f` is differentiable at `(t, coords x)`, then for every `w : E` the derivative of the
time slice `y ↦ read f y t` at `x` in the direction `w` equals `Df(t, coords x) (0, coords w)`. -/
lemma spatial (c : DifferentiableAt ℝ f (t,coords x)) (w : E) :
    fderiv ℝ (fun y => read f y t) x w = fderiv ℝ f (t,coords x) (0,coords w) := by
  rw [(spatial_d c).fderiv]
  rfl

/-- If `f` is differentiable at `(t, coords x)`, then the derivative of the time slice
`y ↦ read f y t` at `x` in the direction `axis 0` is `dx f (t, coords x)`, the Fréchet derivative
of `f` applied to `(0,(1,0))`. -/
lemma spatial0 (c : DifferentiableAt ℝ f (t,coords x)) :
    fderiv ℝ (fun y => read f y t) x (axis 0) = dx f (t,coords x) := by
  rw [spatial c,coords_ax0]
  rfl

/-- If `f` is differentiable at `(t, coords x)`, then the derivative of the time slice
`y ↦ read f y t` at `x` in the direction `axis 1` is `dy f (t, coords x)`, the Fréchet derivative
of `f` applied to `(0,(0,1))`. -/
lemma spatial1 (c : DifferentiableAt ℝ f (t,coords x)) :
    fderiv ℝ (fun y => read f y t) x (axis 1) = dy f (t,coords x) := by
  rw [spatial c,coords_ax1]
  rfl

/-- Advection in Euclidean variables is the scalar material derivative: if `f` is differentiable
at `(t, coords x)`, then for arbitrary fields `u`, `v` the time derivative of `read f x` at `t`
plus the derivative of the slice `y ↦ read f y t` at `x` in the direction of the velocity
`vel u v x t` equals `material u v f (t, coords x) = (∂ₜf + u ∂ₓf + v ∂ᵧf)(t, coords x)`. -/
lemma advection (c : DifferentiableAt ℝ f (t,coords x)) (u v : Cauchy.Field) :
    deriv (read f x) t + fderiv ℝ (fun y => read f y t) x (vel u v x t) =
      material u v f (t,coords x) := by
  rw [(time_d c).deriv,spatial c,read_pair]
  let z := (t,coords x)
  have h : ((0,(read u x t,read v x t)) : ℝ × Plane) =
      u z • ((0,1,0) : ℝ × Plane) + v z • ((0,0,1) : ℝ × Plane) := by
    ext <;> simp [z,read]
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←add_assoc]
  rfl

end VectorForm

end
end BoussinesqWholePlane
