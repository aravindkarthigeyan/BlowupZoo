/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.VectorBase

/-!
# The Boussinesq equations in Euclidean vector form

Let `u v θ p : ℝ × (ℝ × ℝ) → ℝ` be scalar space-time fields in the coordinate order `(t,(x,y))`,
and let `E = EuclideanSpace ℝ (Fin 2)`. `VectorBase` transports them to `E` through the linear
identification `coords : E ≃ ℝ × ℝ`: `read f x t = f (t,coords x)` is a scalar field on `E`, and
`vel u v x t` is the velocity vector in `E` with components `(read u x t,read v x t)`.

This module computes the time derivative and the spatial Fréchet derivative of `vel u v`, and
deduces that at every point where the scalar system `Cauchy.Solves` holds (and the fields involved
are differentiable) the Euclidean fields satisfy the unforced inviscid Boussinesq system in vector
form, with buoyancy acting along the second coordinate axis `e₂ = axis 1`:
`div U = 0`, `∂ₜU + (U·∇)U + ∇P = Θ e₂`, `∂ₜΘ + U·∇Θ = 0`.
It also compares the scalar blowup quantities at the origin with Euclidean norms. These are the
pointwise ingredients of `euclidean_blowup` in `VectorMain`.

## Main results

* `VectorForm.vel_time`, `VectorForm.vel_space`: the time derivative and the spatial directional
  derivatives of the velocity, computed componentwise.
* `VectorForm.divergence`, `VectorForm.momentum`, `VectorForm.transport`: incompressibility, the
  momentum equation and the transport equation of the buoyancy `θ` in Euclidean form.
* `VectorForm.scalar_norm`, `VectorForm.vel_norm`: at the origin, `-∂ᵧθ` is at most the Euclidean
  norm of the gradient of the buoyancy, and `gradientNorm u v` is at most the operator norm of
  the spatial derivative of the velocity.

Companion: the section on the vector formulation on the Euclidean plane (page 85).
-/

namespace BoussinesqWholePlane
noncomputable section
open MeasureTheory Set Filter Topology
open scoped _root_.Gradient ContDiff RealInnerProductSpace

namespace VectorForm

open BoussinesqWholePlane.Cauchy

variable {f u v θ p : Cauchy.Field} {t a T : ℝ} {x : E}

/-- Time derivative of the Euclidean velocity, componentwise: if `u` and `v` are differentiable
at the space-time point `(t,coords x)`, then the derivative of `s ↦ vel u v x s` at `t` has
coordinates `(∂ₜu,∂ₜv)`, written as the derivatives at `t` of `s ↦ u (s,coords x)` and
`s ↦ v (s,coords x)`. -/
lemma vel_time (c : DifferentiableAt ℝ u (t,coords x))
    (d : DifferentiableAt ℝ v (t,coords x)) :
    coords (deriv (vel u v x) t) = (deriv (read u x) t,deriv (read v x) t) := by
  have h : HasDerivAt (vel u v x) (coords.symm (dt u (t,coords x),dt v (t,coords x))) t :=
    coords.symm.hasFDerivAt.comp_hasDerivAt t ((time_d c).prodMk (time_d d))
  rw [h.deriv,coords.apply_symm_apply,(time_d c).deriv,(time_d d).deriv]

/-- Spatial derivative of the Euclidean velocity, componentwise: if `u` and `v` are differentiable
at `(t,coords x)`, then for every direction `w : E` the Fréchet derivative at `x` of the time slice
`y ↦ vel u v y t`, applied to `w`, has coordinates equal to the derivatives at `x` in the direction
`w` of the slices `y ↦ u (t,coords y)` and `y ↦ v (t,coords y)`. -/
lemma vel_space (c : DifferentiableAt ℝ u (t,coords x))
    (d : DifferentiableAt ℝ v (t,coords x)) (w : E) :
    coords (fderiv ℝ (fun y => vel u v y t) x w) =
      (fderiv ℝ (fun y => read u y t) x w,fderiv ℝ (fun y => read v y t) x w) := by
  have i := ((spatial_d c).prodMk (spatial_d d))
  have k := coords.symm.hasFDerivAt.comp x i
  rw [show (fun y => vel u v y t) =
    coords.symm ∘ (fun y => (read u y t,read v y t)) from rfl]
  rw [k.fderiv,(spatial_d c).fderiv,(spatial_d d).fderiv]
  exact coords.apply_symm_apply _

/-- Incompressibility in Euclidean form: if `u` and `v` are differentiable at `(t,coords x)` and
the scalar Boussinesq system `Solves u v θ p` holds at that point, then the coordinate divergence
`∑ᵢ ∂ᵢUᵢ` of the velocity slice `U = vel u v · t` vanishes at `x`, where `∂ᵢ` is the derivative
in the direction of the basis vector `axis i`. Only the fourth equation `∂ₓu + ∂ᵧv = 0` of
`Solves` is used. -/
lemma divergence (c : DifferentiableAt ℝ u (t,coords x))
    (d : DifferentiableAt ℝ v (t,coords x)) (h : Solves u v θ p (t,coords x)) :
    (∑ i : Fin 2, fderiv ℝ (fun y => vel u v y t i) x (axis i)) = 0 := by
  simp only [Fin.sum_univ_two,read_fst,read_snd,spatial0 c,spatial1 d]
  exact h.2.2.2

/-- Momentum equation in Euclidean vector form: if `u`, `v` and `p` are differentiable at
`(t,coords x)` and `Solves u v θ p` holds at that point, then with `U = vel u v`, `P = read p` and
`Θ = read θ`,
`∂ₜU(x,t) + D(U(·,t))(x)[U(x,t)] + ∇(P(·,t))(x) = Θ(x,t) • e₂`,
where `D` is the spatial Fréchet derivative, `∇` the Euclidean gradient and `e₂ = axis 1`; so
buoyancy acts in the second coordinate direction with the sign of `θ`. The two components are the
first two equations of `Solves`. -/
lemma momentum (c : DifferentiableAt ℝ u (t,coords x))
    (d : DifferentiableAt ℝ v (t,coords x)) (j : DifferentiableAt ℝ p (t,coords x))
    (h : Solves u v θ p (t,coords x)) :
    deriv (vel u v x) t + fderiv ℝ (fun y => vel u v y t) x (vel u v x t) +
      ∇ (fun y => read p y t) x = read θ x t • axis 1 := by
  apply coords.injective
  rw [map_add,map_add,vel_time c d,vel_space c d,coords_pair (∇ (fun y => read p y t) x),
    map_smul,coords_ax1]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,advection c,
      grad_component,spatial0 j]
    exact h.1
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_one,advection d,
    grad_component,spatial1 j]
  exact h.2.1

/-- Transport equation in Euclidean form: if `θ` is differentiable at `(t,coords x)` and
`Solves u v θ p` holds at that point, then the buoyancy `Θ = read θ` is advected by `U = vel u v`:
`∂ₜΘ(x,t) + D(Θ(·,t))(x)[U(x,t)] = 0`. This is the third equation of `Solves`; no
differentiability of `u`, `v` or `p` is needed. -/
lemma transport (c : DifferentiableAt ℝ θ (t,coords x))
    (h : Solves u v θ p (t,coords x)) :
    deriv (read θ x) t + fderiv ℝ (fun y => read θ y t) x (vel u v x t) = 0 :=
  (advection c u v).trans h.2.2.1

/-- If `θ` is differentiable at the space-time point `(t,0)` (written `(t,coords 0)`), then
`-∂ᵧθ(t,0)` is at most the Euclidean norm of the gradient at the origin of `E` of the slice
`y ↦ θ (t,coords y)`: the second component of that gradient is `∂ᵧθ(t,0)`. In `euclidean_blowup`
this transfers the limits `-∂ᵧθ(t,0) → +∞` and `(T-t)² (-∂ᵧθ(t,0)) → +∞` as `t ↑ T` to the norm
of the Euclidean gradient. -/
lemma scalar_norm (c : DifferentiableAt ℝ θ (t,coords 0)) :
    -dy θ (t,0) ≤ ‖∇ (fun y => read θ y t) 0‖ := by
  have h := PiLp.norm_apply_le (∇ (fun y => read θ y t) (0:E)) (1:Fin 2)
  rw [grad_component,spatial1 c,map_zero,Real.norm_eq_abs] at h
  exact (neg_le_abs _).trans h

/-- If `u` and `v` are differentiable at `(t,0)` (written `(t,coords 0)`), then
`gradientNorm u v t`, the largest absolute value among the four partial derivatives
`∂ₓu, ∂ᵧu, ∂ₓv, ∂ᵧv` at `(t,0)` (the sup norm of the
Jacobian in `(ℝ × ℝ) × (ℝ × ℝ)`), is at most the operator norm, for the Euclidean norm on `E`, of
the Fréchet derivative at the origin of the velocity slice `y ↦ vel u v y t`. In
`euclidean_blowup` this transfers the limit `gradientNorm u v t → +∞` as `t ↑ T` to that operator
norm. -/
lemma vel_norm (c : DifferentiableAt ℝ u (t,coords 0))
    (d : DifferentiableAt ℝ v (t,coords 0)) :
    gradientNorm u v t ≤ ‖fderiv ℝ (fun y => vel u v y t) 0‖ := by
  let D := fderiv ℝ (fun y => vel u v y t) 0
  have b (i : Fin 2) : ‖coords (D (axis i))‖ ≤ ‖D‖ := by
    apply le_trans _ (show ‖D (axis i)‖ ≤ ‖D‖ by simpa [axis] using D.le_opNorm (axis i))
    rw [coords_pair,Prod.norm_def]
    exact max_le (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
  have h := b 0
  have k := b 1
  unfold D at h k
  rw [vel_space c d,spatial0 c,spatial0 d,map_zero,Prod.norm_def] at h
  rw [vel_space c d,spatial1 c,spatial1 d,map_zero,Prod.norm_def] at k
  simp only [gradientNorm,Prod.norm_def,max_le_iff]
  exact ⟨⟨(max_le_iff.mp h).1,(max_le_iff.mp k).1⟩,
    (max_le_iff.mp h).2,(max_le_iff.mp k).2⟩

end VectorForm

end
end BoussinesqWholePlane
