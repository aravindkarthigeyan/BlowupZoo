/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.VectorSmooth

/-!
# Unforced blowup on the plane in Euclidean coordinates

This module restates part of the blowup theorem `finite_time_blowup` (whose fields are scalar
functions of `(t, (x, y)) ∈ ℝ × (ℝ × ℝ)`, with the sup norm on `ℝ × ℝ`) in vector notation on the
Euclidean plane `E = EuclideanSpace ℝ (Fin 2)`: the velocity is an `E`-valued field, norms are
Euclidean, the measure is Lebesgue measure on `E`, and the arguments are ordered `(x, t)`.
The translation uses the continuous linear equivalence `VectorForm.coords : E ≃L[ℝ] ℝ × ℝ`,
`x ↦ (x 0, x 1)` (measure preserving, but not an isometry), and the lemmas of `VectorBase`,
`VectorEquations` and `VectorSmooth`.

## Main results

* `euclidean_blowup`: existence of a smooth solution of the unforced inviscid Boussinesq
  equations on `E × (-a, T)` whose temperature gradient and velocity gradient at the
  stationary particle `x = 0` blow up as `t ↑ T`.

Companion: "The vector formulation on the Euclidean plane" (page 85).
-/

namespace BoussinesqWholePlane
noncomputable section
open MeasureTheory Set Filter Topology
open scoped _root_.Gradient ContDiff RealInnerProductSpace

open VectorForm

/-- Finite-time blowup for the unforced inviscid 2D Boussinesq equations, stated on the Euclidean
plane `E = EuclideanSpace ℝ (Fin 2)` with Euclidean norms and Lebesgue measure. There are no
hypotheses: the theorem asserts the existence of `a > 0`, `T > 0`, a velocity `U : E → ℝ → E`,
a temperature `Θ : E → ℝ → ℝ` and a pressure `P : E → ℝ → ℝ` (arguments ordered `(x, t)`) with:

* `U`, `Θ`, `P` are jointly `C^∞` on `E × (-a, T)`;
* for every `t ∈ (-a, T)` and `x ∈ E`: `div U = 0`, the momentum equation
  `∂ₜU + (U · ∇)U + ∇P = Θ e₂` (buoyancy `+Θ` in the second coordinate direction) and the
  transport equation `∂ₜΘ + U · ∇Θ = 0`;
* for every `t ∈ [0, T)`: the origin is a stationary particle, `U(0, t) = 0`; `Θ(·, t)` has
  compact support; `|U(·, t)|²` and `Θ(·, t)²` are integrable; and for every `n` the squared
  norms of the `n`-th spatial Fréchet derivatives of `U(·, t)` and of `Θ(·, t)` are integrable;
* as `t ↑ T`: `(T - t)² |∇Θ(0, t)| → ∞`, `|∇Θ(0, t)| → ∞`, and the operator norm of the
  spatial derivative `DU(0, t)` tends to `∞`;
* no function `g : E × ℝ → ℝ` that agrees with `Θ` at the points of some neighbourhood of
  `(0, T)` whose time lies in `(0, T)` is `C¹` at `(0, T)`.

The witness is the solution `(u, v, θ, p)` of `finite_time_blowup` read through `coords`:
`U = vel u v`, `Θ = read θ`, `P = read p`. Not carried over are the support radius `R`,
`Cauchy.SmoothL2`, the oddness and the conservation laws of `Cauchy.Preserved`, the vorticity
clauses of `Cauchy.Singular`, the divergence of the Sobolev norms in `Cauchy.Breakdown`, and
`Cauchy.Maximal` (uniqueness and non-continuation). -/
theorem euclidean_blowup :
  ∃ (a T : ℝ) (U : E → ℝ → E) (Θ P : E → ℝ → ℝ),
    0 < a ∧ 0 < T ∧
    ContDiffOn ℝ ∞ (fun z : E × ℝ => U z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
    ContDiffOn ℝ ∞ (fun z : E × ℝ => Θ z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
    ContDiffOn ℝ ∞ (fun z : E × ℝ => P z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
    (∀ t ∈ Ioo (-a) T, ∀ x : E,
      (∑ i : Fin 2, fderiv ℝ (fun y => U y t i) x (EuclideanSpace.single i (1:ℝ))) = 0 ∧
      deriv (U x) t + fderiv ℝ (fun y => U y t) x (U x t) +
        ∇ (fun y => P y t) x = Θ x t • EuclideanSpace.single 1 (1:ℝ) ∧
      deriv (Θ x) t + fderiv ℝ (fun y => Θ y t) x (U x t) = 0) ∧
    (∀ t ∈ Ico 0 T,
      U 0 t = 0 ∧ HasCompactSupport (fun x => Θ x t) ∧
      Integrable (fun x => ‖U x t‖^2) volume ∧ Integrable (fun x => (Θ x t)^2) volume ∧
      ∀ n : ℕ,
        Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => U y t) x‖^2) volume ∧
        Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => Θ y t) x‖^2) volume) ∧
    Tendsto (fun t => (T-t)^2 * ‖∇ (fun y => Θ y t) 0‖) (𝓝[<] T) atTop ∧
    Tendsto (fun t => ‖∇ (fun y => Θ y t) 0‖) (𝓝[<] T) atTop ∧
    Tendsto (fun t => ‖fderiv ℝ (fun y => U y t) 0‖) (𝓝[<] T) atTop ∧
    ∀ g : E × ℝ → ℝ, (∀ᶠ z in 𝓝 ((0:E),T), z.2 ∈ Ioo 0 T → g z = Θ z.1 z.2) →
      ¬ContDiffAt ℝ 1 g (0,T) := by
  obtain ⟨a,T,R,u,v,θ,p,r,l,ha,ht,_,c,j,_,h,s,b,k,_⟩ := finite_time_blowup
  have cu := c u (by simp)
  have cv := c v (by simp)
  have ch := c θ (by simp)
  have cp := c p (by simp)
  have d (f : Cauchy.Field) (cf : ContDiffOn ℝ ∞ f (Limit.slab a T))
      (t : ℝ) (i : t ∈ Ioo (-a) T) (x : E) : DifferentiableAt ℝ f (t,coords x) :=
    (cf.contDiffAt ((Limit.slab_open _ _).mem_nhds
      (show (t,coords x) ∈ Limit.slab a T from i))).differentiableAt (by simp)
  have a0 : -a < T := (neg_lt_zero.mpr ha).trans ht
  have q : ∀ᶠ t in 𝓝[<] T, -Cauchy.dy θ (t,0) ≤ ‖∇ (fun y => read θ y t) 0‖ := by
    filter_upwards [Ioo_mem_nhdsLT a0] with t i
    exact scalar_norm (d θ ch t i 0)
  refine ⟨a,T,vel u v,read θ,read p,ha,ht,vel_c cu cv,read_c ch,read_c cp,?_,?_,
    tendsto_atTop_mono' _ ?_ s.2.1,tendsto_atTop_mono' _ q s.1,
    tendsto_atTop_mono' _ ?_ s.2.2.1,obstruction k⟩
  · intro t i x
    have v0 := d v cv t i x
    have u0 := d u cu t i x
    have e := j t i (coords x)
    exact ⟨divergence u0 v0 e,momentum u0 v0 (d p cp t i x) e,transport (d θ ch t i x) e⟩
  · intro t i
    have w : t ∈ Ioo (-a) T := ⟨(neg_lt_zero.mpr ha).trans_le i.1,i.2⟩
    obtain ⟨_,l,h0,h1,_⟩ := h t i
    have g := read_orders (on_slice (a:=a) (T:=T) ch w) (b.1 θ (by simp) t i)
    change AllOrders (fun x => read θ x t) at g
    have y :=
      vel_orders ((on_slice (a:=a) (T:=T) cu w).comp coords.contDiff)
        ((on_slice (a:=a) (T:=T) cv w).comp coords.contDiff)
        (read_orders (on_slice (a:=a) (T:=T) cu w) (b.1 u (by simp) t i))
        (read_orders (on_slice (a:=a) (T:=T) cv w) (b.1 v (by simp) t i))
    change AllOrders (fun x => vel u v x t) at y
    refine ⟨?_,confined (θ:=θ) (t:=t) l,y.zeroth,?_,fun n => ⟨y n,g n⟩⟩
    · apply coords.injective
      rw [read_pair]
      simp [VectorForm.read,h0,h1]
    simpa only [Real.norm_eq_abs,sq_abs] using g.zeroth
  · filter_upwards [q] with t m
    exact mul_le_mul_of_nonneg_left m (sq_nonneg _)
  filter_upwards [Ioo_mem_nhdsLT a0] with t i
  exact vel_norm (d u cu t i 0) (d v cv t i 0)

end
end BoussinesqWholePlane
