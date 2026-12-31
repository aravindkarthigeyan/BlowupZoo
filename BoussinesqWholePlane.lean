/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Overview
import BoussinesqWholePlane.Atlas
import BoussinesqWholePlane.Solution

/-!
# Finite-time blowup for the unforced inviscid Boussinesq equations on the plane

Root module of the library: it declares nothing and imports `Proof/Overview.lean` (whose
imports reach every module of the proof), `Solution.lean` and `Atlas.lean`.
The system is `∂ₜu + (u·∇)u + ∇p = θ e₂`, `∂ₜθ + u·∇θ = 0`, `∇·u = 0` on the whole plane `ℝ²`,
with no boundary, force, viscosity or thermal diffusion, and buoyancy `θ e₂` with coefficient one
in the vertical momentum equation. The library constructs a classical solution, jointly `C^∞` on
`ℝ² × (-a, T)` with `a, T > 0`, of finite energy, for which the norms of the temperature gradient
and of the velocity gradient at the origin, a stationary particle for `0 ≤ t < T`, both tend to
infinity as `t → T` from below.

## Main results

* `BoussinesqWholePlane.finite_time_blowup` (in `Proof/Solution.lean`, reached through
  `Proof/Overview.lean`): the full theorem, a proof of the proposition
  `BoussinesqWholePlane.Cauchy.FiniteTimeBlowup` of `Proof/Problem.lean`, which is stated over
  Mathlib alone for four real fields `u, v, θ, p` of `(t, (x, y))`, time first. Besides
  smoothness and the equations on `-a < t < T` and the singular limits at the origin, it contains
  sup and `L²` bounds uniform on `(-a, T)`; for `0 ≤ t < T` oddness under `x ↦ -x`, support of
  `θ` in a fixed square and conservation of the total energy and of the distribution of `θ`;
  oscillation of the vorticity at the origin between `-∞` and `+∞`; divergence of the spatial
  Sobolev norms `Hᵐ`, `m ≥ 3`; absence of a local `C¹` continuation of `θ` to the point
  `(T, 0)`; and uniqueness of the solution and maximality of the time `T` in two classes of
  classical solutions with the same velocity and temperature at time zero.
* `BoussinesqWholePlane.unforced_blowup` (in `Solution.lean`): the corollary in Mathlib notation
  on `EuclideanSpace ℝ (Fin 2)`, with a vector-valued velocity and arguments ordered space, then
  time. It asserts existence only: `a, T > 0`, joint smoothness and the three equations on
  `ℝ² × (-a, T)` (the buoyancy being `θ` times the second basis vector), and for `0 ≤ t < T` zero
  velocity at the origin, compactly supported temperature and square integrability of the velocity,
  the temperature and all their spatial derivative tensors; divergence of `‖∇θ(0,t)‖`, of
  `(T-t)² ‖∇θ(0,t)‖` and of the operator norm of the velocity gradient at the origin as `t → T`
  from below; and that no function equal to `θ` at the points of a neighbourhood of `(0, T)`
  with time in `(0, T)` is `C¹` at `(0, T)`.
* `BoussinesqWholePlane.pdeAtlas_blowup` (in `Atlas.lean`): the same corollary with the three
  fields packaged as a `Boussinesq.BoussinesqFields` record and the three equations replaced by
  the PDEAtlas predicate `Boussinesq.IsClassicalSolutionOn` on the times `(-a, T)`; the other
  clauses are unchanged.

Both corollaries restate `BoussinesqWholePlane.euclidean_blowup` (`Proof/VectorMain.lean`).
The module docstring of `Proof/Overview.lean` lists further forms of the result and the modules
that prove them.
-/
