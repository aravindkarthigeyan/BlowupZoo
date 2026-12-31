/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Localization
import BoussinesqWholePlane.Proof.Material
import BoussinesqWholePlane.Proof.Gauge
import BoussinesqWholePlane.Proof.Stability
import BoussinesqWholePlane.Proof.Iteration
import BoussinesqWholePlane.Proof.Radii
import BoussinesqWholePlane.Proof.JacobiGevrey
import BoussinesqWholePlane.Proof.ScalarTransfer
import BoussinesqWholePlane.Proof.PostReturn
import BoussinesqWholePlane.Proof.Time
import BoussinesqWholePlane.Proof.Compare
import BoussinesqWholePlane.Proof.ReturnPressure
import BoussinesqWholePlane.Proof.StraightPressure
import BoussinesqWholePlane.Proof.Orthogonal
import BoussinesqWholePlane.Proof.Series
import BoussinesqWholePlane.Proof.Limit
import BoussinesqWholePlane.Proof.EndpointPlane
import BoussinesqWholePlane.Proof.Embedding
import BoussinesqWholePlane.Proof.VectorMain
import BoussinesqWholePlane.Proof.Rescaled

/-!
# Whole-plane inviscid Boussinesq: index of the library

This module contains no declarations. It imports twenty modules of `Proof` whose combined
dependency closure is all 173 modules of that folder, so that building it checks the whole
development, and it lists the public statements together with the modules that prove them. The
theorems of the library root are derived from `euclidean_blowup` below:
`BoussinesqWholePlane.unforced_blowup` has the same statement, and
`BoussinesqWholePlane.pdeAtlas_blowup` repackages its three pointwise equations as the
classical-solution predicate of the PDEAtlas model.

The equations are the unforced inviscid 2D Boussinesq equations on the whole plane,
`∂ₜu + (u · ∇)u + ∇p = (0, θ)`, `∂ₜθ + u · ∇θ = 0`, `div u = 0`, with buoyancy entering the
vertical momentum equation with a plus sign. Except in `euclidean_blowup`, fields are real
functions of `(t, (x, y)) ∈ ℝ × (ℝ × ℝ)`, time first, and the plane carries the sup norm.

In the old file names of the proof companion and of its page index this module is
`Ten/Bouss.lean`. See the library README for a guide to the results.

## Blowup theorems

Each of these asserts the existence of a solution and has no hypotheses, except that
`prescribed_blowup` is quantified over a time `τ > 0` and a tolerance `ε > 0`. All of them belong
to the dependency closure of `Proof/VectorMain.lean` (139 modules), except `prescribed_blowup`
(`Proof/Rescaled.lean`).

* `BoussinesqWholePlane.euclidean_blowup` states the equations in Euclidean space
  with a vector-valued velocity and the usual gradient. At every time `t ∈ [0, T)` before the
  singular time `T`, the spatial derivatives of every order of the velocity and of the
  temperature are square integrable over the plane.
* `BoussinesqWholePlane.finite_time_blowup` combines the regularity, conservation,
  singularity and comparison statements for one solution. Its statement is the
  proposition `BoussinesqWholePlane.Cauchy.FiniteTimeBlowup` of `Proof/Problem.lean`, a module
  whose only import is Mathlib.
* `BoussinesqWholePlane.prescribed_blowup` places the singularity at any specified
  positive time, with the velocity and temperature small in amplitude
  and L² and the temperature confined to an arbitrarily small square. It is obtained from
  `finite_time_blowup` by the dilations of `Proof/Dilation.lean`.
* `BoussinesqWholePlane.unique_sobolev_blowup` gives a smooth solution on `[0, T)` that blows
  up at `T` and whose velocity and temperature are determined by their initial values in the class
  of classical solutions on `[0, T)` with `u`, `v`, `θ` C² in space-time and continuous in time with
  values in spatial H², and `p` C¹ (pressures are not compared); the temperature of a solution in
  that class with these data is not C¹ at `(T, 0)`. The statement writes out class and equations.
* `BoussinesqWholePlane.sobolev_blowup` includes time smoothness in spatial L²
  of all derivatives, including those of the pressure gradient.
* `BoussinesqWholePlane.no_global_solution` gives one smooth solution with finite maximal lifespan
  and excludes any regular solution with the same initial velocity and temperature through the
  terminal time. The comparison class and PDE appear in its statement.
* `BoussinesqWholePlane.fixed_origin_blowup` gives the whole-plane result with uniform
  control of energy and amplitude, compactly supported temperature,
  one-sided divergence of both gradients and oscillations of vorticity.
* `BoussinesqWholePlane.whole_plane_blowup` states the whole-plane equations, the energy
  condition and the loss of regularity in physical coordinates. The result
  is unconditional. `BoussinesqWholePlane.Fiber.Atlas.particle_blowup` additionally
  gives, on each time slice `t ∈ [0, T)`, finite square integrals of the space-time derivatives
  of every order of the velocity and of the temperature.

## Ingredients imported directly

* `BoussinesqWholePlane.Limit.Cascade.implies_plane_blowup` (`Limit`) is conditional: from
  compact Cauchy, energy and peak estimates on a sequence of stages (the structure `Cascade`)
  it deduces `Limit.PlaneBlowup`: the limit of the stages is a smooth solution of the PDE whose
  temperature has no C¹ extension at `(T, 0)`. No `Cascade` is constructed in this library; the
  main proof takes the limit in material coordinates (`Frost`, `Balance`).
* `JacobiGevrey` solves a two-point boundary problem for a Jacobi operator on Hilbert spaces
  whose coefficients and right-hand side depend smoothly on a parameter, with uniqueness and
  with Gevrey bounds (weights `r^n / (n!)²`) on all parameter derivatives of the solution
  (`gevrey_jacobi`).
* `BoussinesqWholePlane.Fiber.Initial.endpoint` (`EndpointPlane`) corrects a sufficiently
  accurate trial material path, with small area defect and momentum error (the hypotheses
  `Initial`), to an exact one, with explicit Gevrey and energy bounds on the correction. This is
  an earlier variant and is not instantiated: the insertion step `Fiber.Signal.Flight.insert`
  (`Insert`) uses `Fiber.Dense.endpoint` (`Dense`), whose cost is linear in the norm of the
  embedding.
* `ScalarTransfer` supplies the admissible weights and the initial-value datum for the weighted
  transverse equation `(p y')' - q y = f`, next to the two-point datum of `ScalarData`.
* `PostReturn` proves the normalized passage to the next return: the returned data generate the
  next shear window, in which the amplitude `A` vanishes again and the gradient amplitude
  `|k| B` is bounded below in terms of its values at all earlier times.
* `ReturnPressure` gives the sign of the pressure term through a return and the angle at the
  return; `Compare` is the one-sided second-order comparison lemma for the gradient amplitude.
* `Radii` gives the loss of radius for one derivative in the Gevrey weights `r^n / (n!)²`, and
  `Time` the Poincaré inequality in time for paths vanishing at both ends.

## Independent localization estimates

The modules of this section are supplementary: they are outside the dependency closure of
`Proof/VectorMain.lean` and are reachable only through this module.

* `BoussinesqWholePlane.Slow.Flow.physical` and `BoussinesqWholePlane.Slow.Flow.all_residuals`
  (`Proof/Physical.lean`) concern the whole-plane trial fields obtained by cutting off a smooth
  space-periodic solution: they are divergence free and solve the equations up to explicit
  residuals, and the fourth power of every iterated spatial derivative of each residual has
  integral at most `C ε²` over the plane, for `ε ∈ (0, 1]` and uniformly in `t ∈ [0, T]`.
* `BoussinesqWholePlane.Slow.fourth_stability` (`Proof/Stability.lean`) is a Grönwall bootstrap
  `e t ≤ ε² (exp (K t) - 1)`. The differential inequality `e' ≤ K e + K ε²` is a hypothesis of
  the theorem; it is not derived from the equations in this library.
* `BoussinesqWholePlane.long_strip` (`Proof/Localization.lean`) gives an arbitrarily accurate
  approximate shear: seeds `p` with `Localized p G η T ρ` for every tolerance `ρ > 0`.
* `BoussinesqWholePlane.Seed.area` (`Proof/Jacobian.lean`) and `BoussinesqWholePlane.motion`
  (`Proof/Localization.lean`) check its kinematics while the shear amplitude is at most `p.K` in
  absolute value: the shear map has Jacobian determinant `1`, and the stated velocity and
  acceleration are the time derivatives of position and velocity.
* `BoussinesqWholePlane.material_curl_bound` (`Proof/Material.lean`) bounds the solution of a
  projection problem on the closure of the rotated gradients, for a continuous vector field
  vanishing outside the square `[-1, 1]²`, by the L² norm of the scalar curl of that field.
* `BoussinesqWholePlane.restore_area` (`Proof/Determinant.lean`) restores the constraint
  `det = 1` by a fixed point in a Banach space, for an increment `y` tangent to the constraint
  with `‖T‖ ‖y‖ ≤ 1/8`; the bilinear map `T` solving the linearized constraint is a hypothesis.
* `BoussinesqWholePlane.newton_identity` (`Proof/Determinant.lean`) is the algebraic identity
  for the momentum residual after such a corrected Newton step.
* `BoussinesqWholePlane.repaired_residual` (`Proof/Gauge.lean`) is its counterpart for a
  pressure update that uses the full corrected displacement, in which the old pressure gradient
  does not occur.
* `StraightPressure` bounds a quadratic form built from the Jacobian matrix of the trial map
  `(s, y) ↦ (s, y + b f(s) g(y))` in a straight frame, `Orthogonal` shows that the two
  nonlinear terms at the same expansion order take values in complementary lines, `Series`
  treats a finite Neumann-type series for an approximate inverse, and `Iteration` is an abstract
  quadratically convergent iteration in a complete metric space.

## The construction

One wave is inserted into an exact stage in `Insert`, by the Newton iteration of `Dense`. The
exact sequence of material stages is in `Steps`. `Fiber.Start.lower` and
`Fiber.Start.peak_growth` (both in `Steps`) show that at the starting time `τ_j` of the `j`-th
shear cycle every stage `n ≥ j` has minus its vertical temperature gradient at the central
label at least `G_j/2 - 2`, and that these lower bounds tend to infinity. `Phase` proves the
estimate for the projected Jacobi inverse at a new angle, and `Stack` carries the resulting
phase classes through any fixed number of successive insertions.
`Frost` and `Balance` pass to the material limit. `Temporal`
and `Mass` prove joint smoothness in time and space. `Atlas`, `Eulerian`,
`Stored` and `Impact` recover physical coordinates, construct the
pressure, prove finite energy, and show singularity at the terminal point.
`Sym` proves parity under central reflection and that the temperature stays confined.
`Lasting`, `Rate`, `Fixed` and `Vortex` establish the limits as the time increases to the
blowup time and the oscillations of the velocity gradient at the origin. `Pairing`, `Power`,
`CompareFlow` and `RegularFlow` prove uniqueness and maximality.
-/
