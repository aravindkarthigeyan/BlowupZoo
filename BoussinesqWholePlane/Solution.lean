/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.VectorMain

/-!
# The whole-plane theorem in the notation of the Comparator challenge

This module restates the Euclidean corollary `euclidean_blowup` of the main theorem
`finite_time_blowup` under the name `unforced_blowup`, with the statement written out in exactly
the form of the Comparator challenge file `ComparatorChallenges/BoussinesqWholePlane.lean`. The
unknowns are a velocity `U : E → ℝ → E`, a temperature `Θ : E → ℝ → ℝ` and a pressure
`P : E → ℝ → ℝ` on the Euclidean plane `E = EuclideanSpace ℝ (Fin 2)`; the order of the arguments
is space, then time, and the basis vectors are indexed by `0` and `1`. No mathematics is done
here: the proof is the term `euclidean_blowup`.

## Main results

* `unforced_blowup`: existence of a classical solution of the unforced inviscid Boussinesq
  equations on `ℝ² × (-a, T)`, jointly smooth and with all spatial derivatives square integrable
  for `0 ≤ t < T`, whose temperature gradient and velocity gradient at the stationary particle
  `0` tend to infinity as `t ↑ T`, and whose temperature has no local `C¹` extension through
  `(0, T)`.

The statement asserts existence only; uniform bounds, conservation laws, Sobolev norm blowup,
uniqueness and maximality are part of `finite_time_blowup` (`Proof/Solution.lean`).

Companion: "The vector formulation on the Euclidean plane" (page 85), where the Euclidean form
is derived; the proof itself is in `Proof/VectorMain.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped Gradient ContDiff

namespace BoussinesqWholePlane

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **Finite-time blowup for the unforced inviscid 2D Boussinesq equations on the whole plane,
Euclidean form.** Here `E = EuclideanSpace ℝ (Fin 2)` and fields take the space variable first,
then time. There are no hypotheses. There exist reals `a > 0`, `T > 0`, a velocity
`U : E → ℝ → E`, a temperature `Θ : E → ℝ → ℝ` and a pressure `P : E → ℝ → ℝ` such that:

* `U`, `Θ` and `P` are jointly `C^∞` in `(x, t)` on `E × (-a, T)`;
* at every `x : E` and every `t ∈ (-a, T)`, in particular at `t = 0`, the velocity is divergence
  free, `∑ᵢ ∂ᵢUᵢ = 0`, and the momentum equation `∂ₜU + (U · ∇)U + ∇P = Θ e₂` and the transport
  equation `∂ₜΘ + U · ∇Θ = 0` hold, where `e₂ = EuclideanSpace.single 1 1` is the second
  (vertical) basis vector, of index `1` in `Fin 2`, so that the buoyancy is `+Θ` with
  coefficient one, and there is no forcing, viscosity or diffusion;
* for every `t ∈ [0, T)`: the origin is a stationary particle, `U(0, t) = 0`; `Θ(·, t)` has
  compact support; `‖U(·, t)‖²` and `Θ(·, t)²` are integrable over the plane; and for every `n`
  the squared norms of the `n`-th spatial Fréchet derivatives (`iteratedFDeriv`) of `U(·, t)`
  and of `Θ(·, t)` are integrable;
* as `t → T` with `t < T`: `(T - t)² ‖∇Θ(0, t)‖ → ∞`, `‖∇Θ(0, t)‖ → ∞`, and the operator norm
  of the spatial derivative `DU(0, t)` tends to `∞`;
* no function `g : E × ℝ → ℝ` that agrees with `Θ` at those points of some neighbourhood of
  `(0, T)` whose time lies in `(0, T)` is `C¹` at `(0, T)`.

Each integrability clause is for one time at a time, and nothing is asserted about uniqueness.
The statement coincides with that of `euclidean_blowup`, which is its proof, and with that of
the Comparator challenge `ComparatorChallenges/BoussinesqWholePlane.lean`. -/
theorem unforced_blowup :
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
      ¬ContDiffAt ℝ 1 g (0,T) :=
  euclidean_blowup

end BoussinesqWholePlane
