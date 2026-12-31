/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# Unforced inviscid Boussinesq blowup on the whole plane

This statement follows the freestanding Euclidean specification `BoussAudit.Euclidean` of
'aravindkarthigeyan/boussinesq-whole-plane' (e2a9024, tools/BoussClaim.lean), which imports
Mathlib alone and was written within the same project as the proof.
The first spatial coordinate has index 0, and the upward force uses index 1.
The velocity and temperature are square integrable at every regular nonnegative time.
The limit of each gradient norm is taken at the stationary origin through all earlier times.
There is no claim of compact support or Schwartz decay for the initial velocity.
-/

open MeasureTheory Set Filter Topology
open scoped Gradient ContDiff

namespace BoussinesqWholePlane

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- There is a classical solution of the unforced inviscid Boussinesq equations on the plane,
jointly smooth on `ℝ² × (-a, T)` and with every spatial derivative square integrable at each time
of `[0, T)`, whose temperature has compact support, for which the origin is a stationary particle
and at which `‖∇Θ‖`, `(T - t)² ‖∇Θ‖` and the operator norm of the spatial derivative of `U` tend to
infinity as `t ↑ T`. No function that agrees with the temperature at the points near `(0, T)`
with time in `(0, T)` is `C¹` at `(0, T)`. The statement asserts existence only: it has no bound
that is uniform in time and no uniqueness clause. -/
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
  by sorry

end BoussinesqWholePlane
