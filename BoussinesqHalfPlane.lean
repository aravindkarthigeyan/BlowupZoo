/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqHalfPlane.Solution

/-!
# Finite-time blowup for the unforced inviscid Boussinesq equations in the upper half-plane

Root module of the library: it declares nothing and imports `Solution.lean`, whose imports reach
every module of the proof. The system, for the clockwise vorticity `ω`, the temperature `θ` and the
stream function `ψ` on `x₂ > 0`, is `∂ₜω + u · ∇ω = ∂₁θ`, `∂ₜθ + u · ∇θ = 0`, `-Δψ = ω`,
`u = (-∂₂ψ, ∂₁ψ)`, with `ψ = 0` on the wall `x₂ = 0`, and without forcing, viscosity or diffusion.

## Main results

* `BoussinesqHalfPlane.finiteTimeBlowup`: one smooth, compactly supported, symmetric datum has a
  classical solution of finite energy on `[0, T)` whose vorticity is bounded at each time and has
  supremum tending to infinity as `t` increases to `T`. This is the proposition
  `Boussinesq.BoundaryBlowup.FiniteTimeBlowup`.
* `BoussinesqHalfPlane.unforced_blowup`: the same statement over Mathlib alone.
* `BoussinesqHalfPlane.freestanding_iff`: the two statements are equivalent.

The solution is the restriction of a solution on the whole plane that is symmetric under reflection
in the wall and in the vertical axis; vorticity and temperature vanish on the wall at every time.
The construction uses the library `BoussinesqWholePlane`. The README of `BoussinesqHalfPlane/` has
the proof in words, the comparison with the theorems of Chen and Hou, and what is not claimed.
-/
