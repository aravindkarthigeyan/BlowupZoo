/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Impact

/-!
# Finite-time loss of regularity for inviscid Boussinesq on the plane

This module states the blowup theorem of the library in elementary terms, without any of the
library's own definitions: `whole_plane_blowup` mentions only Mathlib notions (`fderiv`,
`ContDiffOn`, `ContDiffAt`, `Integrable` for Lebesgue measure `volume`, `Continuous`,
`HasDerivAt`, `StrictMono`, `Tendsto`, and the intervals `Ico`, `Ioo`). It is the shorter
statement which the companion (Lean note on page 5) cites as answering the finite-energy
existence question; all the mathematics is in `Fiber.Atlas.particle_blowup`
(`Proof/Impact.lean`), of which this is an unfolding.

Conventions. Space-time is `ℝ × ℝ × ℝ = ℝ × (ℝ × ℝ)`, the product of the time axis with the
entire plane, with points written `(t,(x₁,x₂))`; so the directions `(1,0,0)`, `(0,1,0)` and
`(0,0,1)` are `∂_t`, `∂_{x₁}` (horizontal) and `∂_{x₂}` (vertical). The two components of
velocity are `u` and `v`, the transported scalar (temperature, buoyancy) is `θ`, and `p` is the
pressure. The buoyancy forces the vertical velocity with a plus sign. The positive number `a`
makes the fields smooth on an open time interval `(-a,T)` containing the initial time zero, so
that the data at time zero are smooth with no one-sided derivatives involved.

## Main results

* `whole_plane_blowup`: there are fields `u`, `v`, `θ`, `p` on the whole plane, `C^∞` for
  `-a < t < T`, which at every time `t ∈ [0,T)` satisfy the unforced inviscid Boussinesq
  equations at every point and have `u`, `v`, `θ` square integrable over the plane, and a
  continuous curve `γ`, a fluid trajectory on `[0,T)` with `γ T = 0`, such that `-∂_{x₂} θ`
  tends to `+∞` along `γ` at a strictly increasing sequence of times in `(0,T)` with limit
  `T`; no function equal to `θ` at the points with time in `(0,T)` of a neighbourhood of
  `(T,0)` is `C¹` at `(T,0)`.

`whole_plane_blowup` states the equations and the energy requirements directly.
`Fiber.Atlas.particle_blowup` additionally gives square integrability of every iterated
space-time derivative of `u`, `v`, `θ` on each time slice in `[0,T)`.
-/

namespace BoussinesqWholePlane
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Finite-time loss of regularity for the unforced inviscid 2D Boussinesq equations on the whole
plane, with no hypotheses. There exist `a > 0`, `T > 0`, real functions `u`, `v`, `θ`, `p` of
`(t,(x₁,x₂)) ∈ ℝ × ℝ × ℝ`, a curve `γ : ℝ → ℝ × ℝ` and times `r n` such that:

* `u`, `v`, `θ`, `p` are `C^∞` on the open strip `-a < t < T` (all positions of the plane);
* for every `t ∈ [0,T)` the functions `u(t,·)²`, `v(t,·)²`, `θ(t,·)²` are Lebesgue integrable
  over the plane, and at every point `(t,x)` the equations hold: with
  `D_t f = ∂_t f + u ∂_{x₁} f + v ∂_{x₂} f`, one has `D_t u + ∂_{x₁} p = 0`,
  `D_t v + ∂_{x₂} p = θ`, `D_t θ = 0` and `∂_{x₁} u + ∂_{x₂} v = 0` (partial derivatives are
  components of the Fréchet derivative `fderiv`);
* `γ` is continuous, `γ T = 0`, and `γ` is a fluid trajectory on `[0,T)`: it has derivative
  `(u(t,γ t), v(t,γ t))` at every `t ∈ [0,T)`;
* `r` is strictly increasing with values in `(0,T)` and `r n → T`, and the vertical temperature
  derivative diverges along the trajectory: `-∂_{x₂} θ (r n, γ (r n)) → +∞`;
* no local `C¹` extension exists: if `g` equals `θ` at all points with time in `(0,T)` of some
  neighbourhood of `(T,(0,0))`, then `g` is not `C¹` at `(T,(0,0))`.

This is `Fiber.Atlas.particle_blowup` with the predicate `ParticleSingular` unfolded and the
all-order energy condition weakened to square integrability of the fields themselves. -/
theorem whole_plane_blowup :
    ∃ (a T : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (r : ℕ → ℝ),
      0 < a ∧ 0 < T ∧
      (∀ f ∈ ({u,v,θ,p} : Set (ℝ × ℝ × ℝ → ℝ)),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
      (∀ t ∈ Ico 0 T,
        Integrable (fun x : ℝ × ℝ => ‖u (t,x)‖^2) volume ∧
        Integrable (fun x : ℝ × ℝ => ‖v (t,x)‖^2) volume ∧
        Integrable (fun x : ℝ × ℝ => ‖θ (t,x)‖^2) volume ∧
        ∀ x : ℝ × ℝ,
          let z := (t,x)
          let D := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f z
          let adv := fun f => D f (1,0,0) + u z * D f (0,1,0) + v z * D f (0,0,1)
          adv u + D p (0,1,0) = 0 ∧
          adv v + D p (0,0,1) = θ z ∧
          adv θ = 0 ∧
          D u (0,1,0) + D v (0,0,1) = 0) ∧
      Continuous γ ∧ γ T = 0 ∧
      (∀ t ∈ Ico 0 T, HasDerivAt γ (u (t,γ t),v (t,γ t)) t) ∧
      StrictMono r ∧ (∀ n, r n ∈ Ioo 0 T) ∧ Tendsto r atTop (𝓝 T) ∧
      Tendsto (fun n => -fderiv ℝ θ (r n,γ (r n)) (0,0,1)) atTop atTop ∧
      ∀ g : ℝ × ℝ × ℝ → ℝ,
        (∀ᶠ z in 𝓝 (T,(0 : ℝ × ℝ)), z.1 ∈ Ioo 0 T → g z = θ z) →
        ¬ContDiffAt ℝ 1 g (T,0,0) := by
  obtain ⟨w,a,T,γ,r,ha,hT,hc,he,h⟩ := Fiber.Atlas.particle_blowup
  refine ⟨a,T,w.U,w.V,w.H,w.P,γ,r,ha,hT,?_,?_,h⟩
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    exact hc.2.2.2
  intro t ht
  obtain ⟨e,k⟩ := he t ht
  exact ⟨(e 0).1,(e 0).2.1,(e 0).2.2,k⟩

end
end BoussinesqWholePlane
