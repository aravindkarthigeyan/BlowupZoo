/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import PDE.Fluid.Boussinesq.Model
import BoussinesqWholePlane.Proof.VectorMain

/-!
# The whole-plane result in the PDEAtlas model

This module restates the Euclidean blowup theorem `euclidean_blowup` in the vocabulary of the
PDEAtlas model of the two-dimensional inviscid Boussinesq equations
(`PDE.Fluid.Boussinesq.Model`): the three fields are packaged as a
`Boussinesq.BoussinesqFields` record (velocity, temperature and pressure on `ℝ^2 × ℝ`, arguments
ordered `(x, t)`), and the three displayed equations are replaced by the predicate
`Boussinesq.IsClassicalSolutionOn` on the time interval `(-a, T)`. That predicate uses the
classical solution structure, advection, incompressibility and vertical buoyancy `θ e₂`
(upward, coefficient `+1`, in the second coordinate direction) of the imported model, and it
bundles regularity side conditions: joint `C¹` regularity of the three fields on `ℝ^2 × (-a, T)`
and differentiability in time of the velocity and temperature at every `x` and `t ∈ (-a, T)`. No
new analysis is involved: the adapter weakens joint `C^∞` to joint `C¹`, derives the
differentiability in time from joint smoothness on the open strip, and identifies the vector
`θ e₂` with `Boussinesq.buoyancyForce θ`. The remaining clauses are copied unchanged.

## Main results

* `pdeAtlas_blowup`: existence of a jointly smooth classical solution of the PDEAtlas
  Boussinesq model on `ℝ^2 × (-a, T)` whose temperature gradient and velocity gradient at the
  stationary particle `x = 0` blow up as `t ↑ T`.

This statement has no numbered counterpart in the companion: the section "The vector formulation
on the Euclidean plane" (page 85) writes the three equations of `euclidean_blowup` in the
notation of the PDEAtlas model, and this module packages them as the model's predicate.
-/

open Boussinesq Set Filter Topology MeasureTheory
open scoped ContDiff Gradient

namespace BoussinesqWholePlane

/-- If `(x, t) ↦ f x t`, with values in a real normed space, is jointly `C^∞` on the open strip
`ℝ^2 × (-a, T)`, then for every point `x` and every time `t ∈ (-a, T)` the time slice
`r ↦ f x r` is differentiable at `t`. -/
private lemma along_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a T : ℝ} (f : ℝ^2 → ℝ → E)
    (h : ContDiffOn ℝ ∞ (fun z : ℝ^2 × ℝ => f z.1 z.2) (univ ×ˢ Ioo (-a) T))
    (x : ℝ^2) {t : ℝ} (i : t ∈ Ioo (-a) T) :
    DifferentiableAt ℝ (fun r => f x r) t := by
  have c := h.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (x,t) ∈ (univ ×ˢ Ioo (-a) T) from ⟨mem_univ _,i⟩))
  have g : DifferentiableAt ℝ (fun s : ℝ => (x,s)) t := by fun_prop
  exact (c.differentiableAt (by simp)).comp t g

/-- For every real `r`, the vector `r e₂` (`r` times the second standard basis vector of `ℝ^2`)
equals the PDEAtlas buoyancy force `Boussinesq.buoyancyForce r`. -/
private lemma vertical (r : ℝ) :
    r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = buoyancyForce r := by
  ext i
  fin_cases i <;> simp [buoyancyForce]

/-- Finite-time blowup for the unforced inviscid 2D Boussinesq equations on the whole plane,
stated for the solution class of the PDEAtlas model. There are no hypotheses: the theorem asserts
the existence of `a > 0`, `T > 0` and a record `s : Boussinesq.BoussinesqFields` (velocity
`s.velocity : ℝ^2 → ℝ → ℝ^2`, temperature and pressure `ℝ^2 → ℝ → ℝ`, arguments ordered
`(x, t)`) with:

* `s` is a classical solution in the sense of `Boussinesq.IsClassicalSolutionOn` on the times
  `(-a, T)`: incompressibility, the momentum equation with buoyancy force `θ e₂` and the
  transport equation for the temperature hold at every `x` and every `t ∈ (-a, T)`, together
  with the regularity side conditions of that predicate (the three fields are jointly `C¹` on
  `ℝ^2 × (-a, T)`, and the velocity and temperature are differentiable in time at every `x` and
  every `t ∈ (-a, T)`);
* velocity, temperature and pressure are jointly `C^∞` on `ℝ^2 × (-a, T)`;
* for every `t ∈ [0, T)`: the origin is a stationary particle, `s.velocity 0 t = 0`; the
  temperature at time `t` has compact support; the squared Euclidean norm of the velocity and
  the square of the temperature are integrable for Lebesgue measure; and for every `n` the
  squared norms of the `n`-th spatial Fréchet derivatives of the velocity and of the temperature
  are integrable;
* as `t ↑ T`: `(T - t)² |∇θ(0, t)| → ∞`, `|∇θ(0, t)| → ∞`, and the operator norm of the spatial
  derivative of the velocity at the origin tends to `∞`;
* no function `g : ℝ^2 × ℝ → ℝ` that agrees with the temperature at the points of some
  neighbourhood of `(0, T)` whose time lies in `(0, T)` is `C¹` at `(0, T)`.

This is `euclidean_blowup` with its three pointwise equations repackaged as
`Boussinesq.IsClassicalSolutionOn`; all other clauses are those of that theorem. -/
theorem pdeAtlas_blowup :
    ∃ (a T : ℝ) (s : BoussinesqFields),
      0 < a ∧ 0 < T ∧
      IsClassicalSolutionOn s (Ioo (-a) T) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ^2 × ℝ => s.velocity z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ^2 × ℝ => s.temperature z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ^2 × ℝ => s.pressure z.1 z.2) (univ ×ˢ Ioo (-a) T) ∧
      (∀ t ∈ Ico 0 T,
        s.velocity 0 t = 0 ∧ HasCompactSupport (fun x => s.temperature x t) ∧
        Integrable (fun x => ‖s.velocity x t‖^2) volume ∧
        Integrable (fun x => (s.temperature x t)^2) volume ∧
        ∀ n : ℕ,
          Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => s.velocity y t) x‖^2) volume ∧
          Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => s.temperature y t) x‖^2) volume) ∧
      Tendsto (fun t => (T-t)^2 * ‖∇ (fun y => s.temperature y t) 0‖) (𝓝[<] T) atTop ∧
      Tendsto (fun t => ‖∇ (fun y => s.temperature y t) 0‖) (𝓝[<] T) atTop ∧
      Tendsto (fun t => ‖fderiv ℝ (fun y => s.velocity y t) 0‖) (𝓝[<] T) atTop ∧
      ∀ g : ℝ^2 × ℝ → ℝ, (∀ᶠ z in 𝓝 ((0:ℝ^2),T), z.2 ∈ Ioo 0 T →
        g z = s.temperature z.1 z.2) → ¬ContDiffAt ℝ 1 g (0,T) := by
  obtain ⟨a,T,U,Θ,P,ha,ht,cu,ch,cp,eq,energy,fast,heat,vel,noext⟩ :=
    BoussinesqWholePlane.euclidean_blowup
  refine ⟨a,T,⟨U,Θ,P⟩,ha,ht,?_,cu,ch,cp,energy,fast,heat,vel,noext⟩
  refine ⟨cu.of_le (by simp),ch.of_le (by simp),cp.of_le (by simp),?_,?_,?_,?_,?_⟩
  · intro x t i
    exact along_time U cu x i
  · intro x t i
    exact along_time Θ ch x i
  · intro x t i
    exact (eq t i x).1
  · intro x t i
    exact (eq t i x).2.1.trans (vertical _)
  intro x t i
  exact (eq t i x).2.2

end BoussinesqWholePlane
