/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Vortex

/-!
# Whole-plane blowup at a fixed point

This module states the blowup theorem in a detailed, self-contained form, `fixed_origin_blowup`,
using only Mathlib types and operations (`fderiv`, `iteratedFDeriv`, `ContDiffOn`, `ContDiffAt`,
`Integrable`, `IntegrableOn`, `Tendsto`): a smooth solution of the unforced inviscid 2D
Boussinesq equations on the whole plane, odd under `x ↦ -x`, whose singularity forms at the
origin, which is a stationary point of the flow. It corresponds to page 5 of the companion
(Sections 1.1 "Which solutions are compared?" and 1.2 "An oscillatory velocity gradient", whose
display (1.3) is the list of limits along the two sequences of times). The theorem is an
assembly of results proved elsewhere for the shifted solution `Fiber.Atlas.flow s` of
`Proof/Impact.lean`: smoothness, energy and the equations (`translate_c`, `translated`), oddness
and uniform bounds (`Proof/Fixed.lean`), the temperature-gradient blowup and its rate
(`fixed_blowup` of `Proof/Fixed.lean`, `fast_blowup` of `Proof/Rate.lean`), the local
obstruction (`local_obstruction`) and the vorticity statements of `Proof/Vortex.lean`.

Conventions. Space-time is `ℝ × ℝ × ℝ = ℝ × (ℝ × ℝ)` with points `(t,(x₁,x₂))`, so the directions
`(1,0,0)`, `(0,1,0)`, `(0,0,1)` are `∂_t`, `∂_{x₁}`, `∂_{x₂}`. The velocity is `(u,v)`, `θ` is
the temperature and `p` the pressure; the buoyancy `θ` forces the vertical velocity `v` with a
plus sign. Norms on `ℝ × ℝ` and on the velocity gradient `((∂₁u,∂₂u),(∂₁v,∂₂v))` are sup norms.
The vorticity at the origin is `∂₁v - ∂₂u`.

The theorem provides two interlacing sequences of times, `r n < l n < r (n+1)`, with `r n ↑ T`.
At a return time `r n` the vorticity at the origin is large and negative, and the product of
the remaining time `T - r n` with the norm of the velocity gradient tends to zero. At the
intermediate times `l n` the vorticity has large positive pulses whose product with the
remaining time tends to infinity.

## Main results

* `fixed_origin_blowup`: existence of the solution described above, with uniform energy and
  sup bounds, uniformly bounded temperature support, blowup of `-∂₂θ` at the origin faster than
  `(T-t)⁻²`, blowup and oscillation of the velocity gradient at the origin, and no `C¹`
  extension of `θ` at `(T,0)`.
-/

namespace BoussinesqWholePlane
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

open BoussinesqWholePlane.Fiber BoussinesqWholePlane.Fiber.Piece BoussinesqWholePlane.Fiber.Atlas

/-- Uniform bounds for the shifted solution `flow s`, for every `s : Start`: there is a constant
`B > 0` with `1 + width s ≤ B` such that, for every time `t ∈ [0, lifespan s)` and every `f`
among the two velocity components `U`, `V` and the temperature `H` of `flow s`, the slice
`x ↦ f (t,x)` is square integrable on the plane, for every `n` the norm of the `n`-th Fréchet
derivative of `f` in all three space-time variables, evaluated at `(t,x)`, is square integrable
in `x`, `∫ f(t,x)² dx ≤ B`, `|f (t,x)| ≤ B` for all `x`, and `f (t,-x) = -f (t,x)` for all `x`.
Here `width s` is the bound of `Proof/Fixed.lean` on particle displacements, and `B` is the
largest of `1`, `1 + width s` and the three constants `budget s k`. -/
private theorem uniform_data (s : Start) :
    ∃ B : ℝ, 0 < B ∧ 1+width s ≤ B ∧
      ∀ t ∈ Ico 0 (lifespan s),
      ∀ f ∈ ({(flow s).U,(flow s).V,(flow s).H} : Set (ℝ × ℝ × ℝ → ℝ)),
        Integrable (fun x : ℝ × ℝ => ‖f (t,x)‖^2) volume ∧
        (∀ n : ℕ, Integrable (fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ n f (t,x)‖^2) volume) ∧
        (∫ x : ℝ × ℝ, (f (t,x))^2) ≤ B ∧
        (∀ x : ℝ × ℝ, ‖f (t,x)‖ ≤ B) ∧ (∀ x : ℝ × ℝ, f (t,-x) = -f (t,x)) := by
  let B := max (max 1 (1+width s)) (max (budget s v₁) (max (budget s v₂) (budget s temp)))
  refine ⟨B,lt_of_lt_of_le zero_lt_one (le_max_of_le_left (le_max_left _ _)),
    le_max_of_le_left (le_max_right _ _),?_⟩
  intro t a f h
  have e := (translated s _ (offset_pos s) a).1
  have j : (∀ n : ℕ, Limit.finiteAt t f n) ∧
      ∃ k : Piece, f = move (offset s) (value s k) ∧ budget s k ≤ B := by
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨fun n => (e n).1,v₁,rfl,le_max_of_le_right (le_max_left _ _)⟩
    · exact ⟨fun n => (e n).2.1,v₂,rfl,le_max_of_le_right (le_max_of_le_right (le_max_left _ _))⟩
    exact ⟨fun n => (e n).2.2,temp,rfl,le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  obtain ⟨u,k,rfl,b⟩ := j
  have y := bounded_move a k
  exact ⟨u 0,fun n => energy_iterated (u n),y.1.trans b,fun x => (y.2 x).trans b,odd_move a k⟩

/-- Finite-time blowup at a stationary point for the unforced inviscid 2D Boussinesq equations on
the whole plane, with no hypotheses. There exist `a, T, B > 0`, real functions `u`, `v`, `θ`, `p`
of `(t,(x₁,x₂)) ∈ ℝ × ℝ × ℝ` and real sequences `r`, `l` such that:

* `u`, `v`, `θ`, `p` are `C^∞` on the open slab `-a < t < T`;
* for every `t ∈ [0,T)` and each `f` among `u`, `v`, `θ`: the slice `x ↦ f (t,x)` is square
  integrable on the plane, for every `n` the norm of the `n`-th Fréchet derivative of `f` in all
  three space-time variables, evaluated at `(t,x)`, is square integrable in `x`,
  `∫ f(t,x)² dx ≤ B`, `|f (t,x)| ≤ B` for all `x`, and `f (t,-x) = -f (t,x)` for all `x`;
* for every `t ∈ [0,T)`: `θ (t,x) = 0` whenever the sup norm of `x` exceeds `B`, the velocity
  vanishes at the origin (so the origin is a stationary fluid point), and at every `x` the
  equations `u_t + u u_{x₁} + v u_{x₂} + p_{x₁} = 0`, `v_t + u v_{x₁} + v v_{x₂} + p_{x₂} = θ`,
  `θ_t + u θ_{x₁} + v θ_{x₂} = 0` and `u_{x₁} + v_{x₂} = 0` hold;
* at the origin, as `t ↑ T`: `-∂_{x₂}θ → +∞`, `(T-t)² (-∂_{x₂}θ) → +∞`, and the sup norm `M(t)`
  of the velocity gradient `((u_{x₁},u_{x₂}),(v_{x₁},v_{x₂}))` tends to `+∞`;
* `r` is strictly increasing with values in `(0,T)` and limit `T`, and `r n < l n < r (n+1)`;
  the vorticity `ω(t) = v_{x₁} - u_{x₂}` at the origin satisfies `ω (r n) → -∞`,
  `(T - r n) M (r n) → 0`, `ω (l n) → +∞` and `(T - l n) ω (l n) → +∞`, and `ω` is not
  Lebesgue integrable on `(0,T)`;
* no function `g` that agrees with `θ` at the points with time in `(0,T)` of some neighbourhood
  of `(T,(0,0))` is `C¹` at `(T,(0,0))`.

The witnesses are the shifted solution `Fiber.Atlas.flow s` for a `Start` `s`, with `a` its time
shift, `T = lifespan s`, `r = events s` and `l = rises s`. -/
theorem fixed_origin_blowup :
    ∃ (a T B : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ) (r l : ℕ → ℝ),
      0 < a ∧ 0 < T ∧ 0 < B ∧
      (∀ f ∈ ({u,v,θ,p} : Set (ℝ × ℝ × ℝ → ℝ)),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
      (∀ t ∈ Ico 0 T,
        (∀ f ∈ ({u,v,θ} : Set (ℝ × ℝ × ℝ → ℝ)),
          Integrable (fun x : ℝ × ℝ => ‖f (t,x)‖^2) volume ∧
          (∀ n : ℕ, Integrable (fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ n f (t,x)‖^2) volume) ∧
          (∫ x : ℝ × ℝ, (f (t,x))^2) ≤ B ∧
          (∀ x : ℝ × ℝ, ‖f (t,x)‖ ≤ B) ∧ (∀ x : ℝ × ℝ, f (t,-x) = -f (t,x))) ∧
        (∀ x : ℝ × ℝ, B < ‖x‖ → θ (t,x) = 0) ∧
        u (t,0,0) = 0 ∧ v (t,0,0) = 0 ∧
        ∀ x : ℝ × ℝ,
          let z := (t,x)
          let D := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f z
          let adv := fun f => D f (1,0,0) + u z * D f (0,1,0) + v z * D f (0,0,1)
          adv u + D p (0,1,0) = 0 ∧
          adv v + D p (0,0,1) = θ z ∧
          adv θ = 0 ∧
          D u (0,1,0) + D v (0,0,1) = 0) ∧
      (let X := fun (f : ℝ × ℝ × ℝ → ℝ) (t : ℝ) => fderiv ℝ f (t,0,0) (0,1,0)
       let Y := fun (f : ℝ × ℝ × ℝ → ℝ) (t : ℝ) => fderiv ℝ f (t,0,0) (0,0,1)
       let M := fun t => ‖((X u t,Y u t),(X v t,Y v t))‖
       let vort := fun t => X v t - Y u t
       Tendsto (fun t => -Y θ t) (𝓝[<] T) atTop ∧
       Tendsto (fun t => (T-t)^2 * (-Y θ t)) (𝓝[<] T) atTop ∧
       Tendsto M (𝓝[<] T) atTop ∧
       StrictMono r ∧ (∀ n, r n ∈ Ioo 0 T) ∧ Tendsto r atTop (𝓝 T) ∧
       (∀ n, r n < l n ∧ l n < r (n+1)) ∧
       Tendsto (fun n => vort (r n)) atTop atBot ∧
       Tendsto (fun n => (T-r n)*M (r n)) atTop (𝓝 0) ∧
       Tendsto (fun n => vort (l n)) atTop atTop ∧
       Tendsto (fun n => (T-l n)*vort (l n)) atTop atTop ∧
       ¬IntegrableOn vort (Ioo 0 T) volume) ∧
      ∀ g : ℝ × ℝ × ℝ → ℝ,
        (∀ᶠ z in 𝓝 (T,(0 : ℝ × ℝ)), z.1 ∈ Ioo 0 T → g z = θ z) →
        ¬ContDiffAt ℝ 1 g (T,0,0) := by
  obtain ⟨s⟩ := Start.exists
  obtain ⟨B,hB,w,q⟩ := uniform_data s
  refine ⟨(offset s).1,lifespan s,B,(flow s).U,(flow s).V,(flow s).H,(flow s).P,events s,rises s,
    offset_pos s,lifespan_pos s,hB,?_,?_,?_,local_obstruction s⟩
  · intro f hf
    have hc := translate_c s (offset s)
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    exact hc.2.2.2
  · intro t a
    have y (f : ℝ × ℝ × ℝ → ℝ)
        (h : f ∈ ({(flow s).U,(flow s).V,(flow s).H} : Set (ℝ × ℝ × ℝ → ℝ))) :
        f (t,0) = 0 := by
      have i := (q t a f h).2.2.2.2 0
      rw [neg_zero] at i
      linarith
    exact ⟨q t a,fun x i => confinement a x (w.trans_lt i),y _ (by simp),y _ (by simp),
      (translated s _ (offset_pos s) a).2⟩
  refine ⟨fixed_blowup s,?_,velocity_blowup s,event_chain s,event_window s,event_end s,
    fun n => ⟨(separation s n).1,(separation s n).2.1.trans (separation s n).2.2⟩,
    negative_sequence s,quiet_events s,positive_sequence s,strong_pulses s,infinite_vorticity s⟩
  have g := fast_blowup s
  simp only [stationary] at g
  exact g

end
end BoussinesqWholePlane
