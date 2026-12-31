/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Rate

/-!
# Odd symmetry, the stationary central particle and uniform bounds on the lifespan

All stages of the construction are odd under the central reflection `p ↦ -p` of their parameter
spaces (`State.odd`), so the limiting Lagrangian fields `field s h` (displacement, velocity,
acceleration, temperature) are odd in the label. Hence the particle with label `0` stays at the
origin, the space-time translation `offset s` is a pure time shift, and the blowup of
`-∂_{x₂}H` along the central trajectory (`Atlas.blows_up`, `Atlas.divergent`) takes place at the
origin of the plane. This gives the unconditional statement `Limit.plane_blowup`.

The second part bounds the Eulerian fields on the whole lifespan by a single constant, using the
terminal records `terminal s h 0` of the limit (a continuous path in `L²(ℝ²)` and a continuous
path in the bounded continuous functions, both on the closed interval `[0, S_*]`,
`S_* = s.expiry`) and the fact that the Lagrangian map `pos s t` preserves Lebesgue measure. It
also shows that the temperature stays supported in a fixed ball.

Conventions: space-time points are `(t, x)` with `x ∈ Plane = ℝ × ℝ` under the sup norm;
`flow s` is the solution `solution s` translated by `offset s`, defined for
`0 ≤ t < lifespan s = S_* - (offset s).1`; `value s h` is the Eulerian field of the piece `h`
and `field s h` the same piece in label coordinates.

## Main definitions

* `Atlas.squarePath`, `Atlas.boundedPath`: the `L²` and the bounded continuous representative of
  the piece `h` in label coordinates, as continuous paths on `[0, S_*]`.
* `Atlas.budget`, `Atlas.width`: the uniform bound for the piece `h` and for the displacement.

## Main results

* `Converge.odd_limit`, `Atlas.odd_field`, `Atlas.odd_value`, `Atlas.odd_move`: oddness of the
  limit in label and in Eulerian coordinates.
* `Atlas.fixed`, `Atlas.stationary`: the central particle and the shifted central trajectory are
  identically `0`.
* `Atlas.fixed_blowup`, `Atlas.fixed_singular`, `Limit.plane_blowup`: blowup at the origin and
  the resulting singular solution.
* `Atlas.change_integral`: integrals over the plane are invariant under `pos s t`.
* `Atlas.bounded_move`: uniform `L²` and sup bounds for the shifted Eulerian fields.
* `Atlas.confinement`: the temperature of `flow s` vanishes for `‖x‖ > 1 + width s`.
* `Atlas.energy_iterated`: square integrability of iterated derivatives from `Limit.finiteAt`.

This formalizes parts of "Why the inverse is global" (p. 69) and "The equations, confinement and
the initial slice" (p. 71) of the companion.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece Parity
variable {T : ℝ} {s : Start} {t : ℝ}

/-- Every scalar component of a stage `a : State s` is odd under the central reflection of its
parameter space `a.P`: for each of the seven pieces `h` (the two components of the displacement,
of the velocity and of the acceleration, and the temperature) and every `p ∈ a.P`,
`a.component h (-p) = -a.component h p` as continuous functions of time. This unpacks the oddness
recorded in `a.core` (fields `path` and `heat`). -/
lemma State.odd (a : State s) (h : Piece) : rev (a.component h) = -a.component h := by
  have i := a.core.path
  cases h
  · exact rise (rb_one i)
  · exact fall (rb_one i)
  · exact rise (rb_two i)
  · exact fall (rb_two i)
  · exact rise (rb_three i)
  · exact fall (rb_three i)
  exact a.core.heat

namespace Converge

/-- For every piece `h` the physical fields `total s h i` of the stages converge to the limit
`allTime s h` pointwise in the label: for each `x ∈ ℝ²`, `total s h i x → allTime s h x` in
`C([0, S_*], ℝ)` (sup norm in time) as `i → ∞`, where `S_* = s.expiry`. -/
lemma total_point (s : Start) (h : Piece) : Point (total s h) (allTime s h) := by
  intro p
  apply (((evaluateAt 0).continuous.tendsto _).comp (terminal_lim s h p)).congr'
  exact Eventually.of_forall fun n => congrFun (full_view s h n).recover p

/-- The physical field of the piece `h` at stage `i` is odd in the label:
`total s h i (-x) = -total s h i x` for `x ∈ ℝ²`, as functions of time on `[0, S_*]`. -/
lemma odd_total (s : Start) (h : Piece) (i : ℕ) : rev (total s h i) = -total s h i := by
  let a := s.run i
  let f := cut (s.spare i).le (a.component h)
  have k : rev f = -f := cut_rev _ (a.odd h)
  funext p
  change f (a.ι (-p)) = -f (a.ι p)
  rw [map_neg]
  exact congrFun k _

/-- The limit `allTime s h` of each piece `h` is odd in the label:
`allTime s h (-x) = -allTime s h x` for `x ∈ ℝ²`, as functions of time on `[0, S_*]`. It is the
pointwise limit of the odd fields `total s h i`. -/
lemma odd_limit (s : Start) (h : Piece) : rev (allTime s h) = -allTime s h :=
  point_odd (total_point s h) (odd_total s h)

/-- The limiting temperature in label coordinates vanishes outside the closed unit ball: if
`‖x‖ > 1` (sup norm on `ℝ²`) then `allTime s temp x = 0`, as a function of time on `[0, S_*]`. -/
lemma temp_outside (s : Start) {x : Plane} (h : 1<‖x‖) : allTime s temp x = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (total_point s temp x) tendsto_const_nhds
  refine Eventually.of_forall fun i => ?_
  change cutLine (s.spare i).le ((s.run i).θ ((s.run i).ι x)) = 0
  rw [(s.run i).core.compact _ h,map_zero]

end Converge

namespace Atlas

/-- Each piece of the limit in label coordinates is odd in the label at every time:
`field s h (t, -x) = -field s h (t, x)` for all real `t` and all `x ∈ ℝ²`. -/
lemma odd_field (s : Start) (h : Piece) (t : ℝ) (x : Plane) :
    field s h (t,-x) = -field s h (t,x) :=
  congrArg (fun v : Line s.expiry => v (clampTime s.duration t)) (congrFun (odd_limit s h) x)

/-- Each piece of the limit in label coordinates vanishes at the label `0`: `field s h (t, 0) = 0`
for all real `t`. -/
lemma at_zero (s : Start) (h : Piece) (t : ℝ) : field s h (t,0) = 0 := by
  have i := odd_field s h t 0
  rw [neg_zero] at i
  linarith

/-- The Lagrangian map is odd: `pos s t (-x) = -pos s t x` for all real `t` and all `x ∈ ℝ²`. -/
lemma odd_pos (s : Start) (t : ℝ) (x : Plane) : pos s t (-x) = -pos s t x := by
  rw [pos,odd_field,odd_field,pos,neg_add]
  rfl

/-- The particle with label `0` stays at the origin: `particle s t = 0` for all real `t`. -/
lemma fixed (s : Start) (t : ℝ) : particle s t = 0 := by
  simp only [particle,pos,at_zero,Prod.mk_zero_zero,add_zero]

/-- The spatial part of the translation vector `offset s` is `0`, so `offset s` is the pure time
shift by `(offset s).1 = s.stamp 1 / 2`. -/
lemma axis (s : Start) : (offset s).2 = 0 := fixed s _

/-- The shifted central trajectory is the constant `0`: `trajectory s t = 0` for all real `t`. -/
lemma stationary (s : Start) (t : ℝ) : trajectory s t = 0 := by
  rw [trajectory,fixed,axis,sub_zero]

/-- The time shift maps the lifespan into the original time interval: if `0 ≤ t < lifespan s` then
`0 < t + (offset s).1 < S_*`, where `S_* = s.expiry`. -/
lemma time_b (i : t ∈ Ico 0 (lifespan s)) : t+(offset s).1 ∈ Ioo 0 s.expiry :=
  ⟨add_pos_of_nonneg_of_pos i.1 (offset_pos s),lt_sub_iff_add_lt.mp i.2⟩

/-- The Eulerian field of each piece `h` is odd in space at the times of the original solution: for
`0 < t < S_* = s.expiry` and all `x ∈ ℝ²`, `value s h (t, -x) = -value s h (t, x)`. -/
lemma odd_value (a : t ∈ Ioo 0 s.expiry) (h : Piece) (x : Plane) :
    value s h (t,-x) = -value s h (t,x) := by
  obtain ⟨p,rfl⟩ := (bij (s:=s) a).2 x
  rw [← odd_pos]
  have i : (t,p) ∈ cylinder s.expiry := a
  have j : (t,-p) ∈ cylinder s.expiry := a
  change value s h (chart s (t,-p)) = -value s h (chart s (t,p))
  rw [value_at i,value_at j,odd_field]

/-- Translating an Eulerian field by `offset s` only shifts the time:
`move (offset s) (value s h) (t, x) = value s h (t + (offset s).1, x)` for all real `t` and all
`x ∈ ℝ²`. -/
lemma offset_value (s : Start) (h : Piece) (t : ℝ) (x : Plane) :
    move (offset s) (value s h) (t,x) = value s h (t+(offset s).1,x) := by
  change value s h (t+(offset s).1,x+(offset s).2) = _
  rw [axis,add_zero]

/-- The shifted Eulerian field of each piece `h` is odd in space on the lifespan: for
`0 ≤ t < lifespan s` and all `x ∈ ℝ²`, the function `f = move (offset s) (value s h)` satisfies
`f (t, -x) = -f (t, x)`. For `h = v₁, v₂, temp` these are the velocity components and the
temperature of `flow s`. -/
lemma odd_move (a : t ∈ Ico 0 (lifespan s)) (h : Piece) (x : Plane) :
    move (offset s) (value s h) (t,-x) = -move (offset s) (value s h) (t,x) := by
  rw [offset_value,offset_value,odd_value (time_b a)]

/-- Blowup at the origin: for the temperature `H` of `flow s`, `-∂_{x₂}H(t, 0) → +∞` as `t`
increases to `lifespan s` (limit along all `t < lifespan s`, not only along a sequence). This is
`blows_up s` with the central trajectory replaced by `0`. -/
theorem fixed_blowup (s : Start) :
    Tendsto (fun t => -Slow.baseD Slow.ver (flow s).H (t,0)) (𝓝[<] (lifespan s)) atTop := by
  simpa only [stationary] using blows_up s

/-- The shifted solution `flow s` is a singular solution in the sense of `Limit.Singular`, on the
strip `-(offset s).1 < t < lifespan s`, with `(offset s).1 > 0` and `lifespan s > 0`: its four
fields `(U, V, H, P)` are `C^∞` on the strip; for `0 ≤ t < lifespan s` all space-time derivatives
of `U`, `V`, `H` are square integrable over the plane at the time `t` and the unforced inviscid
Boussinesq equations hold at every `(t, x)`; the quantity `-∂_{x₂}H(t, 0)` tends to `+∞` along
the times `t = events s n`, which lie in `(0, lifespan s)`, are strictly increasing and converge
to `lifespan s`; and no function agreeing with `H` at all points with `0 < t < lifespan s` is
`C¹` at `(lifespan s, 0)`. -/
theorem fixed_singular (s : Start) : Limit.Singular (flow s) (offset s).1 (lifespan s) := by
  refine ⟨offset_pos s,lifespan_pos s,translate_c s _,fun _ a => translated s _ (offset_pos s) a,
    ⟨events s,event_chain s,event_window s,event_end s,?_⟩,?_⟩
  · simpa only [Limit.Fields.vertical,stationary] using divergent s
  intro θ b
  exact local_obstruction s θ (Eventually.of_forall fun z h => b _ h z.2)

end Atlas

/-- Finite-time blowup on the whole plane, without hypotheses: `Limit.PlaneBlowup` holds, that is
there are fields `w = (U, V, H, P)` and reals `a`, `T` with `Limit.Singular w a T`. The witness is
`flow s` for an arbitrary `s : Start`, which exists by `Start.exists`. -/
theorem _root_.BoussinesqWholePlane.Limit.plane_blowup : Limit.PlaneBlowup := by
  obtain ⟨s⟩ := Start.exists
  exact ⟨_,_,_,Atlas.fixed_singular s⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece Parity
variable {T : ℝ} {s : Start} {t : ℝ}
namespace Atlas

/-- The `L²` representative of the piece `h` in label coordinates: the continuous path
`[0, S_*] → L²(ℝ²)`, `S_* = s.expiry`, given by the first entry of the terminal record
`terminal s h 0`. Its value at the time `t` is the class of `x ↦ allTime s h x t`, see
`field_ae`. -/
def squarePath (s : Start) (h : Piece) := toH (terminal s h 0)
/-- The bounded continuous representative of the piece `h` in label coordinates: the continuous path
from `[0, S_*]` to the bounded continuous functions on `ℝ²` (sup norm) given by the second entry
of the terminal record `terminal s h 0`. Its value at the time `t` and the point `x` is
`allTime s h x t`. -/
def boundedPath (s : Start) (h : Piece) := toC (terminal s h 0)
/-- The uniform bound for the piece `h`: `‖boundedPath s h‖ + ‖squarePath s h‖²`, the sup over
`[0, S_*]` of the sup norm plus the square of the sup over `[0, S_*]` of the `L²` norm. It bounds
both the sup norm and the squared `L²` norm of the shifted Eulerian field, see `bounded_move`. -/
def budget (s : Start) (h : Piece) :=
  ‖boundedPath s h‖ + ‖squarePath s h‖^2

/-- Uniform bound in label coordinates: `|field s h (t, x)| ≤ ‖boundedPath s h‖` for all real `t`
and all `x ∈ ℝ²`. -/
lemma field_uniform (s : Start) (h : Piece) (t : ℝ) (x : Plane) :
    ‖field s h (t,x)‖ ≤ ‖boundedPath s h‖ := by
  let r := clampTime s.duration t
  have e : boundedPath s h r x = field s h (t,x) := by
    have q := (terminal_view s h).bounded 0 r x
    rw [zero_add] at q
    exact q
  rw [← e]
  exact ((boundedPath s h r).norm_coe_le_norm x).trans ((boundedPath s h).norm_coe_le_norm r)

/-- For every real `t`, the element of `L²(ℝ²)` which is the value of `squarePath s h` at the time
`t` clamped to `[0, S_*]` is represented by `x ↦ field s h (t, x)`: the two agree Lebesgue almost
everywhere. -/
lemma field_ae (s : Start) (h : Piece) (t : ℝ) :
    ⇑(squarePath s h (clampTime s.duration t)) =ᵐ[volume] fun x => field s h (t,x) := by
  have i := (terminal_view s h).square (clampTime s.duration t) 0
  simp only [zero_add] at i
  exact i

/-- The Lagrangian map preserves Lebesgue measure: for `0 < t < S_* = s.expiry` and every function
`g : ℝ² → ℝ`, `∫ g(x) dx = ∫ g(pos s t x) dx` (Bochner integrals; no integrability is assumed).
This is the change of variables for the bijection `pos s t`, whose Jacobian determinant is `1`. -/
lemma change_integral (a : t ∈ Ioo 0 s.expiry) (g : Plane → ℝ) :
    (∫ x, g x) = ∫ x, g (pos s t x) := by
  have i := integral_image_eq_integral_abs_det_fderiv_smul
    (f:=pos s t) (f':=fun p => linear (J s (t,p))) volume
    MeasurableSet.univ (fun p _ => (pos_d a p).hasFDerivWithinAt) (bij a).1.injOn g
  rw [Set.image_univ,(bij a).2.range_eq,setIntegral_univ,setIntegral_univ] at i
  simpa only [jacobian a,abs_one,one_smul] using i

/-- The Eulerian field at the position of a particle is the field in label coordinates: for
`0 < t < S_*` and every label `p`, `value s h (t, pos s t p) = field s h (t, p)`. -/
lemma value_pos (a : t ∈ Ioo 0 s.expiry) (h : Piece) (p : Plane) :
    value s h (t,pos s t p) = field s h (t,p) := value_at (z:=(t,p)) a h

/-- The spatial `L²` norm of the Eulerian field of the piece `h`: for `0 < t < S_* = s.expiry`,
`∫ value s h (t, x)² dx` equals the square of the `L²` norm of `squarePath s h` at the time `t`
(clamped to `[0, S_*]`, which does not change `t`). -/
lemma value_norm (a : t ∈ Ioo 0 s.expiry) (h : Piece) :
    (∫ x : Plane, (value s h (t,x))^2) = ‖squarePath s h (clampTime s.duration t)‖^2 := by
  rw [change_integral a]
  simp only [value_pos a]
  exact (scalar_components (field_ae s h t)).2.symm

/-- Uniform bound for the Eulerian field of the piece `h`: for `0 < t < S_* = s.expiry` and all
`x ∈ ℝ²`, `|value s h (t, x)| ≤ ‖boundedPath s h‖`. -/
lemma value_bound (a : t ∈ Ioo 0 s.expiry) (h : Piece) (x : Plane) :
    ‖value s h (t,x)‖ ≤ ‖boundedPath s h‖ := by
  obtain ⟨p,rfl⟩ := (bij (s:=s) a).2 x
  rw [value_pos a]
  exact field_uniform s h t p

/-- Uniform bounds on the lifespan: for `0 ≤ t < lifespan s` the shifted Eulerian field
`f = move (offset s) (value s h)` of the piece `h` satisfies `∫ f(t, x)² dx ≤ budget s h` and
`|f(t, x)| ≤ budget s h` for all `x ∈ ℝ²`. The bound does not depend on `t`. -/
lemma bounded_move (a : t ∈ Ico 0 (lifespan s)) (h : Piece) :
    (∫ x : Plane, (move (offset s) (value s h) (t,x))^2) ≤ budget s h ∧
    ∀ x : Plane, ‖move (offset s) (value s h) (t,x)‖ ≤ budget s h := by
  simp only [offset_value]
  constructor
  · rw [value_norm (time_b a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((squarePath s h).norm_coe_le_norm _) 2).trans
      (le_add_of_nonneg_left (norm_nonneg (boundedPath s h)))
  intro x
  exact (value_bound (time_b a) h x).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- A bound for the displacement of the particles: the maximum of `‖boundedPath s d₁‖` and
`‖boundedPath s d₂‖`, the sup norms over `[0, S_*] × ℝ²` of the two components of the limiting
displacement in label coordinates. -/
def width (s : Start) := max ‖boundedPath s d₁‖ ‖boundedPath s d₂‖

/-- The norm of the position exceeds that of the label by at most `width s`:
`‖pos s t p‖ ≤ ‖p‖ + width s` for all real `t` and all `p ∈ ℝ²` (sup norm on `ℝ²`). -/
lemma displacement (s : Start) (t : ℝ) (p : Plane) : ‖pos s t p‖ ≤ ‖p‖ + width s :=
  (norm_add_le _ _).trans (add_le_add_right (by
    rw [Prod.norm_def]
    exact max_le_max (field_uniform s d₁ t p) (field_uniform s d₂ t p)) _)

/-- The temperature stays in a fixed ball: for `0 ≤ t < lifespan s` and `‖x‖ > 1 + width s` (sup
norm on `ℝ²`), the temperature `H` of `flow s` satisfies `H(t, x) = 0`. The point `x` is the
position of a label of norm greater than `1`, where the temperature vanishes by `temp_outside`. -/
lemma confinement (a : t ∈ Ico 0 (lifespan s)) (x : Plane) (h : 1+width s < ‖x‖) :
    (flow s).H (t,x) = 0 := by
  let u := t+(offset s).1
  have i : u ∈ Ioo 0 s.expiry := time_b a
  obtain ⟨p,rfl⟩ := (bij (s:=s) i).2 x
  have k : 1 < ‖p‖ := by linarith [displacement s u p]
  change move (offset s) (value s temp) (t,pos s u p) = 0
  rw [offset_value,value_pos i]
  change allTime s temp p (clampTime s.duration u) = 0
  rw [temp_outside s k]
  rfl

/-- If the `n`-th space-time derivative of `f` is square integrable over the plane at the time `t`
in the recursive sense `Limit.finiteAt t f n`, then `x ↦ ‖iteratedFDeriv ℝ n f (t, x)‖²` is Lebesgue
integrable on `ℝ²`. Here `f` is any function on space-time with values in a real normed space.
The proof is an induction on `n` whose step is Mathlib's `norm_iteratedFDeriv_fderiv`. -/
lemma energy_iterated {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ST → F}
    {n : ℕ} (a : Limit.finiteAt t f n) :
    Integrable (fun x : Plane => ‖iteratedFDeriv ℝ n f (t,x)‖^2) volume := by
  induction n generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using
      (show Integrable (fun x : Plane => ‖f (t,x)‖^2) volume from a)
  | succ n ih =>
    simp only [← norm_iteratedFDeriv_fderiv]
    exact ih a

end Atlas

end
end BoussinesqWholePlane.Fiber
