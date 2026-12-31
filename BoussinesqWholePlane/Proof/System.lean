/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Fatou

/-!
# The unforced Boussinesq system on a space-time strip and its passage to the limit

This module states the physical, unforced, inviscid 2D Boussinesq equations for a quadruple of
scalar fields `(U,V,H,P)` (velocity components, temperature, pressure) on space-time
`SpaceTime = ℝ × (ℝ × ℝ)`, with points written `(t,(x₁,x₂))`, and shows that the equations and
the smoothness survive a limit of a sequence of such quadruples. The hypotheses on the sequence
are that every term is `C^∞` on an open set `s` and that, for every order, the iterated Fréchet
derivatives are uniformly Cauchy on compact subsets of `s` (`jets`). The limit is the pointwise
limit `lim`. No limit field appears in the hypotheses.

The definitions `slab`, `Fields`, `Fields.smooth`, `Fields.solvesAt`, `Fields.energy` and
`Fields.vertical` are the vocabulary in which `Singular` (`Proof/Limit.lean`) states the blowup
theorem. The limit results are used in `Proof/Limit.lean` by `Cascade.divergence` and
`Cascade.singular`, which apply them on the strip `slab a T` to a sequence of stages.

## Main definitions

* `slab a T`: the open strip `-a < t < T` of space-time.
* `Fields`: a quadruple `(U,V,H,P)` of real functions on space-time.
* `Fields.smooth`, `Fields.solvesAt`, `Fields.energy`, `Fields.vertical`, `Fields.limit`:
  smoothness on a set, the equations at a point, square integrability of all derivatives on a
  time slice, the quantity `-∂_{x₂} H (t,0)`, and the componentwise pointwise limit.
* `CompactControl s f`: a sequence of scalar fields smooth on `s` all of whose derivatives are
  uniformly Cauchy on compact subsets of `s`.
* `StageBounds s w`: `CompactControl` for each of the four components of a sequence of `Fields`.

## Main results

* `CompactControl.smooth`, `CompactControl.value`, `CompactControl.column`,
  `CompactControl.convect`, `CompactControl.energy`: the limit is smooth on `s`, and values,
  first derivatives, material derivatives and slice energy bounds pass to the limit.
* `StageBounds.limit_smooth`, `StageBounds.equations`: the limit quadruple is smooth on `s` and
  solves the equations at each point of `s` where the stages eventually solve them.
-/
namespace BoussinesqWholePlane.Limit
open BoussinesqWholePlane.Slow Set Filter Topology ContDiff MeasureTheory
noncomputable section

/-- The open space-time strip `{(t,x) | -a < t < T}`: all positions `x` of the plane, times
strictly between `-a` and `T`. -/
def slab (a T : ℝ) : Set SpaceTime := {z | -a < z.1 ∧ z.1 < T}

/-- For all real `a`, `T` the strip `slab a T` is an open subset of space-time. -/
theorem slab_open (a T : ℝ) : IsOpen (slab a T) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

/-- A quadruple of real-valued functions on space-time `ℝ × (ℝ × ℝ)`, with points written
`(t,(x₁,x₂))`: the unknowns of the 2D Boussinesq system. Nothing is assumed about regularity or
about the equations; see `Fields.smooth` and `Fields.solvesAt`. -/
structure Fields where
  /-- The horizontal (`x₁`) component of the velocity. -/
  U : Field
  /-- The vertical (`x₂`) component of the velocity. -/
  V : Field
  /-- The temperature (buoyancy), which forces the vertical velocity with a plus sign. -/
  H : Field
  /-- The pressure. -/
  P : Field

namespace Fields

/-- `w.smooth s` says that each of the four fields `U`, `V`, `H`, `P` of `w` is `C^∞` on the set
`s` of space-time, in the sense of `ContDiffOn` (derivatives within `s`). -/
def smooth (w : Fields) (s : Set SpaceTime) :=
  ContDiffOn ℝ ∞ w.U s ∧ ContDiffOn ℝ ∞ w.V s ∧
  ContDiffOn ℝ ∞ w.H s ∧ ContDiffOn ℝ ∞ w.P s

/-- `w.solvesAt z` says that the unforced inviscid Boussinesq equations hold at the space-time
point `z`. With `D_t f = ∂_t f + U ∂_{x₁} f + V ∂_{x₂} f` (`material`), these are the four
identities `D_t U + ∂_{x₁} P = 0`, `D_t V + ∂_{x₂} P = H`, `D_t H = 0` and
`∂_{x₁} U + ∂_{x₂} V = 0`. The partial derivatives are components of the Fréchet derivative
`fderiv` at `z` (`baseD`), which is `0` by convention where a field is not differentiable, so
the statement has its intended meaning only where the fields are differentiable. There is no
forcing term and no viscosity or diffusion. -/
def solvesAt (w : Fields) (z : SpaceTime) :=
  material w.U w.V w.U z + baseD hor w.P z = 0 ∧
  material w.U w.V w.V z + baseD ver w.P z = w.H z ∧
  material w.U w.V w.H z = 0 ∧
  baseD hor w.U z + baseD ver w.V z = 0

/-- `w.energy t` says that on the time slice `t`, for every order `k`, the `k`-th iterated
space-time Fréchet derivative of each of `U`, `V`, `H` (time derivatives included, operator
norm) is square integrable over the plane: `x ↦ ‖D^k f (t,x)‖²` is Lebesgue integrable
(`finiteAt`). The case `k = 0` is finiteness of the kinetic energy and of the `L²` norm of the
temperature. Nothing is required of the pressure. -/
def energy (w : Fields) (t : ℝ) :=
  ∀ k, finiteAt t w.U k ∧ finiteAt t w.V k ∧ finiteAt t w.H k

/-- `w.vertical t` is `-∂_{x₂} H (t,0)`, minus the vertical derivative of the temperature at the
origin of the plane at time `t` (`∂_{x₂}` is the Fréchet derivative applied to `(0,(0,1))`).
Divergence of this quantity to `+∞` along a sequence of times increasing to `T` is one of the
clauses of `Singular` in `Proof/Limit.lean`. -/
def vertical (w : Fields) (t : ℝ) := -baseD ver w.H (t,0)

/-- The componentwise pointwise limit of a sequence of quadruples: each field of `limit w` at a
point `z` is `lim` of the corresponding fields of `w i` at `z`, that is the limit as `i → ∞`
when it exists and an arbitrary real number otherwise. -/
def limit (w : ℕ → Fields) : Fields :=
  ⟨lim (fun i => (w i).U),lim (fun i => (w i).V),
   lim (fun i => (w i).H),lim (fun i => (w i).P)⟩

end Fields

/-- `CompactControl s f` packages two hypotheses on a sequence `f i` of real functions on
space-time and a set `s`: every `f i` is `C^∞` on `s`, and the derivatives of every order form
uniformly Cauchy sequences on compact subsets of `s`. When `s` is open these give convergence of
`f i` and of its first derivatives to those of the smooth pointwise limit `lim f`
(`CompactControl.smooth`, `value`, `column`). -/
structure CompactControl (s : Set SpaceTime) (f : ℕ → Field) : Prop where
  /-- Every term `f i` of the sequence is `C^∞` on `s`. -/
  stage : ∀ i, ContDiffOn ℝ ∞ (f i) s
  /-- For every `n ≥ 0` the sequence of `n`-th iterated Fréchet derivatives of `f i` (full
  `fderiv` on space-time, operator norm; `n = 0` is `f i` itself) is uniformly Cauchy on every
  compact subset of `s`. -/
  estimate : ∀ n, jets s f n

namespace CompactControl
variable {s : Set SpaceTime} {f : ℕ → Field} (c : CompactControl s f) (hs : IsOpen s)
include c hs

/-- If `s` is open and `f` satisfies `CompactControl s f`, then the pointwise limit `lim f` is
`C^∞` on `s`. -/
theorem smooth : ContDiffOn ℝ ∞ (lim f) s := (smooth_limit hs c.stage c.estimate).1

/-- If `s` is open and `f` satisfies `CompactControl s f`, then at every point `x ∈ s` the
values `f i x` converge to `lim f x` as `i → ∞`. -/
theorem value {x : SpaceTime} (hx : x ∈ s) :
    Tendsto (fun i => f i x) atTop (𝓝 (lim f x)) :=
  (smooth_limit hs c.stage c.estimate).2.1.tendsto_at hx

/-- If `s` is open and `f` satisfies `CompactControl s f`, then for every constant direction `a`
(an `Axis`, e.g. `time`, `hor`, `ver`) and every `x ∈ s`, the derivatives `baseD a (f i) x` of
`f i` at `x` along `a` converge, as `i → ∞`, to the derivative of `lim f` at `x` along `a`. -/
theorem column (a : Axis) {x : SpaceTime} (hx : x ∈ s) :
    Tendsto (fun i => baseD a (f i) x) atTop (𝓝 (baseD a (lim f) x)) := by
  have e := (smooth_limit hs c.stage c.estimate).2.2.tendsto_at hx
  exact ((ContinuousLinearMap.apply ℝ ℝ (a.dt,a.dx)).continuous.tendsto _).comp e

/-- Material derivatives pass to the limit. If `s` is open and the three sequences `f`, `u`, `v`
all satisfy `CompactControl` on `s`, then at every `x ∈ s` the numbers
`∂_t f i + u i ∂_{x₁} f i + v i ∂_{x₂} f i` evaluated at `x` converge, as `i → ∞`, to the same
expression formed with `lim f`, `lim u`, `lim v`. -/
theorem convect {u v : ℕ → Field} (a : CompactControl s u) (b : CompactControl s v)
    {x : SpaceTime} (hx : x ∈ s) :
    Tendsto (fun i => material (u i) (v i) (f i) x) atTop
      (𝓝 (material (lim u) (lim v) (lim f) x)) :=
  ((c.column hs time hx).add ((a.value hs hx).mul (c.column hs hor hx))).add
    ((b.value hs hx).mul (c.column hs ver hx))

/-- Slice energy bounds pass to the limit. Let `s` be open, let `f` satisfy `CompactControl s f`
and suppose the whole time slice `{t} × ℝ²` lies in `s`. If for some finite constant the
integrals over the plane of `‖D^k (f i) (t,x)‖²` are eventually bounded by it (`uniformAt t f k`,
with `D^k` the `k`-th iterated space-time Fréchet derivative), then `‖D^k (lim f) (t,x)‖²` is
integrable over the plane (`finiteAt t (lim f) k`). -/
theorem energy {t : ℝ} (sl : ∀ x : Pt, (t,x) ∈ s) (k : ℕ)
    (b : uniformAt t f k) : finiteAt t (lim f) k :=
  energy_passage hs c.stage c.estimate (fun _ h => c.value hs h) sl k b

end CompactControl

/-- `StageBounds s w` says that each of the four component sequences of the sequence `w` of
quadruples satisfies `CompactControl` on `s`: all `(w i).U`, `(w i).V`, `(w i).H`, `(w i).P` are
smooth on `s` and their derivatives of every order are uniformly Cauchy on compact subsets of
`s`. It does not say that the `w i` solve any equation. -/
structure StageBounds (s : Set SpaceTime) (w : ℕ → Fields) : Prop where
  /-- `CompactControl` on `s` for the horizontal velocities `(w i).U`. -/
  u : CompactControl s fun i => (w i).U
  /-- `CompactControl` on `s` for the vertical velocities `(w i).V`. -/
  v : CompactControl s fun i => (w i).V
  /-- `CompactControl` on `s` for the temperatures `(w i).H`. -/
  h : CompactControl s fun i => (w i).H
  /-- `CompactControl` on `s` for the pressures `(w i).P`. -/
  p : CompactControl s fun i => (w i).P

namespace StageBounds
variable {s : Set SpaceTime} {w : ℕ → Fields} (b : StageBounds s w) (hs : IsOpen s)
include b hs

/-- If `s` is open and `w` satisfies `StageBounds s w`, then the four fields of the limit
quadruple `Fields.limit w` are `C^∞` on `s`. -/
theorem limit_smooth : (Fields.limit w).smooth s :=
  ⟨b.u.smooth hs,b.v.smooth hs,b.h.smooth hs,b.p.smooth hs⟩

/-- The Boussinesq equations pass to the limit. If `s` is open, `w` satisfies `StageBounds s w`,
`x ∈ s`, and `w n` solves the unforced equations at `x` for all sufficiently large `n`
(`solvesAt`), then the limit quadruple `Fields.limit w` solves them at `x`. -/
theorem equations {x : SpaceTime} (hx : x ∈ s)
    (eq : ∀ᶠ n in atTop, (w n).solvesAt x) : (Fields.limit w).solvesAt x := by
  refine ⟨?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((b.u.convect hs b.u b.v hx).add (b.p.column hs hor hx)) tendsto_const_nhds
      (eq.mono (fun _ z => z.1))
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((b.v.convect hs b.u b.v hx).add (b.p.column hs ver hx)) (b.h.value hs hx)
      (eq.mono (fun _ z => z.2.1))
  · exact tendsto_nhds_unique_of_eventuallyEq
      (b.h.convect hs b.u b.v hx) tendsto_const_nhds (eq.mono (fun _ z => z.2.2.1))
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((b.u.column hs hor hx).add (b.v.column hs ver hx)) tendsto_const_nhds
      (eq.mono (fun _ z => z.2.2.2))

end StageBounds
end
end BoussinesqWholePlane.Limit
