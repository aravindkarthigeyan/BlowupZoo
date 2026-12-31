/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.System

/-!
# From a cascade of smooth stages to a singular whole-plane solution

This module states what a singular solution of the unforced inviscid 2D Boussinesq system on the
whole plane is (`Singular`, `PlaneBlowup`) and proves a conditional limit theorem: if a sequence
of smooth stages meets the compact convergence and energy bounds and the lower bounds on the
vertical temperature derivative at the origin collected in `Cascade`, then its pointwise limit
`Fields.limit w` is an actual smooth finite-energy solution on the plane with no C¹ continuation
of the temperature at the origin at the terminal time.

The production of such a sequence is a separate analytic problem; nothing in this module
constructs one. The unconditional statement `Limit.plane_blowup` is proved in
`BoussinesqWholePlane.Proof.Fixed` by verifying `Singular` directly for the constructed flow.

Conventions (from `BoussinesqWholePlane.Proof.System`): space-time points are `(t,x)` with
`t : ℝ` and `x : Pt = ℝ × ℝ`; `Fields` is a quadruple `(U,V,H,P)` of horizontal velocity,
vertical velocity, temperature and pressure; `slab a T` is the open strip `-a < t < T`;
`w.vertical t = -∂_{x₂}H(t,0)` is minus the vertical temperature derivative at the origin.

## Main definitions

* `Singular w a T`: `w` is a smooth finite-energy solution on `[0,T)` whose vertical temperature
  derivative at the origin satisfies `-∂_{x₂}H(r j,0) → +∞` along some times `r j → T` and whose
  temperature has no C¹ continuation at `(T,0)`.
* `PlaneBlowup`: some fields and times satisfy `Singular`.
* `Cascade a T w r g`: the hypotheses on a sequence of stages `w n` under which the limit is
  singular.

## Main results

* `Cascade.divergence`: the limit satisfies `-∂_{x₂}H(r j,0) → +∞`.
* `Cascade.no_continuation`: no function agreeing with the limit temperature on `0 < t < T` is
  C¹ at `(T,0)`.
* `Cascade.singular`, `Cascade.implies_plane_blowup`: the limit is `Singular`, hence
  `PlaneBlowup` holds.
-/
namespace BoussinesqWholePlane.Limit
open BoussinesqWholePlane.Slow Set Filter Topology ContDiff MeasureTheory
noncomputable section

/-- `Singular w a T` says that the fields `w = (U,V,H,P)` form a singular solution of the unforced
inviscid Boussinesq system on the whole plane with blowup time `T`. Precisely: `0 < a`, `0 < T`;
`U,V,H,P` are `C^∞` on the open strip `-a < t < T` of space-time; for every `t ∈ [0,T)` and every
`k` the `k`-th space-time Fréchet derivatives of `U`, `V` and `H` are square integrable over the
plane at time `t` (`w.energy t`), and at every point `(t,x)` the equations
`D_t U + ∂_{x₁}P = 0`, `D_t V + ∂_{x₂}P = H`, `D_t H = 0`, `∂_{x₁}U + ∂_{x₂}V = 0` hold with
`D_t = ∂_t + U∂_{x₁} + V∂_{x₂}` (`w.solvesAt`, which contains no forcing term); there is a strictly
increasing sequence of times `r j ∈ (0,T)` with `r j → T` along which
`w.vertical (r j) = -∂_{x₂}H(r j,0) → +∞`; and no function `θ` on space-time that agrees with `H`
at all points with `0 < t < T` is `C¹` at the point `(T,0)`. -/
def Singular (w : Fields) (a T : ℝ) : Prop :=
  0 < a ∧ 0 < T ∧ w.smooth (slab a T) ∧
  (∀ t ∈ Ico 0 T, w.energy t ∧ ∀ x : Pt, w.solvesAt (t,x)) ∧
  (∃ r : ℕ → ℝ, StrictMono r ∧ (∀ j, r j ∈ Ioo 0 T) ∧ Tendsto r atTop (𝓝 T) ∧
    Tendsto (fun j => w.vertical (r j)) atTop atTop) ∧
  ∀ θ : Field, (∀ t ∈ Ioo 0 T, ∀ x : Pt, θ (t,x) = w.H (t,x)) →
    ¬ContDiffAt ℝ 1 θ (T,0)

/-- Finite-time blowup on the whole plane: there exist fields `w = (U,V,H,P)` and reals `a`, `T`
with `Singular w a T`, i.e. a smooth finite-energy solution of the unforced inviscid Boussinesq
system on `[0,T)` whose vertical temperature derivative at the origin satisfies
`-∂_{x₂}H(r j,0) → +∞` along some times `r j → T` and whose temperature admits no `C¹`
continuation at `(T,0)`. This is the statement proved unconditionally as `Limit.plane_blowup` in
`BoussinesqWholePlane.Proof.Fixed`. -/
def PlaneBlowup : Prop := ∃ (w : Fields) (a T : ℝ), Singular w a T

/-- `Cascade a T w r g` packages the hypotheses on a sequence of stages `w n = (U_n,V_n,H_n,P_n)`,
a sequence of times `r` and a sequence of lower bounds `g` from which `Cascade.singular` deduces
that the pointwise limit `Fields.limit w` is `Singular` on the strip `-a < t < T`. With
`(w n).vertical t = -∂_{x₂}H_n(t,0)`, stage `j` has vertical temperature derivative at least
`g j` at the origin at time `r j`, and all later stages change that value by a summable amount.
No limit field occurs in these conditions. No single stage is required to solve the equations
on all of `[0,T) × ℝ²`: `fluid` only asks that at each point `(t,x)` all sufficiently late stages
do. This is intended to allow smooth stages that are extended by smooth cutoffs after their own
construction intervals. -/
structure Cascade (a T : ℝ) (w : ℕ → Fields) (r g : ℕ → ℝ) : Prop where
  /-- The strip `-a < t < T` extends to negative times: `0 < a`. -/
  left : 0 < a
  /-- The terminal time is positive: `0 < T`. -/
  time : 0 < T
  /-- Compact convergence on the open strip `slab a T = {-a < t < T}`: each of the four component
  sequences `U_n`, `V_n`, `H_n`, `P_n` consists of functions `C^∞` on the strip, and for every
  order `k` their `k`-th Fréchet derivatives are uniformly Cauchy on compact subsets of it. -/
  compact : StageBounds (slab a T) w
  /-- For every time `t ∈ [0,T)` and every point `x` of the plane, all but finitely many stages
  satisfy the unforced Boussinesq equations (`Fields.solvesAt`) at `(t,x)`; the threshold may
  depend on `(t,x)`. -/
  fluid : ∀ t ∈ Ico 0 T, ∀ x : Pt, ∀ᶠ n in atTop, (w n).solvesAt (t,x)
  /-- Uniform energy bounds: for every `t ∈ [0,T)` and every order `k` there is a finite constant
  that eventually in `n` bounds the integral over the plane of the squared norm of the `k`-th
  space-time Fréchet derivative at time `t` of each of `U_n`, `V_n` and `H_n` (the constant may
  depend on `t`, `k` and the component). -/
  energy : ∀ t ∈ Ico 0 T, ∀ k, uniformAt t (fun n => (w n).U) k ∧
    uniformAt t (fun n => (w n).V) k ∧ uniformAt t (fun n => (w n).H) k
  /-- The observation times `r j` are strictly increasing in `j`. -/
  increasing : StrictMono r
  /-- Every observation time lies strictly inside the lifespan: `0 < r j < T`. -/
  window : ∀ j, r j ∈ Ioo 0 T
  /-- The observation times converge to the terminal time: `r j → T`. -/
  tend : Tendsto r atTop (𝓝 T)
  /-- The lower bounds diverge: `g j → +∞`. -/
  growth : Tendsto g atTop atTop
  /-- Stage `j` has vertical temperature derivative at least `g j` at the origin at time `r j`:
  `g j ≤ -∂_{x₂}H_j(r j,0)`. -/
  peak : ∀ j, g j ≤ (w j).vertical (r j)
  /-- Later stages barely change earlier peaks: for `j ≤ i`, passing from stage `i` to stage `i+1`
  changes `-∂_{x₂}H(r j,0)` by at most `(1/2)^(i+1)` in absolute value. -/
  early : ∀ j i, j ≤ i →
    |(w (i+1)).vertical (r j) - (w i).vertical (r j)| ≤ (1/2:ℝ)^(i+1)

namespace Cascade
variable {a T : ℝ} {w : ℕ → Fields} {r g : ℕ → ℝ} (c : Cascade a T w r g)
include c

/-- For a cascade, every space-time point `(t,x)` with `t ∈ [0,T)` lies in the open strip
`slab a T = {-a < t < T}`; this uses only `0 < a`. -/
theorem strip {t : ℝ} (ht : t ∈ Ico 0 T) (x : Pt) : (t,x) ∈ slab a T :=
  ⟨by change -a < t; linarith [c.left,ht.1],ht.2⟩

/-- For a cascade and `j ≤ n`, stage `n` keeps the peak of stage `j` up to a geometric loss:
`g j - (1/2)^j + (1/2)^n ≤ -∂_{x₂}H_n(r j,0)`. Proved by induction on `n` from `peak` and `early`;
in particular every stage `n ≥ j` has `-∂_{x₂}H_n(r j,0) ≥ g j - 1`. -/
theorem persist (j n : ℕ) (hn : j ≤ n) :
    g j - (1/2:ℝ)^j + (1/2:ℝ)^n ≤ (w n).vertical (r j) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using c.peak j
  | succ n hn ih =>
    have e := (abs_le.mp (c.early j n hn)).1
    rw [pow_succ] at e ⊢
    linarith

/-- For a cascade, the limit fields `Fields.limit w` have vertical temperature derivative at the
origin diverging along the observation times: `-∂_{x₂}H(r j,0) → +∞` as `j → ∞`, where `H` is
the pointwise limit of the stage temperatures. Indeed `-∂_{x₂}H(r j,0) ≥ g j - 1` by `persist`
and convergence of first derivatives on the strip. -/
theorem divergence : Tendsto (fun j => (Fields.limit w).vertical (r j)) atTop atTop := by
  have h (j : ℕ) : g j - 1 ≤ (Fields.limit w).vertical (r j) := by
    have p := c.compact.h.column (slab_open a T) ver
      (c.strip (Ioo_subset_Ico_self (c.window j)) 0)
    apply ge_of_tendsto p.neg
    filter_upwards [eventually_ge_atTop j] with n hn
    change g j - 1 ≤ (w n).vertical (r j)
    linarith [c.persist j n hn,pow_le_one₀ (n:=j)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),show (0:ℝ) ≤ (1/2)^n by positivity]
  apply tendsto_atTop_mono h
  rw [tendsto_atTop]
  intro b
  filter_upwards [c.growth.eventually_ge_atTop (b+1)] with j hj
  linarith

/-- For a cascade, the limit temperature has no `C¹` continuation through the terminal time at the
origin: if `θ` is any function on space-time that equals the temperature of `Fields.limit w` at
all points `(t,x)` with `0 < t < T`, then `θ` is not `C¹` at `(T,0)`. Otherwise `∂_{x₂}θ` would be
continuous at `(T,0)`, contradicting `divergence` along `(r j,0) → (T,0)`. -/
theorem no_continuation (θ : Field)
    (eq : ∀ t ∈ Ioo 0 T, ∀ x : Pt, θ (t,x) = (Fields.limit w).H (t,x)) :
    ¬ContDiffAt ℝ 1 θ (T,0) := by
  intro s
  have k := s.continuousAt_fderiv (by norm_num)
  have p : Tendsto (fun j => (r j,(0:Pt))) atTop (𝓝 (T,0)) :=
    c.tend.prodMk_nhds tendsto_const_nhds
  have d : Tendsto (fun j => -baseD ver θ (r j,0)) atTop (𝓝 (-baseD ver θ (T,0))) :=
    (((ContinuousLinearMap.apply ℝ ℝ (ver.dt,ver.dx)).continuous.tendsto _).comp
      (k.tendsto.comp p)).neg
  apply not_tendsto_nhds_of_tendsto_atTop c.divergence (-baseD ver θ (T,0))
  apply d.congr'
  refine Eventually.of_forall fun j => ?_
  have h : θ =ᶠ[𝓝 (r j,(0:Pt))] (Fields.limit w).H := by
    have a : ContinuousAt (fun z : SpaceTime => z.1) (r j,0) := continuous_fst.continuousAt
    filter_upwards [a.eventually (Ioo_mem_nhds (c.window j).1 (c.window j).2)] with z hz
    exact eq z.1 hz z.2
  unfold Fields.vertical baseD
  change -(fderiv ℝ θ (r j,0)) (ver.dt,ver.dx) = _
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- For a cascade `Cascade a T w r g`, the pointwise limit `Fields.limit w` of the stages is a
singular solution in the sense of `Singular (Fields.limit w) a T`: it is smooth on the strip
`-a < t < T`, has square-integrable derivatives of all orders and solves the unforced Boussinesq
equations at every time in `[0,T)`, its vertical temperature derivative at the origin diverges
along `r j → T`, and its temperature has no `C¹` continuation at `(T,0)`. -/
theorem singular : Singular (Fields.limit w) a T := by
  refine ⟨c.left,c.time,c.compact.limit_smooth (slab_open a T),?_,
    ⟨r,c.increasing,c.window,c.tend,c.divergence⟩,c.no_continuation⟩
  intro t ht
  refine ⟨?_,fun x => c.compact.equations (slab_open a T) (c.strip ht x) (c.fluid t ht x)⟩
  intro k
  obtain ⟨u,v,h⟩ := c.energy t ht k
  exact ⟨c.compact.u.energy (slab_open a T) (c.strip ht) k u,
    c.compact.v.energy (slab_open a T) (c.strip ht) k v,
    c.compact.h.energy (slab_open a T) (c.strip ht) k h⟩

/-- The existence of any cascade `Cascade a T w r g` implies `PlaneBlowup`, witnessed by the limit
fields `Fields.limit w` and the same `a`, `T`. -/
theorem implies_plane_blowup : PlaneBlowup := ⟨Fields.limit w,a,T,c.singular⟩

end Cascade
end
end BoussinesqWholePlane.Limit
