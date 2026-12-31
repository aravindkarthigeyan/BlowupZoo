/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Stored

/-!
# The time shift, the marked particle and the local obstruction

The construction produces a smooth solution `solution s` of the unforced inviscid Boussinesq
equations on the open time interval `0 < t < S_*`, where `S_* = s.expiry` is the limit of the
return times `τ_n = s.stamp n` (the starting times of the shear cycles of the stages
`s.run n`). This module moves the initial time into the interior of that
interval and follows the particle with label `0`, along which `-∂_{x₂} θ` is unbounded.

Points of space-time are written `(t,x)` with the time first and `x ∈ Plane = ℝ × ℝ`; `θ` is the
temperature field `H` of a `Fields` quadruple `(U,V,H,P)`, and `∂_{x₂}` is `Slow.baseD Slow.ver`.

## Main definitions

* `move`, `translate`: translation of a function, and of a quadruple of fields, by a space-time
  vector.
* `particle`: the position at time `t` of the particle with label `0`.
* `offset`: the shift `(a, x_*)` with `a = τ_1/2` and `x_*` the position of that particle at
  time `S_*`.
* `flow`, `lifespan`, `trajectory`, `events`: the shifted solution, its terminal time
  `T = S_* - a`, the shifted particle path (which ends at the origin at time `T`) and the shifted
  return times `τ_{n+1} - a`.
* `ParticleSingular`: the list of properties proved for these objects.

## Main results

* `translated`: a translate of `solution s` by `(a,q)` with `a > 0` solves the equations and has
  square integrable derivatives of all orders at every time of `[0, S_* - a)`.
* `divergent`: `-∂_{x₂} θ` tends to `+∞` along the shifted return times on the trajectory.
* `local_obstruction`: no function which is `C¹` at `(T,0)` agrees with `θ` at the points of a
  neighbourhood of `(T,0)` with time in `(0,T)`.
* `singular`, `particle_blowup`: the shifted solution satisfies `ParticleSingular`; existence of
  such a solution without hypotheses.

This formalizes the paragraphs "Time zero" (section 8) and "Why the solution cannot be
continued: locally" (section 10) of the library `README.md`; the page index of the proof companion
lists this module under "The singular solution" (page 4) and "The equations, confinement and the
initial slice" (page 71).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}
open Limit
variable {t : ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation of a function on space-time by the vector `p`: `move p f z = f (z + p)`. The
values lie in any real normed space `E`. -/
def move (p : ST) (f : ST → E) (z : ST) := f (z+p)

/-- Translation commutes with the Fréchet derivative: `D (move p f) = move p (D f)` as functions
on space-time, for every `f` and `p` (no differentiability is assumed, since both sides vanish
together where `f` is not differentiable). This is Mathlib's `fderiv_comp_add_right` stated for
`move`. -/
lemma move_diff (p : ST) (f : ST → E) :
    fderiv ℝ (move p f) = move p (fderiv ℝ f) :=
  funext fun _ => fderiv_comp_add_right _

/-- If `f` is `C^∞` on the cylinder `{(t,x) | 0 < t < S_*}` (`S_* = s.expiry`), then for every
space-time vector `p = (a,q)` the translate `move p f` is `C^∞` on the strip
`{(t,x) | -a < t < S_* - a}`. -/
lemma move_smooth (s : Start) (p : ST) {f : ST → E}
    (h : ContDiffOn ℝ ∞ f (cylinder s.expiry)) :
    ContDiffOn ℝ ∞ (move p f) (slab p.1 (s.expiry-p.1)) := by
  apply h.comp (contDiffOn_id.add contDiffOn_const)
  intro x a
  change x.1 + p.1 ∈ Ioo 0 s.expiry
  exact ⟨by linarith [a.1],lt_sub_iff_add_lt.mp a.2⟩

/-- Square integrability is invariant under translation: if the `n`-th space-time derivative of
`f` is square integrable over the plane at time `t + p.1` (`finiteAt`), then the `n`-th derivative
of `move p f` is square integrable over the plane at time `t`. -/
lemma move_energy (p : ST) {f : ST → E} (n : ℕ) (h : finiteAt (t+p.1) f n) :
    finiteAt t (move p f) n := by
  induction n generalizing E with
  | zero =>
    have i : Integrable (fun x : Plane => ‖f (t+p.1,x)‖^2) volume := h
    exact (measurePreserving_add_right volume p.2).integrable_comp_of_integrable i
  | succ n ih =>
    rw [finiteAt,move_diff]
    exact ih h

end

/-- The quadruple of fields `w` translated by the space-time vector `p`: each of the velocity
components, the temperature and the pressure is replaced by `z ↦ f (z + p)`. -/
def translate (w : Fields) (p : ST) : Fields :=
  ⟨move p w.U,move p w.V,move p w.H,move p w.P⟩

/-- Translation invariance of the equations: if `w` satisfies the unforced inviscid Boussinesq
equations at the point `z + p`, then `translate w p` satisfies them at `z`. -/
lemma move_eq (w : Fields) (p z : ST) (h : w.solvesAt (z+p)) :
    (translate w p).solvesAt z := by
  simp only [Fields.solvesAt,translate,Slow.material,Pi.add_apply,Pi.mul_apply,
    Slow.baseD,move_diff]
  exact h

/-- For every space-time vector `p = (a,q)` the translate by `p` of the constructed solution
`solution s` is `C^∞` (all four fields, pressure included) on the strip
`{(t,x) | -a < t < S_* - a}`, where `S_* = s.expiry`. -/
lemma translate_c (s : Start) (p : ST) :
    (translate (solution s) p).smooth (slab p.1 (s.expiry-p.1)) :=
  let q := smooth_solution s
  ⟨move_smooth s p q.1,move_smooth s p q.2.1,
    move_smooth s p q.2.2.1,move_smooth s p q.2.2.2⟩

/-- Let `p = (a,q)` with `a > 0` and let `t ∈ [0, S_* - a)`, `S_* = s.expiry`. Then the translate by
`p` of the constructed solution has square integrable space-time derivatives of all orders of
`U`, `V`, `H` on the time slice `t` (`Fields.energy`) and satisfies the unforced inviscid
Boussinesq equations at `(t,x)` for every `x` of the plane. -/
theorem translated (s : Start) (p : ST) (h : 0<p.1) (a : t ∈ Ico 0 (s.expiry-p.1)) :
    (translate (solution s) p).energy t ∧
    ∀ x, (translate (solution s) p).solvesAt (t,x) := by
  have k : t+p.1 ∈ Ioo 0 s.expiry := ⟨add_pos_of_nonneg_of_pos a.1 h,lt_sub_iff_add_lt.mp a.2⟩
  have e := all_energy (s:=s) k
  exact ⟨fun n => ⟨move_energy p n (e n).1,move_energy p n (e n).2.1,move_energy p n (e n).2.2⟩,
    fun x => move_eq _ _ _ (equations k)⟩

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}
open Limit
variable {t : ℝ}

/-- The position at time `t` of the particle with label `0`: the origin plus the displacement
`(field s d₁ (t,0), field s d₂ (t,0))`, that is `pos s t 0`. It is defined for every real `t`,
because `field` clamps the time to `[0, S_*]`, `S_* = s.expiry`. -/
def particle (s : Start) (t : ℝ) := pos s t 0

/-- For each scalar component `h : Piece` (of the displacement, velocity, acceleration, or the
advected scalar) the function `r ↦ field s h (r,0)` of time at the label `0` is continuous on all
of `ℝ`. -/
lemma field_path (s : Start) (h : Piece) : Continuous (fun r : ℝ => field s h (r,0)) :=
  (allTime s h 0).continuous.comp continuous_projIcc

/-- The path `t ↦ particle s t` of the particle with label `0` is continuous on all of `ℝ`. -/
lemma particle_c (s : Start) : Continuous (particle s) :=
  continuous_const.add ((field_path s d₁).prodMk (field_path s d₂))

/-- For `t ∈ (0, S_*)`, `S_* = s.expiry`, the path of the particle with label `0` is
differentiable at `t`, with derivative `speed s (t,0)`, the particle velocity
`(field s v₁, field s v₂)` at the label `0` and time `t`. -/
lemma particle_speed (a : t ∈ Ioo 0 s.expiry) :
    HasDerivAt (particle s) (speed s (t,0)) t := by
  have i := chart_d (s:=s) (z:=(t,0)) a
  have b : HasDerivAt (fun r : ℝ => (r,(0:Plane))) (1,(0:Plane)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have u := i.snd.comp_hasDerivAt t b
  have k : (lift (J s (t,0)) (speed s (t,0)) (1,0)).2 = speed s (t,0) := by simp [lift_on]
  change HasDerivAt (particle s) (lift (J s (t,0)) (speed s (t,0)) (1,0)).2 t at u
  rwa [k] at u

/-- At each return time `τ_{n+1} = s.stamp (n+1)` the constructed solution has
`-∂_{x₂} θ ≥ G_{n+1}/2 - 2` at the position of the particle with label `0`, where
`G_{n+1} = g_{n+1}²` is the square of the speed scale `g` of the shear cycle of the stage
`s.run (n+1)` (`Cycle.G`). -/
lemma peak_on_path (s : Start) (n : ℕ) :
    (s.run (n+1)).c.G/2-2 ≤
      -Slow.baseD Slow.ver (solution s).H (s.stamp (n+1),particle s (s.stamp (n+1))) := by
  obtain ⟨T,h,t⟩ := exists_between (s.interior (n+1))
  have u := s.stamp_pos n
  have k := vertical_at t (u.trans h) (show s.stamp (n+1) ∈ Ioo 0 T from ⟨u,h⟩)
  have j : clampTime (u.trans h) (s.stamp (n+1)) =
      (⟨s.stamp (n+1),(s.run (n+1)).c.start,h.le⟩ : Time T) :=
    clamp_eq _ ⟨_,u.le,h.le⟩
  rw [j] at k
  exact (peak t h.le).trans k.symm.le

/-- The space-time shift `(a, x_*)`: `a = τ_1/2` is half of the return time `s.stamp 1`, and `x_*`
is the position `particle s s.expiry` of the particle with label `0` at the limit time `S_*`. -/
def offset (s : Start) : ST := (s.stamp 1/2,particle s s.expiry)
/-- The terminal time `T = S_* - a` of the shifted solution, where `S_* = s.expiry` and
`a = τ_1/2` is the time component of `offset s`. -/
def lifespan (s : Start) := s.expiry-(offset s).1
/-- The shifted solution: the constructed solution `solution s` translated by `offset s`, so that
its value at `(t,x)` is the value of `solution s` at `(t + a, x + x_*)`. Its time `0` is the
interior time `a = τ_1/2` of the construction and its terminal time is `lifespan s`. -/
def flow (s : Start) := translate (solution s) (offset s)
/-- The path of the particle with label `0` in the shifted coordinates:
`trajectory s t = particle s (t + a) - x_*`, with `(a, x_*) = offset s`. -/
def trajectory (s : Start) (t : ℝ) := particle s (t+(offset s).1) - (offset s).2
/-- The return times in the shifted time variable: `events s n = τ_{n+1} - a`, with
`τ_{n+1} = s.stamp (n+1)` and `a = τ_1/2`. -/
def events (s : Start) (n : ℕ) := s.stamp (n+1)-(offset s).1

/-- The time shift `a = τ_1/2` is positive. -/
lemma offset_pos (s : Start) : 0 < (offset s).1 := half_pos (s.stamp_pos 0)
/-- The time shift `a = τ_1/2` is smaller than the first return time `τ_1 = s.stamp 1`. -/
lemma offset_lt (s : Start) : (offset s).1 < s.stamp 1 := half_lt_self (s.stamp_pos 0)
/-- The terminal time `lifespan s = S_* - a` of the shifted solution is positive. -/
lemma lifespan_pos (s : Start) : 0 < lifespan s := sub_pos.mpr ((offset_lt s).trans (s.interior 1))

/-- The shifted particle path `trajectory s` is continuous on all of `ℝ`. -/
lemma trajectory_c (s : Start) : Continuous (trajectory s) :=
  ((particle_c s).comp (continuous_id.add continuous_const)).sub continuous_const
/-- At the terminal time the shifted particle path is at the origin:
`trajectory s (lifespan s) = 0`. -/
lemma lands (s : Start) : trajectory s (lifespan s) = 0 := by
  rw [trajectory,lifespan,sub_add_cancel]
  exact sub_self _

/-- Every shifted return time `events s n = τ_{n+1} - a` lies in the open interval
`(0, lifespan s)`. -/
lemma event_window (s : Start) (n : ℕ) : events s n ∈ Ioo 0 (lifespan s) :=
  ⟨sub_pos.mpr ((offset_lt s).trans_le (s.rising.monotone (Nat.succ_le_succ (Nat.zero_le n)))),
    sub_lt_sub_right (s.interior (n+1)) _⟩
/-- The shifted return times `events s n` are strictly increasing in `n`. -/
lemma event_chain (s : Start) : StrictMono (events s) :=
  fun _ _ h => sub_lt_sub_right (s.rising (Nat.succ_lt_succ h)) _

/-- The shifted return times `events s n` converge to the terminal time `lifespan s` as
`n → ∞`. -/
lemma event_end (s : Start) : Tendsto (events s) atTop (𝓝 (lifespan s)) :=
  (s.limit.comp (tendsto_add_atTop_nat 1)).sub_const (offset s).1

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}
open Limit
variable {t : ℝ}

/-- For every real `t`, the point `(t, trajectory s t)` translated back by `offset s` is the image
`chart s (t + a, 0)` of the label `0` at time `t + a` under the particle map, `a = τ_1/2`. -/
lemma on_chart (s : Start) (t : ℝ) :
    (t,trajectory s t)+offset s = chart s (t+(offset s).1,0) :=
  Prod.ext rfl (sub_add_cancel _ _)

/-- The shifted particle path is an integral curve of the velocity of the shifted solution: for
`t ∈ [0, lifespan s)` it is differentiable at `t` (two-sided, also at `t = 0`) with derivative
`(U,V)(t, trajectory s t)`, where `U`, `V` are the velocity components of `flow s`. -/
lemma trajectory_eq (a : t ∈ Ico 0 (lifespan s)) :
    HasDerivAt (trajectory s)
      ((flow s).U (t,trajectory s t),(flow s).V (t,trajectory s t)) t := by
  have b : t+(offset s).1 ∈ Ioo 0 s.expiry :=
    ⟨add_pos_of_nonneg_of_pos a.1 (offset_pos s),lt_sub_iff_add_lt.mp a.2⟩
  have k : (t+(offset s).1,(0:Plane)) ∈ cylinder s.expiry := b
  have d : HasDerivAt (fun x => x+(offset s).1) 1 t := (hasDerivAt_id' t).add_const _
  have q := ((particle_speed (s:=s) b).scomp t d).sub_const (offset s).2
  rw [one_smul] at q
  change HasDerivAt (trajectory s)
    (value s v₁ ((t,trajectory s t)+offset s),value s v₂ ((t,trajectory s t)+offset s)) t
  rw [on_chart,value_at k,value_at k]
  exact q

/-- At the shifted return time `r_n = events s n`, the shifted solution `flow s` has
`-∂_{x₂} θ (r_n, trajectory s r_n) ≥ G_{n+1}/2 - 2`, where `G_{n+1} = g_{n+1}²` is the square of
the speed scale of the shear cycle of the stage `s.run (n+1)`. This is `peak_on_path` in the
shifted coordinates. -/
lemma high (s : Start) (n : ℕ) :
    (s.run (n+1)).c.G/2-2 ≤
      -Slow.baseD Slow.ver (flow s).H (events s n,trajectory s (events s n)) := by
  change _ ≤ -fderiv ℝ (move (offset s) (solution s).H) _ _
  rw [move_diff,move,on_chart,events,sub_add_cancel]
  exact peak_on_path s n

/-- Along the shifted return times `r_n = events s n`, the vertical temperature derivative of
`flow s` on the particle path diverges: `-∂_{x₂} θ (r_n, trajectory s r_n) → +∞` as `n → ∞`. -/
theorem divergent (s : Start) :
    Tendsto (fun n => -Slow.baseD Slow.ver (flow s).H (events s n,trajectory s (events s n)))
      atTop atTop :=
  tendsto_atTop_mono' _ (Eventually.of_forall (high s))
    (s.peak_growth.comp (tendsto_add_atTop_nat 1))

/-- The space-time points `(r_n, trajectory s r_n)`, `r_n = events s n`, converge to
`(lifespan s, 0)` as `n → ∞`. -/
lemma event_points (s : Start) :
    Tendsto (fun n => (events s n,trajectory s (events s n))) atTop (𝓝 (lifespan s,0)) := by
  have i := ((trajectory_c s).tendsto _).comp (event_end s)
  rw [lands] at i
  exact (event_end s).prodMk_nhds i

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}
open Limit
variable {t : ℝ}

/-- No `C¹` continuation through the singular point, even locally and from the past side only.
Let `T = lifespan s` and let `θ` be a real function on space-time which agrees with the
temperature of `flow s` at all points `z` of some neighbourhood of `(T,0)` whose time lies in
`(0,T)`. Then `θ` is not continuously differentiable at `(T,0)` (`ContDiffAt ℝ 1`), because
`-∂_{x₂} θ` is unbounded along the points `(r_n, trajectory s r_n)`, which converge to `(T,0)`. -/
theorem local_obstruction (s : Start) (θ : ST → ℝ)
    (eq : ∀ᶠ z in 𝓝 (lifespan s,(0:Plane)), z.1 ∈ Ioo 0 (lifespan s) → θ z = (flow s).H z) :
    ¬ContDiffAt ℝ 1 θ (lifespan s,0) := by
  intro smooth
  have k := smooth.continuousAt_fderiv (by norm_num)
  have d := (((ContinuousLinearMap.apply ℝ ℝ (Slow.ver.dt,Slow.ver.dx)).continuous.tendsto _).comp
    (k.tendsto.comp (event_points s))).neg
  apply not_tendsto_nhds_of_tendsto_atTop (divergent s) (-Slow.baseD Slow.ver θ (lifespan s,0))
  apply d.congr'
  filter_upwards [(event_points s).eventually eq.eventually_nhds] with n h
  let p : ST := (events s n,trajectory s (events s n))
  have a : θ =ᶠ[𝓝 p] (flow s).H := by
    have v : ∀ᶠ z in 𝓝 p, z.1 ∈ Ioo 0 (lifespan s) :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem (event_window s n))
    filter_upwards [h,v] with z i j
    exact i j
  change -(fderiv ℝ θ p) _ = -(fderiv ℝ (flow s).H p) _
  rw [a.fderiv_eq (𝕜:=ℝ)]

/-- `ParticleSingular w a T γ r` collects the following properties of a quadruple of fields `w`,
real numbers `a`, `T`, a path `γ : ℝ → Plane` and a sequence of times `r`:
`a > 0` and `T > 0`; `w` is `C^∞` on the strip `-a < t < T`; at every `t ∈ [0,T)` all space-time
derivatives of `U`, `V`, `H` are square integrable over the plane (`Fields.energy`) and the
unforced inviscid Boussinesq equations hold at every point of the plane; `γ` is continuous on
`ℝ`, `γ T = 0`, and `γ' (t) = (U,V)(t, γ t)` for `t ∈ [0,T)`; `r` is strictly increasing with
values in `(0,T)` and limit `T`; `-∂_{x₂} H (r n, γ (r n)) → +∞`; and no function which agrees
with `H` at the points with time in `(0,T)` of a neighbourhood of `(T,0)` is `C¹` at `(T,0)`. -/
def ParticleSingular (w : Fields) (a T : ℝ) (γ : ℝ → Plane) (r : ℕ → ℝ) : Prop :=
  0 < a ∧ 0 < T ∧ w.smooth (slab a T) ∧
  (∀ t ∈ Ico 0 T, w.energy t ∧ ∀ x, w.solvesAt (t,x)) ∧
  Continuous γ ∧ γ T = 0 ∧
  (∀ t ∈ Ico 0 T, HasDerivAt γ (w.U (t,γ t),w.V (t,γ t)) t) ∧
  StrictMono r ∧ (∀ n, r n ∈ Ioo 0 T) ∧ Tendsto r atTop (𝓝 T) ∧
  Tendsto (fun n => -Slow.baseD Slow.ver w.H (r n,γ (r n))) atTop atTop ∧
  ∀ θ : ST → ℝ, (∀ᶠ z in 𝓝 (T,(0:Plane)), z.1 ∈ Ioo 0 T → θ z = w.H z) →
    ¬ContDiffAt ℝ 1 θ (T,0)

/-- For every `s : Start`, the shifted solution `flow s` with time shift `a = τ_1/2`, terminal
time `lifespan s`, particle path `trajectory s` and times `events s` satisfies all clauses of
`ParticleSingular`. -/
theorem singular (s : Start) :
    ParticleSingular (flow s) (offset s).1 (lifespan s) (trajectory s) (events s) :=
  ⟨offset_pos s,lifespan_pos s,translate_c s _,fun _ a => translated s _ (offset_pos s) a,
    trajectory_c s,lands s,fun _ a => trajectory_eq a,event_chain s,event_window s,event_end s,
    divergent s,local_obstruction s⟩

/-- Existence, without any hypothesis, of fields `w`, numbers `a`, `T`, a particle path `γ` and
times `r` with `ParticleSingular w a T γ r`: fields which are `C^∞` for `-a < t < T` and which, for
`0 ≤ t < T`, solve the unforced inviscid Boussinesq equations on the whole plane with square
integrable derivatives of all orders, with `-∂_{x₂}` of the temperature tending to `+∞` along a
sequence of times on a particle path ending at the origin at time `T`, and with no local `C¹`
continuation of the temperature at `(T,0)`. The witness is `singular s` for a sequence of stages
`s` given by `Start.exists`. -/
theorem particle_blowup :
    ∃ (w : Fields) (a T : ℝ) (γ : ℝ → Plane) (r : ℕ → ℝ), ParticleSingular w a T γ r := by
  obtain ⟨s⟩ := Start.exists
  exact ⟨_,_,_,_,_,singular s⟩

end Atlas

end
end BoussinesqWholePlane.Fiber
