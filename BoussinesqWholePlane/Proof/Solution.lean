/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Conservation
import BoussinesqWholePlane.Proof.Breakdown

/-!
# Finite-time breakdown of a single smooth, finite-energy flow on ℝ²

This module assembles the main theorem of the library: the proposition
`Cauchy.FiniteTimeBlowup`, stated in `BoussinesqWholePlane.Proof.Problem` (a file that imports
Mathlib alone), holds for the unforced inviscid Boussinesq equations on the whole plane,
`∂ₜu + u·∇u + ∇p = (0,θ)`, `∂ₜθ + u·∇θ = 0`, `div u = 0`.

The proof takes one `s : Start` (`Start.exists`) and uses the same solution throughout: the
shifted solution `flow s = (U,V,H,P)` of `BoussinesqWholePlane.Proof.Impact`, with time shift
`a = (offset s).1 > 0`, terminal time `T = lifespan s > 0`, return times `events s` and the
interlaced times `rises s` (left ends of the pulse intervals of `Proof/Vortex.lean`, in the
shifted time variable). Fields are functions of `(t,(x,y))`, the plane carries the sup norm, and
the singular point is the space-time point `(T,0)`.
Each private lemma below verifies one clause of `Cauchy.FiniteTimeBlowup` for this solution by
collecting results of earlier modules; `finite_time_blowup` puts the clauses together.

## Main results

* `finite_time_blowup`: the proposition `Cauchy.FiniteTimeBlowup`. It is the source of the
  rescaled statement in `BoussinesqWholePlane.Proof.Rescaled` and of the Euclidean statement in
  `BoussinesqWholePlane.Proof.VectorMain`.

Companion: "The singular solution" (page 4 of the proof companion).
-/

namespace BoussinesqWholePlane
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

open BoussinesqWholePlane.Fiber BoussinesqWholePlane.Fiber.Atlas
  BoussinesqWholePlane.Fiber.Uniqueness

/-- The clause `Cauchy.Preserved` for `flow s` with radius `R = 1 + width s`, at every time
`t ∈ [0, lifespan s)`: the two velocity components and the temperature are odd under the point
reflection `x ↦ -x` of the plane, the temperature vanishes where `‖x‖ > R` (sup norm on
`ℝ × ℝ`), the velocity vanishes at the origin,
`x₂ θ` is integrable, the total energy `½∫(u² + v²) − ∫x₂ θ` equals its value at time `0`, and for
every continuous `φ` with `φ 0 = 0` the function `φ ∘ θ(t,·)` is integrable with the same integral
as at time `0`. -/
private lemma preserved (s : Start) {t : ℝ} (a : t ∈ Ico 0 (lifespan s)) :
    Cauchy.Preserved (1+width s) (flow s).U (flow s).V (flow s).H t := by
  have h (f : Cauchy.Field)
      (i : f ∈ ({(flow s).U,(flow s).V,(flow s).H} : Set Cauchy.Field)) :
      ∀ x, f (t,-x) = -f (t,x) := by
    simp only [mem_insert_iff,mem_singleton_iff] at i
    rcases i with rfl|rfl|rfl
    · exact odd_move a Piece.v₁
    · exact odd_move a Piece.v₂
    exact odd_move a Piece.temp
  have z (f : Cauchy.Field)
      (i : f ∈ ({(flow s).U,(flow s).V,(flow s).H} : Set Cauchy.Field)) : f (t,0) = 0 := by
    have k := h f i 0
    rw [neg_zero] at k
    linarith
  exact ⟨h,confinement a,z _ (by simp),z _ (by simp),Conservation.moment_int a,
    Conservation.energy a,Conservation.distribution a⟩

/-- The clause `Cauchy.Maximal` for `flow s` with `T = lifespan s`: the solution is classical with
values continuous in spatial `H²` on `[0,T)` (`Cauchy.ClassicalH2`) and lies in the bounded
comparison class `Cauchy.Regular b` for every `b ∈ [0,T)`. Moreover every `(U,V,Θ,P)` with the
same velocity and temperature at time `0` satisfies: if it is `ClassicalH2` on `[0,T)` it agrees
with `flow s` on `[0,T)` and `Θ` is not `C¹` at `(T,0)`; if it is `Regular b` then `b < T` and
it agrees with `flow s` on `[0,b]`; and if it is `Regular b` for all `b ∈ [0,T)` then `Θ` is not
`C¹` at `(T,0)`. No bound on the competing pressure `P` is assumed. -/
private lemma maximal_solution (s : Start) :
    Cauchy.Maximal (lifespan s) (flow s).U (flow s).V (flow s).H (flow s).P := by
  refine ⟨our_solution s,fun b i => compare_iff.mpr (regular_flow i.2).1,?_⟩
  intro U V Θ P e
  let y : Limit.Fields := ⟨U,V,Θ,P⟩
  have i : sameAt (flow s) y 0 := e
  refine ⟨fun h => same_sobolev (s:=s) (w:=y) h i,?_,?_⟩
  · intro b q
    have k : ClassicalOn b y := compare_iff.mp q
    have j := short s i k
    exact ⟨j,fun _ h => same_flow k i h (h.2.trans_lt j)⟩
  exact fun h => maximal s i (fun _ j => compare_iff.mp (h _ j))

/-- The clause `Cauchy.Singular` for `flow s` with `T = lifespan s`, `r = events s` and
`l = rises s`. As `t ↑ T`, the quantities `-∂_y θ(t,0)`, `(T-t)² (-∂_y θ(t,0))` and the norm of the
velocity gradient at the origin tend to `+∞`. The times `r n` are strictly increasing, lie in
`(0,T)`, tend to `T` and satisfy `r n < l n < r (n+1)`. The vorticity `∂_x v − ∂_y u` at the
origin tends to `-∞` along `r` and to `+∞` along `l`, with `(T - r n)‖∇u(r n,0)‖ → 0` and
`(T - l n) ω(l n,0) → +∞`, and it is not integrable in time on `(0,T)`. -/
private lemma singular_solution (s : Start) :
    Cauchy.Singular (lifespan s) (flow s).U (flow s).V (flow s).H (events s) (rises s) := by
  refine ⟨fixed_blowup s,?_,velocity_blowup s,event_chain s,event_window s,event_end s,
    fun n => ⟨(separation s n).1,(separation s n).2.1.trans (separation s n).2.2⟩,
    negative_sequence s,quiet_events s,positive_sequence s,strong_pulses s,infinite_vorticity s⟩
  have g := fast_blowup s
  simp only [stationary] at g
  exact g

/-- The four fields of `flow s` (both velocity components, temperature and pressure) are `C^∞`
on the open space-time strip `{(t,x) | -a < t < lifespan s}`, where `a = (offset s).1`. -/
private lemma smooth_solution (s : Start) :
    ∀ f ∈ ({(flow s).U,(flow s).V,(flow s).H,(flow s).P} : Set Cauchy.Field),
      ContDiffOn ℝ ∞ f (Limit.slab (offset s).1 (lifespan s)) := by
  intro f hf
  have hc := translate_c s (offset s)
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  exact hc.2.2.2

/-- Each of the five fields `u`, `v`, `θ`, `∂_x p`, `∂_y p` of `flow s` satisfies `Cauchy.SmoothL2`
on the time interval `(-a, lifespan s)`, `a = (offset s).1`: its sup norm and squared spatial
`L²` norm are bounded uniformly in time, and the field, each of its space-time derivative tensors
and each of its spatial derivative tensors are represented by smooth `L²`-valued curves in
time. -/
private lemma regularity (s : Start) :
    ∀ f ∈ ({(flow s).U,(flow s).V,(flow s).H,
      Cauchy.dx (flow s).P,Cauchy.dy (flow s).P} : Set Cauchy.Field),
      Cauchy.SmoothL2 (offset s).1 (lifespan s) f := by
  intro f i
  obtain ⟨b,u,k⟩ := Sobolev.five (s:=s) (f:=f) i
  refine ⟨b,⟨_,u.c,u.rep⟩,fun n => ?_⟩
  obtain ⟨g,h⟩ := k n
  exact ⟨⟨_,g.c,g.rep⟩,⟨_,h.c,h.rep⟩⟩

/-- The clause `Cauchy.Breakdown` for `flow s` with `T = lifespan s`: all spatial derivatives of
`u`, `v`, `θ` are square integrable at every time in `[0,T)`, and for every `m ≥ 3`, as `t ↑ T`,
the squared spatial `Hᵐ` mass of `θ`, its product with `(T-t)⁴`, and the squared `Hᵐ` mass of the
velocity all tend to `+∞`. Obtained from `Cauchy.Trace.breakdown` and `singular_solution`. -/
private lemma all_norms (s : Start) :
    Cauchy.Breakdown (lifespan s) (flow s).U (flow s).V (flow s).H := by
  refine Cauchy.Trace.breakdown (offset_pos s) (lifespan_pos s) ?_ ?_ (singular_solution s)
  · intro f h
    apply smooth_solution s
    simp only [mem_insert_iff,mem_singleton_iff] at h ⊢
    tauto
  intro f h
  apply regularity s
  simp only [mem_insert_iff,mem_singleton_iff] at h ⊢
  tauto

/-- Finite-time blowup for the unforced inviscid Boussinesq equations on the whole plane, with
no hypotheses: there are `a, T, R > 0`, fields `u, v, θ, p` on `ℝ × ℝ²` and times `r, l : ℕ → ℝ`
such that, all for this one solution, the fields are `C^∞` and solve the equations on the strip
`-a < t < T`; each of `u`, `v`, `θ`, `∂_x p`, `∂_y p` is bounded in sup norm and in spatial `L²`
uniformly on `(-a,T)`, and all its derivative tensors are smooth `L²`-valued curves in time
(`Cauchy.SmoothL2`); at each time in `[0,T)`, `u`, `v`, `θ` are odd under `x ↦ -x`, `θ` vanishes
where `‖x‖ > R` (sup norm), the velocity vanishes at the origin, and the total energy and the
distribution of `θ` equal their values at time `0` (`Cauchy.Preserved`);
at the origin `-∂_y θ`, `(T-t)²(-∂_y θ)` and `‖∇u‖` tend to `+∞` as
`t ↑ T` while the vorticity oscillates between `-∞` and `+∞` along `r`, `l` and is not time
integrable on `(0,T)` (`Cauchy.Singular`); the squared spatial `Hᵐ` masses of `θ` and of the
velocity, `m ≥ 3`, tend to `+∞` (`Cauchy.Breakdown`); no function equal to `θ` at the points
near `(T,0)` with time in `(0,T)` is `C¹` at `(T,0)` (`Cauchy.Nonextension`); and the
solution is unique and cannot be continued in the two comparison classes of `Cauchy.Maximal`.
The witness is `flow s` for the `s : Start` given by `Start.exists`, with `a = (offset s).1`,
`T = lifespan s`, `R = 1 + width s`, `r = events s`, `l = rises s`. -/
theorem finite_time_blowup : Cauchy.FiniteTimeBlowup := by
  obtain ⟨s⟩ := Start.exists
  have r : 0 < 1 + width s := add_pos_of_pos_of_nonneg zero_lt_one
    (le_max_of_le_left (norm_nonneg (boundedPath s Piece.d₁)))
  refine ⟨(offset s).1,lifespan s,1+width s,(flow s).U,(flow s).V,(flow s).H,(flow s).P,
    events s,rises s,offset_pos s,lifespan_pos s,r,smooth_solution s,?_,regularity s,
    fun _ a => preserved s a,singular_solution s,all_norms s,local_obstruction s,
    maximal_solution s⟩
  intro t h x
  exact move_eq (solution s) (offset s) (t,x)
      (equations (s:=s) (z:=(t,x)+offset s)
        ⟨neg_lt_iff_pos_add.mp h.1,lt_sub_iff_add_lt.mp h.2⟩)

end
end BoussinesqWholePlane
