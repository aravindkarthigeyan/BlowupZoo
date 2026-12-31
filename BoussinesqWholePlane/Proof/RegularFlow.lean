/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.CompareFlow

/-!
# Regularity of the constructed solution before blowup, and maximality of its lifespan

The shifted solution `flow s` (the constructed solution translated by `Atlas.offset s = (a, 0)`,
with terminal time `lifespan s = S_* - a`, `S_* = s.expiry`) is shown to belong, on every compact
time interval `[0, b]` with `b < lifespan s`, to the comparison class `ClassicalOn b` of
`CompareFlow`, with a uniform bound on its first spatial derivatives (`GradBound`). The bounds come
from the smooth `C_b(ℝ²)`- and `L²(ℝ²)`-valued representations of the solution in label
coordinates (`Pullback`, from `Stored`), which are continuous, hence bounded, on the compact time
interval `[a, b + a] ⊆ (0, T)` for an auxiliary `T < S_*`.

This makes the uniqueness theorem `unique` applicable with `flow s` as reference solution: any
other solution in the comparison class with the same velocity and temperature at time `0`
coincides with `flow s` before `lifespan s`, and therefore, by `Atlas.local_obstruction`, cannot
be regular up to time `lifespan s`.

## Main definitions

* `advance`: translation of a scalar field by `Atlas.offset s`.
* `Prefix`: an auxiliary time `T` with `0 < T < S_*` and `b + a < T`.
* `BddGrad`: both first spatial derivatives are bounded by `M` for times in `[0, b]`.

## Main results

* `regular_flow`: for `b < lifespan s`, `flow s` is `ClassicalOn b` and has a `GradBound`.
* `same_flow`: a comparison-class solution with the data of `flow s` agrees with it at all
  times of its interval that are smaller than `lifespan s`.
* `maximal`: fields with the data of `flow s` that are in the comparison class on every `[0, b]`,
  `0 ≤ b < lifespan s`, have a temperature that is not `C¹` at `(lifespan s, 0)`.
* `short`: a comparison-class solution on `[0, b]` with the data of `flow s` has
  `b < lifespan s`.

Companion pages (per the proof map): 81 ("A damped difference") and 83 ("The Sobolev
comparison and maximal time").
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit Atlas Piece
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- Translation of a scalar field `f` on space-time by `Atlas.offset s = (a, x_*)`:
`advance s f z = f (z + (a, x_*))`. The time shift `a = τ_1/2` is positive, so time `0` of
`advance s f` is an interior time of the construction; `x_* = 0` (`Atlas.axis`), see
`advance_eq`. The fields of `flow s` are of this form. -/
def advance (s : Start) := move (Atlas.offset s) (E:=ℝ)

/-- `Prefix s b T` says that `T` is an admissible auxiliary time for the interval `[0, b]` of
the shifted time variable: `0 < T < S_*` (`S_* = s.expiry`) and `b + a < T`, where `a` is the time
component of `Atlas.offset s`. Then the shifted times `t + a`, `t ∈ [0, b]`, form a compact
subset of `(0, T)`, on which the `Pullback s T` bounds are available. -/
structure Prefix (s : Start) (b T : ℝ) : Prop where
  /-- The auxiliary time `T` is positive. -/
  good : 0 < T
  /-- The auxiliary time `T` is smaller than the limit time `S_* = s.expiry`. -/
  before : T < s.expiry
  /-- The right end `b + a` of the shifted interval is smaller than `T`. -/
  headroom : b+(Atlas.offset s).1 < T

/-- If `b < lifespan s`, then some `T` satisfies `Prefix s b T`: there is `T` with
`max 0 (b + a) < T < S_*`. -/
lemma prefix_exists (i : b < lifespan s) : ∃ T, Prefix s b T := by
  have h : b+(Atlas.offset s).1 < s.expiry := lt_sub_iff_add_lt.mp i
  obtain ⟨T,e,t⟩ := exists_between (max_lt s.duration h)
  exact ⟨T,(max_lt_iff.mp e).1,t,(max_lt_iff.mp e).2⟩

/-- Since the spatial component of `Atlas.offset s` vanishes, `advance s f` is a pure time shift:
`advance s f (t, x) = f (t + a, x)` for every `f`, `t` and `x`, where `a` is the time component
of `Atlas.offset s`. -/
lemma advance_eq (s : Start) (f : ST → ℝ) (t : ℝ) (x : Plane) :
    advance s f (t,x) = f (t+(Atlas.offset s).1,x) := by
  change f (t+(Atlas.offset s).1,x+(Atlas.offset s).2) = _
  rw [axis,add_zero]

/-- Directional differentiation commutes with the shift: for every space-time direction `d`,
`column d (advance s f) = advance s (column d f)`, where `column d f z = fderiv ℝ f z d`. No
differentiability of `f` is assumed. -/
lemma advance_col (s : Start) (f : ST → ℝ) (d : ST) :
    column d (advance s f) = advance s (column d f) := by
  funext z
  unfold column advance
  rw [move_diff]
  rfl

namespace Prefix

variable (p : Prefix s b T)
include p

/-- Under `Prefix s b T`, if `t ∈ [0, b]` then `t + a ∈ (0, T)`, where `a` is the time component
of `Atlas.offset s`. -/
lemma inner (h : t ∈ Icc 0 b) : t+(Atlas.offset s).1 ∈ Ioo 0 T :=
  ⟨add_pos_of_nonneg_of_pos h.1 (offset_pos s),(add_le_add_left h.2 _).trans_lt p.headroom⟩

/-- Under `Prefix s b T`, `[0, b] ⊆ [0, lifespan s)`. -/
lemma valid (h : t ∈ Icc 0 b) : t ∈ Ico 0 (lifespan s) :=
  ⟨h.1,lt_sub_iff_add_lt.mpr ((p.inner h).2.trans p.before)⟩

/-- Under `Prefix s b T`, a map `v` from space-time to a real normed space which is `C^∞` on
`Temporal.cylinder T = (0, T) × ℝ²` is bounded along the compact segment of the time axis
`{(t + a, 0) | t ∈ [0, b]}`: there is `K` with `‖v (t + a, 0)‖ ≤ K` for all `t ∈ [0, b]`. -/
lemma uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ST → E}
    (hv : ContDiffOn ℝ ∞ v (Temporal.cylinder T)) :
    ∃ K, ∀ t ∈ Icc 0 b, ‖v (t+(Atlas.offset s).1,0)‖ ≤ K := by
  let W (t : ℝ) : ST := (t+(Atlas.offset s).1,0)
  have a : Continuous W := (continuous_id.add continuous_const).prodMk continuous_const
  exact isCompact_Icc.exists_bound_of_continuousOn (hv.continuousOn.comp a.continuousOn
    (fun _ h => p.inner h : MapsTo W (Icc 0 b) (Temporal.cylinder T)))

/-- Under `Prefix s b T`, if `Pullback s T f` then `advance s f` is `smoothOn b`: it is `C¹`
(`ContDiffAt ℝ 1`) at every space-time point whose time lies in `[0, b]`. Only the smoothness
of `f` on `Temporal.cylinder T` is used. -/
lemma smooth (k : Pullback s T f) : smoothOn b (advance s f) := by
  intro z h
  have c := k.1.contDiffAt ((cylinder_open _).mem_nhds
    (show z+Atlas.offset s ∈ Temporal.cylinder T from p.inner h))
  exact (c.of_le (show 1≤(∞ : ℕ∞ω) by simp)).comp (f:=fun y => y+Atlas.offset s) z
    (contDiffAt_id.add contDiffAt_const)

end Prefix

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit Atlas Piece
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

namespace Prefix

variable (p : Prefix s b T)
include p

/-- Under `Prefix s b T`, if `Pullback s T f` then `advance s f` is `Limited b`: it is
continuous at every point with time in `[0, b]` and there is `M` with `|f (t + a, x)| ≤ M` for
all `t ∈ [0, b]` and all `x`. Here `M` is a bound (from `Prefix.uniform`) for the `C_b(ℝ²)` norms
of the label-coordinate functions `p ↦ f (t + a, pos s (t + a) p)`, `t ∈ [0, b]`; it passes to
`f (t + a, ·)` because the flow map `Atlas.pos s (t + a)` is surjective. -/
lemma bound (k : Pullback s T f) : Limited b (advance s f) := by
  obtain ⟨v,c,e⟩ := k.2.1
  obtain ⟨K,y⟩ := p.uniform c
  refine ⟨fun z h => (p.smooth k z h).continuousAt,K,?_⟩
  rintro ⟨t,x⟩ h
  change t ∈ Icc 0 b at h
  let τ := t+(Atlas.offset s).1
  obtain ⟨a,rfl⟩ := (bij (s:=s) (time_b (p.valid h))).2 x
  have r : v (τ,0) a = f (τ,Atlas.pos s τ a) := by
    simpa only [Function.comp_apply,shiftBy,zero_add,chart] using e (τ,0) (p.inner h) a
  rw [advance_eq,←Real.norm_eq_abs,←r]
  exact ((v (τ,0)).norm_coe_le_norm a).trans (y _ h)

/-- Under `Prefix s b T`, if `Pullback s T f` then `advance s f` is `Band b`: it is continuous
at every point with time in `[0, b]`, `x ↦ f (t + a, x)²` is integrable over the plane for
`t ∈ [0, b]`, and `∫ f (t + a, x)² dx` is bounded uniformly in `t ∈ [0, b]`. The bound is `K²`,
where `K` bounds (by `Prefix.uniform`) the `L²(ℝ²)` norms of the label-coordinate functions
`p ↦ f (t + a, pos s (t + a) p)`; the integral is unchanged under the measure-preserving flow map
(`change_integral`). -/
lemma area (k : Pullback s T f) : Band b (advance s f) := by
  obtain ⟨u,c,e⟩ := k.2.2
  obtain ⟨K,y⟩ := p.uniform c
  refine ⟨fun z h => (p.smooth k z h).continuousAt,fun t h => ?_,K^2,fun t h => ?_⟩
  · simp only [advance_eq]
    simpa only [Real.norm_eq_abs,sq_abs] using k.integrable p.before (p.inner h)
  let τ := t+(Atlas.offset s).1
  have q : ⇑(u (τ,0)) =ᵐ[volume] fun x => f (τ,Atlas.pos s τ x) := by
    filter_upwards [e (τ,0) (p.inner h)] with x m
    simpa only [Function.comp_apply,shiftBy,zero_add,chart] using m
  simp only [advance_eq]
  rw [change_integral (time_b (p.valid h)),←(scalar_components q).2]
  exact pow_le_pow_left₀ (norm_nonneg _) (y _ h) 2

/-- Under `Prefix s b T`, if `Pullback s T f` then for every space-time direction `d` the
directional derivative `column d (advance s f)` is both `Band b` (uniformly bounded spatial `L²`
norm) and `Limited b` (uniformly bounded) on the times `[0, b]`. -/
lemma col (k : Pullback s T f) (d : ST) :
    Band b (column d (advance s f)) ∧ Limited b (column d (advance s f)) := by
  rw [advance_col]
  have u := k.col p.good p.before d
  exact ⟨p.area u,p.bound u⟩

end Prefix

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit Atlas Piece
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- `BddGrad b M f`: both first spatial derivatives of the scalar field `f` are bounded by `M`
at all times of `[0, b]`, i.e. `|∂_{x₁} f (t, x)| ≤ M` and `|∂_{x₂} f (t, x)| ≤ M` for all
`t ∈ [0, b]` and all `x` (`horizontal`, `vertical` are the partial derivatives of the time
slice). This is the condition imposed on each of `U`, `V`, `H` by `GradBound`. -/
def BddGrad (b M : ℝ) (f : ST → ℝ) :=
  ∀ z : ST, z.1 ∈ Icc 0 b → |horizontal f z| ≤ M ∧ |vertical f z| ≤ M

/-- `BddGrad` is monotone in the bound: if `BddGrad b M f` and `M ≤ K`, then `BddGrad b K f`. -/
lemma BddGrad.mono (a : BddGrad b M f) (c : M ≤ K) : BddGrad b K f :=
  fun _ h => ⟨(a _ h).1.trans c,(a _ h).2.trans c⟩

namespace Prefix
variable (p : Prefix s b T)
include p

/-- Under `Prefix s b T`, if `Pullback s T f` then `advance s f` belongs to the scalar
comparison class `Component b` (it is `C¹` at times of `[0, b]`, and it and its two first
spatial derivatives have uniformly bounded spatial `L²` norms there), it is `Limited b`
(uniformly bounded), and its two first spatial derivatives are bounded by some `M`
(`BddGrad b M`). -/
lemma component (k : Pullback s T f) :
    Component b (advance s f) ∧ Limited b (advance s f) ∧ ∃ M, BddGrad b M (advance s f) := by
  have c := p.smooth k
  obtain ⟨i,_,A,a⟩ := p.col k (0,ex)
  obtain ⟨j,_,B,d⟩ := p.col k (0,ey)
  refine ⟨⟨c,p.area k,
    i.congr (fun _ h => (c.hor h).symm) (fun _ h => c.space_c h ex),
    j.congr (fun _ h => (c.ver h).symm) (fun _ h => c.space_c h ey)⟩,
    p.bound k,max A B,fun z h => ?_⟩
  rw [c.hor h,c.ver h]
  exact ⟨le_max_of_le_left (a _ h),le_max_of_le_right (d _ h)⟩

/-- Under `Prefix s b T`, the pressure of `flow s` is `smoothOn b`: it is `C¹` at every
space-time point whose time lies in `[0, b]`. No bound on the pressure is asserted. -/
lemma pressure : smoothOn b (flow s).P := by
  have o : IsOpen (slab (Atlas.offset s).1 (lifespan s)) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  intro z h
  have i : z ∈ slab (Atlas.offset s).1 (lifespan s) :=
    ⟨(neg_lt_zero.mpr (offset_pos s)).trans_le h.1,(p.valid h).2⟩
  exact ((translate_c s _).2.2.2.contDiffAt (o.mem_nhds i)).of_le (by simp)

/-- Under `Prefix s b T`, the shifted solution `flow s` is `ClassicalOn b` (its velocity
components and temperature are in `Component b`, its pressure is `smoothOn b`, its velocity is
bounded, and it satisfies the unforced inviscid Boussinesq equations at all times of `[0, b]`),
and there is `M ≥ 0` bounding all first spatial derivatives of `U`, `V`, `H` at those times
(`GradBound b (flow s) M`). -/
lemma regular : ClassicalOn b (flow s) ∧ ∃ M, GradBound b (flow s) M := by
  obtain ⟨i,u,A,a⟩ := p.component (value_stored p.good p.before v₁)
  obtain ⟨j,v,B,d⟩ := p.component (value_stored p.good p.before v₂)
  obtain ⟨k,_,C,e⟩ := p.component (value_stored p.good p.before temp)
  refine ⟨⟨i,j,k,p.pressure,u,v,fun z h =>
    (translated s _ (offset_pos s) (p.valid h)).2 z.2⟩,
    max 0 (max A (max B C)),le_max_left _ _,a.mono ?_,d.mono ?_,e.mono ?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

end Prefix

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit Atlas Piece
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- For every `b < lifespan s` the shifted solution `flow s` belongs to the comparison class
`ClassicalOn b` on `[0, b]`, and its first spatial derivatives of velocity and temperature are
bounded there by some `M ≥ 0` (`GradBound b (flow s) M`). These are the hypotheses on the
reference solution in the uniqueness theorem `unique`. -/
lemma regular_flow (i : b < lifespan s) :
    ClassicalOn b (flow s) ∧ ∃ M, GradBound b (flow s) M := by
  obtain ⟨T,p⟩ := prefix_exists i
  exact p.regular

/-- Uniqueness against the constructed solution. Let the fields `w` be `ClassicalOn b` and
have the same velocity and temperature as `flow s` at time `0`, at every point of the plane
(`sameAt`). Then for every `t ∈ [0, b]` with `t < lifespan s`, the velocity and temperature of
`w` and of `flow s` agree at time `t` at every point of the plane. Nothing is asserted about the
pressures. -/
theorem same_flow (h : ClassicalOn b w) (e : sameAt (flow s) w 0)
    (a : t ∈ Icc 0 b) (i : t < lifespan s) : sameAt (flow s) w t := by
  obtain ⟨c,M,m⟩ := regular_flow i
  exact unique c (h.restrict a.2) m e ⟨a.1,le_rfl⟩

/-- No regular continuation to the terminal time. Let the fields `w` have the same velocity and
temperature as `flow s` at time `0` and be `ClassicalOn b` for every `b ∈ [0, lifespan s)`. Then
the temperature `w.H` is not continuously differentiable (`ContDiffAt ℝ 1`) at the space-time
point `(lifespan s, 0)`: by `same_flow` it agrees with the temperature of `flow s` at all
times of `(0, lifespan s)`, so `Atlas.local_obstruction` applies. -/
theorem maximal (s : Start) (e : sameAt (flow s) w 0)
    (h : ∀ b ∈ Ico 0 (lifespan s), ClassicalOn b w) :
    ¬ContDiffAt ℝ 1 w.H (lifespan s,0) := by
  apply local_obstruction s
  apply Eventually.of_forall
  intro z i
  exact ((same_flow (h z.1 ⟨i.1.le,i.2⟩) e ⟨i.1.le,le_rfl⟩ i.2 z.2).2.2).symm

/-- The lifespan is maximal in the comparison class: if the fields `w` have the same velocity
and temperature as `flow s` at time `0` and are `ClassicalOn b`, then `b < lifespan s`.
Otherwise `w.H` would be `C¹` at `(lifespan s, 0)`, contradicting `maximal`. -/
theorem short (s : Start) (e : sameAt (flow s) w 0) (h : ClassicalOn b w) :
    b < lifespan s := by
  by_contra! hb
  exact maximal s e (fun _ i => h.restrict (i.2.le.trans hb))
    (h.temp.smooth _ ⟨(lifespan_pos s).le,hb⟩)

end
end BoussinesqWholePlane.Fiber.Uniqueness
