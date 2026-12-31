/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Lasting

/-!
# The superquadratic blowup rate

Throughout, a `Cycle` `c` has starting time `τ = c.t`, speed `g`, `G = g²`, inclination `δ`,
`L = √(1-δ²)`, `ρ = √L`, rescaled clock `c.clock x = τ + x/(δρg)` and end `c.stop = c.clock 3`.
A `Passage c σ m` says that the covector `(X, Y)` of the trajectory `m : Return.Motion T M H' β`
(with scalar pair `(A, B)`, `A' = X·B`, `B' = β·A/(X² + Y²)` on `[0, T]`, and buoyancy coefficient
`β`) is transported by the scenes `σ`, equals `(1, 0)` at time `τ`, and that `σ` follows the model
shear of `c` up to `c.stop ≤ T`, and that the constants of `m` satisfy the budget
`M + H'·T ≤ δ·g`; a `Reentry c j σ m e` records the return of this ray, with amplitude `e > 0`, at
the starting time `j.t < c.clock (21/10)` of the next cycle `j`, where `A` vanishes and
`e·|(X, Y)|·B = j.G`.

The module proves quantitative bounds shortly before a return: on the times `t ≤ j.t` with
`δ·g·(j.t - t) ≤ 1/10000` the vertical component `e·B·Y` of the temperature gradient of the wave
is at most `-j.G/64`. Combined with the persistence of lower bounds through all later
insertions, this gives a lower bound for minus the vertical temperature derivative of the limit
solution at every time `t > 0` with `τ_0 ≤ t < S_*` (`τ_0 = s.stamp 0`, limit time
`S_* = s.expiry`), and hence that its product with the square of the remaining time tends to `+∞`.

## Main definitions

* `Atlas.heatSize`: minus the vertical temperature derivative of the limit solution along the
  central particle path.

## Main results

* `Passage.before_return`: `e·B(t)·Y(t) ≤ -j.G/64` shortly before the return.
* `Insertion.near_central`: the corresponding bound `G'/64 ≤ central t + 2·allotted i` for the
  next stage, shortly before its starting time.
* `Atlas.between`: for `t ∈ (0, S_*)` between two consecutive starting times `τ_j ≤ t < τ_{j+1}`
  some stage `k ≥ j` gives both `G_k/64 - 2 ≤ heatSize s t` and `1/10000 ≤ δ_k·g_k·(S_* - t)`.
* `Atlas.superquadratic`: `(S_* - t)²·heatSize s t → +∞` as `t ↑ S_*`.
* `Atlas.fast_blowup`: the same statement for the time-shifted solution `flow s`.

Companion: "A lower bound just before a return" and "The superquadratic rate" (pages 76-77).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Passage
variable (p : Passage c σ m)
include p

/-- Along a passage the buoyancy coefficient satisfies `β ≤ 2g²`, where `g` is the speed of the
cycle `c`. This follows from `|β/G - L| ≤ δ^10` (`Passage.near`) and `L ≤ 1`. -/
lemma beta_upper : β ≤ 2*c.g^2 := by
  have i := pow_le_one₀ c.pos.le c.le (n:=10)
  have j : β / c.G ≤ 2 := by linarith [(abs_le.mp p.near).2,c.high]
  exact (div_le_iff₀ c.magnitude).mp j

/-- Along a passage, in the rescaled time `x ∈ [0, 3]` the first covector component stays within
`δ^5` of the model parabola: `|X(τ + x/(δρg)) - (1 - x²/2)| ≤ δ^5`. -/
lemma horizontal_estimate {x : ℝ} (i : x ∈ Icc 0 3) :
    |m.X (c.clock x) - (1-x^2/2)| ≤ c.δ^5 := by
  rw [← p.horizontal,← p.window.localData.first]
  exact p.window.localData.cov.horizontal_near x i

/-- Along a passage, in the rescaled time `x ∈ [0, 3]` the second covector component satisfies
`|δ·Y(τ + x/(δρg)) + L·x²/2| ≤ δ^6`. -/
lemma vertical_estimate {x : ℝ} (i : x ∈ Icc 0 3) :
    |c.δ*m.Y (c.clock x) - (-c.L*x^2/2)| ≤ c.δ^6 := by
  rw [← p.vertical]
  exact (p.window.localData.cov.stable x i).2

/-- Along a passage, for every `t` between `c.clock 1 = τ + 1/(δρg)` and the end `c.stop` of the
cycle, `|X t| ≤ 6` and `1 ≤ 4δ·(-Y t)`; in particular `Y t` is negative of size at least
`1/(4δ)`. -/
lemma xy (i : t ∈ Icc (c.clock 1) c.stop) :
    |m.X t| ≤ 6 ∧ 1 ≤ 4*c.δ*(-m.Y t) := by
  have l : c.t ≤ t := c.zero.ge.trans ((c.strict.monotone zero_le_one).trans i.1)
  obtain ⟨x,b,rfl⟩ := c.onto (show t ∈ c.band from ⟨l,i.2⟩)
  have h : (1:ℝ) ≤ x := c.strict.le_iff_le.mp i.1
  have a : (1:ℝ) ≤ x^2 := one_le_pow₀ h
  have k : x^2 ≤ 3^2 := pow_le_pow_left₀ b.1 b.2 _
  have y := abs_le.mp (p.horizontal_estimate b)
  have z := (abs_le.mp (p.vertical_estimate b)).2
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [y.1,y.2,pow_le_one₀ c.pos.le c.le (n:=5)]
  linarith only [z,mul_le_mul_of_nonneg_right c.up (sq_nonneg x),a,
    pow_le_pow_left₀ c.pos.le c.tiny 6]

/-- Along a passage with a return at the starting time `j.t` of the next cycle, the return does
not occur before the rescaled time `6/5`: `τ + 6/(5δρg) ≤ j.t`. Indeed `X(j.t) < 0`, while `X`
is within `δ^5` of `1 - x²/2`. -/
lemma later (v : Reentry c j σ m e) : c.clock (6/5) ≤ j.t := by
  have i : j.t ∈ c.band :=
    ⟨c.start_lt.le.trans v.early.le,v.late.le.trans (c.strict.monotone (by norm_num))⟩
  have h : m.X j.t < 0 := by
    have k := m.pos j.t ⟨j.start,i.2.trans p.valid⟩
    rw [(div_eq_iff k.ne').mp v.first]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr j.pos) k
  obtain ⟨x,b,d⟩ := c.onto i
  rw [← d] at h ⊢
  have q := (abs_le.mp (p.horizontal_estimate b)).1
  apply c.strict.monotone
  by_contra! a
  linarith only [h,q,pow_le_pow_left₀ b.1 a.le 2,pow_le_pow_left₀ c.pos.le c.tiny 5]

/-- Along a passage with a return at `j.t`, the return time is separated from the start `τ` of
the cycle: `1 ≤ δ·g·(j.t - τ)`. -/
lemma away (v : Reentry c j σ m e) : 1 ≤ c.δ*c.g*(j.t-c.t) := by
  have h := p.later v
  rw [Cycle.clock,← le_sub_iff_add_le',div_le_iff₀ c.freq_pos] at h
  have a : c.frequency ≤ c.δ*c.g :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right c.pos.le c.rt_high) c.speed.le
  rw [mul_comm]
  exact (by norm_num : (1:ℝ) ≤ 6/5).trans
    (h.trans (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (c.start_lt.trans v.early).le)))

/-- Along a passage with a return at `j.t`, every time `t ≤ j.t` with
`δ·g·(j.t - t) ≤ 1/10000` lies in `[c.clock 1, c.stop]`, the interval on which `Passage.xy`
applies. -/
lemma close (v : Reentry c j σ m e) (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t≤j.t) :
    t ∈ Icc (c.clock 1) c.stop := by
  constructor
  · have q := p.later v
    rw [Cycle.clock,← le_sub_iff_add_le',div_le_iff₀ c.freq_pos] at q ⊢
    have b : c.frequency ≤ c.δ*c.g :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right c.pos.le c.rt_high) c.speed.le
    linarith only [q,h,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr a)]
  exact a.trans (v.late.le.trans (c.strict.monotone (by norm_num)))

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Passage
variable (p : Passage c σ m) (v : Reentry c j σ m e)

include p v
/-- Along a passage with a return at `j.t`, every `t ∈ [c.clock 1, j.t]` lies in the interval
`[0, T]` on which the hypotheses on the trajectory `m` (its differential equations) hold. -/
lemma real_time (h : t ∈ Icc (c.clock 1) j.t) : t ∈ Icc 0 T :=
  ⟨c.start.trans (c.zero.ge.trans ((c.strict.monotone zero_le_one).trans h.1)),
    ((h.2.trans v.late.le).trans
      (c.strict.monotone (show (21:ℝ)/10 ≤ 3 by norm_num))).trans p.valid⟩

omit p in
/-- For a return at `j.t` (which occurs before `c.clock (21/10)`), every
`t ∈ [c.clock 1, j.t]` lies in `[c.clock 1, c.stop]`. -/
lemma time_span (h : t ∈ Icc (c.clock 1) j.t) : t ∈ Icc (c.clock 1) c.stop :=
  ⟨h.1,h.2.trans (v.late.le.trans (c.strict.monotone (by norm_num)))⟩

/-- Along a passage with a return at `j.t` and wave amplitude `e`, for every
`t ∈ [c.clock 1, j.t]` the scalar amplitude satisfies `e·B(t) ≤ 48·δ·j.G`. This combines the
bound `e·|(X, Y)|·B ≤ 12·j.G` of the return with `|(X, Y)| ≥ -Y ≥ 1/(4δ)`. -/
lemma bsmall (h : t ∈ Icc (c.clock 1) j.t) : e*m.B t ≤ 48*c.δ*j.G := by
  have q := m.positive t (p.real_time v h)
  have w := v.bound t ⟨(p.real_time v h).1,(time_span v h).2⟩
  have b : -m.Y t ≤ m.length t := by
    have a := m.pos t (p.real_time v h)
    have k := m.sq t
    rw [Return.Motion.mass] at k
    nlinarith [sq_nonneg (m.X t)]
  have a := (p.xy (time_span v h)).2.trans
    (mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num) c.pos.le))
  rw [Return.Motion.gain] at w
  linarith only [mul_le_mul_of_nonneg_left w c.pos.le,
    mul_le_mul_of_nonneg_right a (mul_pos v.pos q).le]

/-- Along a passage with a return at `j.t`, for every `t ∈ [c.clock 1, j.t]` the derivative
`e·X·B` of `e·A` satisfies `|e·X(t)·B(t)| ≤ 300·δ·j.G`. -/
lemma adot (h : t ∈ Icc (c.clock 1) j.t) :
    |e*(m.X t*m.B t)| ≤ 300*c.δ*j.G := by
  rw [mul_left_comm,abs_mul,abs_of_pos (mul_pos v.pos (m.positive _ (p.real_time v h)))]
  apply (mul_le_mul (p.xy (time_span v h)).1 (p.bsmall v h)
    (mul_pos v.pos (m.positive _ (p.real_time v h))).le (by norm_num)).trans
  linarith only [mul_pos c.pos j.magnitude]

/-- Along a passage with a return at `j.t`, for every `t ≤ j.t` with
`δ·g·(j.t - t) ≤ 1/10000` one has `g·|e·A(t)| ≤ j.G`. This integrates the bound `adot` backwards
from the return, where `A(j.t) = 0`. -/
lemma to_turn (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t≤j.t) : c.g*|e*m.A t| ≤ j.G := by
  have i : t ∈ Icc (c.clock 1) j.t := ⟨(p.close v h a).1,a⟩
  have r := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => e*m.A x) (f':=fun x => e*(m.X x*m.B x))
    (C:=300*c.δ*j.G)
    (fun x hx => ((m.da _ (p.real_time v hx)).const_mul e).hasDerivWithinAt)
    (fun x hx => p.adot v hx) (convex_Icc (c.clock 1) j.t)
    (show j.t ∈ Icc (c.clock 1) j.t from ⟨i.1.trans a,le_rfl⟩) i
  rw [v.turn,mul_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr a)] at r
  linarith only [mul_le_mul_of_nonneg_left r c.speed.le,
    mul_le_mul_of_nonneg_left h j.magnitude.le,j.magnitude]

/-- Along a passage with a return at `j.t`, for every `t ≤ j.t` with
`δ·g·(j.t - t) ≤ 1/10000` the derivative `e·β·A/(X² + Y²)` of `e·B` satisfies
`|e·β·A(t)/(X(t)² + Y(t)²)| ≤ 32·δ²·g·j.G`. -/
lemma bdot (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t≤j.t) :
    |e*(β*m.A t/(m.X t^2+m.Y t^2))| ≤ 32*c.δ^2*c.g*j.G := by
  have u := p.real_time v ⟨(p.close v h a).1,a⟩
  have b := (p.xy (p.close v h a)).2
  have i : (1:ℝ) ≤ 16*c.δ^2*(m.X t^2+m.Y t^2) := by
    nlinarith only [one_le_pow₀ b (n:=2),sq_nonneg (c.δ*m.X t)]
  have k : 0 < β := (half_pos c.magnitude).trans_le p.lower
  rw [← mul_div_assoc,mul_left_comm,abs_div,abs_of_pos (m.nz _ u),div_le_iff₀ (m.nz _ u),
    abs_mul,abs_of_pos k]
  apply (mul_le_mul_of_nonneg_right p.beta_upper (abs_nonneg (e*m.A t))).trans
  linarith only [mul_le_mul_of_nonneg_right (p.to_turn v h a) c.speed.le,
    mul_le_mul_of_nonneg_right i (mul_pos c.speed j.magnitude).le]

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Passage
variable (p : Passage c σ m) (v : Reentry c j σ m e)
include p v

/-- Along a passage with a return at `j.t`, the scalar amplitude at the return is bounded below:
`δ·j.G ≤ 12·e·B(j.t)`. This uses the normalization `e·|(X, Y)|·B = j.G` and `δ·|(X, Y)| ≤ 12` at
the return. -/
lemma at_return : c.δ*j.G ≤ 12*(e*m.B j.t) := by
  have k := p.real_time v (show j.t ∈ Icc (c.clock 1) j.t from
    ⟨(c.strict.monotone (by norm_num : (1:ℝ) ≤ 6/5)).trans (p.later v),le_rfl⟩)
  have i := v.norm
  rw [Return.Motion.gain] at i
  linarith only [mul_le_mul_of_nonneg_right v.size.2 (mul_pos v.pos (m.positive _ k)).le,
    congrArg (c.δ*·) i]

/-- Along a passage with a return at `j.t`, for every `t ≤ j.t` with
`δ·g·(j.t - t) ≤ 1/10000` the scalar amplitude is still bounded below: `δ·j.G ≤ 16·e·B(t)`.
This integrates the bound `bdot` backwards from the return and uses `at_return`. -/
lemma bbig (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t≤j.t) :
    c.δ*j.G ≤ 16*(e*m.B t) := by
  have d (x : ℝ) (b : x ∈ Icc t j.t) :
      c.δ*c.g*(j.t-x) ≤ 1/10000 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left b.1 _) (mul_pos c.pos c.speed).le).trans h
  have o (x : ℝ) (b : x ∈ Icc t j.t) : x ∈ Icc 0 T :=
    p.real_time v ⟨(p.close v h a).1.trans b.1,b.2⟩
  have r := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => e*m.B x) (f':=fun x => e*(β*m.A x/(m.X x^2+m.Y x^2)))
    (C:=32*c.δ^2*c.g*j.G)
    (fun x hx => ((m.db _ (o x hx)).const_mul e).hasDerivWithinAt)
    (fun x hx => p.bdot v (d x hx) hx.2) (convex_Icc t j.t)
    (show t ∈ Icc t j.t from ⟨le_rfl,a⟩) ⟨a,le_rfl⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr a)] at r
  have k := mul_pos c.pos j.magnitude
  linarith only [p.at_return v,(abs_le.mp r).2,mul_le_mul_of_nonneg_right h k.le,k]

/-- Lower bound just before a return. Let `p` be a passage of the cycle `c` and let `v` be the
return of its ray at the start `j.t` of the next cycle, with wave amplitude `e`. Then for every
`t ≤ j.t` with `δ·g·(j.t - t) ≤ 1/10000`, the vertical component `e·B(t)·Y(t)` of the temperature
gradient `liftHeat m e t = e·B(t)·(X(t), Y(t))` of the wave is at most `-j.G/64`, where
`j.G = j.g²`. -/
theorem before_return (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t≤j.t) :
    (liftHeat m e t).2 ≤ -j.G/64 := by
  have b := (p.xy (p.close v h a)).2
  have k := p.bbig v h a
  have i := mul_pos v.pos (m.positive _ (p.real_time v ⟨(p.close v h a).1,a⟩))
  change (e*m.B t)*m.Y t ≤ -j.G/64
  apply le_of_mul_le_mul_left _ c.pos
  linarith only [k,mul_le_mul_of_nonneg_right b i.le]

end Passage

namespace Insertion
variable (z : Insertion a)

/-- For an insertion step `z` over the stage `a`, the starting time `τ'` of the cycle of the next
stage `z.child` satisfies `1 ≤ δ·g·(τ' - τ)`, where `τ`, `δ`, `g` are those of the cycle of `a`. -/
lemma delay : 1 ≤ a.c.δ*a.c.g*(z.child.c.t-a.c.t) :=
  (a.active.passage z.beam z.res).away z.entry

/-- For an insertion step `z` over the stage `a`, let `τ'` and `G'` be the starting time and the
squared speed of the cycle of the next stage `z.child`. For every `t ∈ [0, a.endTime]` with
`t ≤ τ'` and `δ·g·(τ' - t) ≤ 1/10000`, the vertical component of the principal temperature
gradient `z.beam.gradient z.e t` of the inserted wave at the central label is at most
`-G'/64`. -/
lemma near_heat (t : Time a.endTime)
    (h : a.c.δ*a.c.g*(z.child.c.t-t.val) ≤ 1/10000) (i : t.val ≤ z.child.c.t) :
    (z.beam.gradient z.e t).2 ≤ -z.child.c.G/64 := by
  rw [← z.beam.heat_eq]
  exact (a.active.passage z.beam z.res).before_return z.entry h i

/-- For an insertion step `z` over the stage `a`, let `τ'` and `G'` be the starting time and the
squared speed of the cycle of the next stage `z.child`. For every `t` with `τ ≤ t ≤ τ'` and
`δ·g·(τ' - t) ≤ 1/10000`, minus the vertical temperature gradient of the next stage at the
central label satisfies `G'/64 ≤ z.child.central t + 2·allotted z.child.i`, where
`allotted i = 1 - 2^(-i)`. -/
lemma near_central (a₁ : a.c.t ≤ t) (a₂ : t ≤ z.child.c.t)
    (h : a.c.δ*a.c.g*(z.child.c.t-t) ≤ 1/10000) :
    z.child.c.G/64 ≤ z.child.central t + 2*allotted z.child.i := by
  have c : t ≤ a.endTime := a₂.trans (z.child.c.span.le.trans z.space.finish.le)
  have d : t ∈ Icc 0 a.endTime := ⟨a.c.start.trans a₁,c⟩
  let v : Time a.endTime := ⟨t,d⟩
  have w := a.station.flow
  have eq := cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid d
  have u := (abs_le.mp ((abs_snd _).trans (z.change v))).2
  change (atPath z.child.ι z.child.θ z.child.X 0 v).g.2 -
      ((atPath a.ι a.temp a.path 0 v).g.2 + (z.beam.gradient z.e v).2) ≤ tolerance a.i at u
  have k : (track z.child.ht z.child.ι z.child.θ z.child.X t).g.2 -
      ((track a.ht a.ι a.θ a.X t).g.2 + (z.beam.gradient z.e v).2) ≤ tolerance a.i := by
    rw [← eq]
    change (track a.pos a.extension z.heat z.Q v).g.2 -
      ((track a.pos a.ι a.temp a.path v).g.2 + _) ≤ _
    rwa [track_eq,track_eq]
  have r : allotted a.i+2*quota a.i+4*tolerance a.i ≤ allotted (a.i+1) := a.plan.next_bound
  have p := a.on_band (show t ∈ a.c.band from ⟨a₁,c⟩)
  unfold State.central at p ⊢
  change _ ≤ _ + 2*allotted (a.i+1)
  linarith only [k,p,r,z.near_heat v h a₂,quota_pos a.i,allotted_nn a.i,
    a.c.magnitude,show 0 < tolerance a.i from level_pos _ _ _]

end Insertion

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

/-- Monotonicity through the insertions at a fixed time: for stages `j ≤ n` and `0 ≤ t < s.expiry`,
`(s.run j).central t + 2·allotted (s.run j).i ≤ (s.run n).central t + 2·allotted (s.run n).i`,
where `central` is minus the vertical temperature gradient at the central label and
`allotted i = 1 - 2^(-i)`. Hence any lower bound for stage `j` at time `t` passes to all later
stages. -/
theorem Start.carry {j n : ℕ} (h : j≤n) (a : 0≤t) (b : t<s.expiry) :
    (s.run j).central t + 2*allotted (s.run j).i ≤
      (s.run n).central t + 2*allotted (s.run n).i := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    exact ih.trans ((s.run n).add.preserve ⟨a,(b.trans (s.after n)).le⟩)

namespace Atlas
/-- Minus the vertical temperature derivative of the limit solution along the central particle
path: `heatSize s t = -∂H/∂x₂ (t, particle s t)`, where `H` is the temperature of `solution s`
and `particle s t` is the position at time `t` of the particle with label `0`. The expression is
defined for every real `t`; the results of this module concern `0 < t < s.expiry`. -/
def heatSize (s : Start) (t : ℝ) :=
  -Slow.baseD Slow.ver (solution s).H (t,particle s t)

/-- Passage to the limit of a lower bound for one stage: if `0 < t < s.expiry` and
`R ≤ (s.run j).central t + 2·allotted (s.run j).i` for some stage `j`, then
`R - 2 ≤ heatSize s t`. -/
lemma carry_lower {j : ℕ} {R : ℝ} (o : t ∈ Ioo 0 s.expiry)
    (a : R ≤ (s.run j).central t + 2*allotted (s.run j).i) : R-2 ≤ heatSize s t := by
  obtain ⟨T,u,w⟩ := exists_between o.2
  have i := vertical_at w (o.1.trans u) (show t ∈ Ioo 0 T from ⟨o.1,u⟩)
  let z : Time T := ⟨t,o.1.le,u.le⟩
  have q : clampTime (o.1.trans u) t = z := clamp_eq _ z
  rw [q] at i
  apply le_trans _ i.symm.le
  apply ge_of_tendsto (vertical_lim w z)
  filter_upwards [eventually_ge_atTop j] with n h
  apply le_trans _ (central (s.run n) (s.within w n) z).symm.le
  change R-2 ≤ (s.run n).central t
  linarith only [a.trans (Start.carry (s:=s) h o.1.le o.2),allotted_le (s.run n).i]

/-- Every time `t` with `τ_k ≤ t < s.expiry` lies between two consecutive starting times from the
`k`-th on: there is `j ≥ k` with `τ_j ≤ t < τ_{j+1}`, where `τ_n = s.stamp n`. -/
lemma interval (s : Start) {k : ℕ} (a : s.stamp k ≤ t) (b : t<s.expiry) :
    ∃ j : ℕ, k ≤ j ∧ s.stamp j ≤ t ∧ t < s.stamp (j+1) := by
  have h := (s.covered b).exists
  let i := Nat.find h
  have y : t < s.stamp i := Nat.find_spec h
  have l : k < i := s.rising.lt_iff_lt.mp (a.trans_lt y)
  refine ⟨i-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
  exact le_of_not_gt (Nat.find_min h (by change i-1 < i;omega))

/-- Let `0 < t < s.expiry` and `τ_j ≤ t < τ_{j+1}`. Then there is a stage `k ≥ j` (namely `j` or
`j+1`), with cycle parameters `δ_k`, `g_k`, `G_k = g_k²`, such that
`G_k/64 - 2 ≤ heatSize s t` and `1/10000 ≤ δ_k·g_k·(s.expiry - t)`. If `t` is within
`1/(10000·δ_j·g_j)` of `τ_{j+1}` one takes `k = j+1` (by `Insertion.near_central`), otherwise
`k = j` (by `stays_high`). -/
lemma between {j : ℕ} (o : t ∈ Ioo 0 s.expiry) (a : s.stamp j ≤ t)
    (b : t < s.stamp (j+1)) :
    ∃ k : ℕ, j ≤ k ∧ (s.run k).c.G/64-2 ≤ heatSize s t ∧
      1/10000 ≤ (s.run k).c.δ*(s.run k).c.g*(s.expiry-t) := by
  by_cases h : (s.run j).c.δ*(s.run j).c.g*(s.stamp (j+1)-t) ≤ 1/10000
  · refine ⟨j+1,Nat.le_succ _,carry_lower (j:=j+1) o ((s.run j).add.near_central a b.le h),?_⟩
    have k : 1 ≤ (s.run (j+1)).c.δ*(s.run (j+1)).c.g*(s.stamp (j+1+1)-s.stamp (j+1)) :=
      (s.run (j+1)).add.delay
    apply le_trans (by norm_num : (1:ℝ)/10000≤1) (k.trans _)
    exact mul_le_mul_of_nonneg_left (sub_le_sub (s.interior _).le b.le)
      (mul_pos (s.run (j+1)).c.pos (s.run (j+1)).c.speed).le
  refine ⟨j,le_rfl,?_,(not_le.mp h).le.trans ?_⟩
  · have e := stays_high a o
    unfold heatSize
    linarith only [e,(s.run j).c.magnitude]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (s.interior _).le le_rfl)
    (mul_pos (s.run j).c.pos (s.run j).c.speed).le

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Start

/-- The inclinations `δ_k` of the cycles of the stages `s.run k` tend to `0` as `k → ∞`. -/
lemma angle_zero (s : Start) : Tendsto (fun k => (s.run k).c.δ) atTop (𝓝 0) :=
  squeeze_zero (fun k => (s.run k).c.pos.le) (fun k => (s.run k).slot.upper)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/5) (by norm_num)).comp
      s.horizon.late)

/-- For every real `M`, the inclinations `δ_k` of the stages satisfy `δ_k²·M ≤ (1/10000)²` for
all sufficiently large `k`. -/
lemma small_angle (s : Start) (M : ℝ) :
    ∀ᶠ k in atTop, (s.run k).c.δ^2 * M ≤ (1/10000:ℝ)^2 := by
  have h : Tendsto (fun k => (s.run k).c.δ^2*M) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0),zero_mul] using (s.angle_zero.pow 2).mul_const M
  exact (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<(1/10000)^2))).mono fun _ b => b.le

end Start

namespace Atlas

/-- An elementary inequality for a cycle `c` and reals `u`, `F`, `K`, `T`: if
`c.G/64 - 2 ≤ F`, `1/10000 ≤ δ·g·u`, `u² ≤ T²` and `δ²·64·(K + 2T²) ≤ (1/10000)²`, then
`K ≤ u²·F`. -/
lemma bound_square {u F K : ℝ} (a : c.G/64-2 ≤ F)
    (b : 1/10000 ≤ c.δ*c.g*u) (p : u^2 ≤ T^2)
    (h : c.δ^2 * (64*(K+2*T^2)) ≤ (1/10000:ℝ)^2) : K ≤ u^2*F := by
  have i : 64*(K+2*T^2) ≤ u^2*c.G := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos c.pos)
    apply h.trans
    rw [Cycle.G]
    exact (pow_le_pow_left₀ (by norm_num) b 2).trans_eq (by ring)
  linarith only [i,mul_le_mul_of_nonneg_left a (sq_nonneg u),p]

/-- The superquadratic rate at the limit time: with `S_* = s.expiry`,
`(S_* - t)²·heatSize s t → +∞` as `t ↑ S_*`. That is, minus the vertical temperature derivative
along the central particle path grows faster than any multiple of `(S_* - t)^(-2)`. -/
theorem superquadratic (s : Start) :
    Tendsto (fun t => (s.expiry-t)^2 * heatSize s t) (𝓝[<] s.expiry) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨n,h⟩ := eventually_atTop.1 (s.small_angle (64*(K+2*s.expiry^2)))
  filter_upwards [Ioo_mem_nhdsLT (s.interior n)] with t i
  obtain ⟨j,l,a,b⟩ := interval s i.1.le i.2
  have o : t ∈ Ioo 0 s.expiry := ⟨(s.run n).c.start.trans_lt i.1,i.2⟩
  obtain ⟨k,u,p,q⟩ := between o a b
  exact bound_square p q (pow_le_pow_left₀ (sub_nonneg.mpr o.2.le)
    (sub_le_self _ o.1.le) 2) (h k (l.trans u))

/-- As `t ↑ lifespan s` (from the left, `t < lifespan s`), the shifted time `t + (offset s).1`
tends to `s.expiry = lifespan s + (offset s).1` from the left. -/
lemma shift_limit (s : Start) :
    Tendsto (fun t => t+(offset s).1) (𝓝[<] (lifespan s)) (𝓝[<] s.expiry) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q := (show Tendsto (fun t => t) (𝓝[<] (lifespan s)) (𝓝 (lifespan s)) from
      nhdsWithin_le_nhds).add_const (offset s).1
    simpa only [lifespan,sub_add_cancel] using q
  filter_upwards [self_mem_nhdsWithin] with t h
  exact lt_sub_iff_add_lt.mp (show t < s.expiry-(offset s).1 from h)

/-- The superquadratic rate for the time- and space-shifted solution `flow s`: as
`t ↑ lifespan s`, the product of `(lifespan s - t)²` with minus the derivative in `x₂` of the
temperature of `flow s` at the point `(t, trajectory s t)` tends to `+∞`. This is
`superquadratic` transported by the translation `offset s`. -/
theorem fast_blowup (s : Start) :
    Tendsto (fun t => (lifespan s - t)^2 *
      (-Slow.baseD Slow.ver (flow s).H (t,trajectory s t))) (𝓝[<] (lifespan s)) atTop := by
  have k := shift_limit s
  apply ((superquadratic s).comp k).congr'
  refine Eventually.of_forall fun t => ?_
  change (s.expiry-(t+(offset s).1))^2*heatSize s (t+(offset s).1) =
    (lifespan s-t)^2 * (-fderiv ℝ (move (offset s) (solution s).H) (t,trajectory s t) _)
  rw [move_diff,move,on_chart,show s.expiry-(t+(offset s).1)=lifespan s-t by
    unfold lifespan; ring]
  rfl

end Atlas

end
end BoussinesqWholePlane.Fiber
