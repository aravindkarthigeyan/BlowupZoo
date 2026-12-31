/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Result

/-!
# Persistence of each large temperature gradient

Write `D_n(t) = (s.run n).central t` for minus the vertical temperature gradient of the `n`-th
stage at the central label `0`, and `τ_j`, `s_j`, `g_j`, `G_j = g_j²` for the starting time, end
time, speed and squared speed of the shear cycle of the `j`-th stage; `S_* = s.expiry = sup τ_j`.
`Start.lower` (in `Proof.Steps`) bounds `D_n` from below only at the isolated times `τ_j`. This
module strengthens it to all later times: `D_n(t) ≥ G_j/2 - 2` for `τ_j ≤ t < S_*` and `n ≥ j`,
passes to the limit solution, and deduces that minus the vertical temperature derivative tends
to `+∞` along the central trajectory as the time increases to the blowup time.

The mechanism is the sign of the incident wave. An insertion changes the central temperature
gradient by `η B k` (amplitude times temperature amplitude times covector) up to the error
`tolerance i`. Before `τ_j + 1/g_j` the second component of `η B k` is at most the early gain,
hence at most `quota i = 2^(-(i+5))`; from then until `s_j` the covector has `k₂ < 0`, so that
component is nonpositive. Since `2·quota i + 4·tolerance i ≤ allotted (i+1) - allotted i` with
`allotted i = 1 - 2^(-i)`, the quantity `D_n(t) + 2·allotted i_n` is nondecreasing in `n` for
`t ∈ [0, s_n]`; the total loss is at most `2`.

## Main results

* `Passage.negative`: `k₂ < 0` on `[τ + 1/g, s]` for a covector following a shear cycle.
* `Insertion.added_heat`: the second component of the principal change `η B k` of the central
  temperature gradient is at most `quota i` on `[0, s_j]`.
* `Insertion.preserve`: `D_j(t) + 2·allotted i ≤ D_{j+1}(t) + 2·allotted (i+1)` on `[0, s_j]`.
* `State.on_band`: `G/2 ≤ D(t)` throughout the cycle `[τ, s]` of a stage.
* `Start.preserve_at`: `G_j/2 ≤ D_n(t) + 2·allotted i_n`; `Start.lower_at`: `G_j/2 - 2 ≤ D_n(t)`;
  both for `j ≤ n` and `τ_j ≤ t < S_*`.
* `Converge.persistent`: the same lower bound for the limit profile on `[0, T]`, `T < S_*`.
* `Atlas.stays_high`, `Atlas.sustained`: the same lower bound for the Eulerian limit solution
  along the central trajectory, before and after the translation of space-time.
* `Atlas.blows_up`: minus the vertical temperature derivative of the translated solution tends
  to `+∞` along the central trajectory as `t ↑ lifespan s`.

Companion: "Persistence of each large temperature gradient" (page 75).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

/-- The second component of the covector is negative on the late part of a shear cycle: if the
covector path `m` (components `X`, `Y`) is a `Passage` of the cycle `c` along the scenes `σ`
(`c.stop ≤ T`, `m` is transported by `σ` on `[0, T]`, `(X, Y) = (1, 0)` at the starting time
`τ = c.t`, `σ` satisfies `Shearing c σ`, and the constants of `m` satisfy the budget
`M + H'·T ≤ δ·g`), then `m.Y t < 0` for every `t` with `τ + 1/g ≤ t ≤ c.stop`, where
`c.stop = τ + 3/(δρg)`. -/
lemma Passage.negative (p : Passage c σ m) (h : t ∈ Icc c.early c.stop) : m.Y t < 0 := by
  obtain ⟨x,i,rfl⟩ := c.onto (show t ∈ c.band from ⟨c.start_lt.le.trans h.1,h.2⟩)
  have k : c.δ*c.ρ ≤ x := c.strict.le_iff_le.mp (c.earlier.le.trans h.1)
  rw [← p.vertical,← p.window.localData.second]
  exact (p.window.localData.cov.vertical_sign x ⟨k,i.2⟩).1

/-- The second component of the principal temperature-gradient change
`liftHeat m e t = e·B(t)·(X(t), Y(t))` of a covector path `m` is at most `e` times the gradient
amplitude `m.gain t = |k|(t)·B(t)`, for every amplitude `e > 0` and every `t ∈ [0, T]`. -/
lemma liftHeat_above (u : 0<e) (h : t ∈ Icc 0 T) :
    (liftHeat m e t).2 ≤ e*m.gain t := by
  have a := m.pos t h
  have b : m.Y t ≤ m.length t := by
    have i := m.sq t
    rw [Return.Motion.mass] at i
    nlinarith [sq_nonneg (m.X t)]
  change e*m.B t*m.Y t ≤ e*(m.length t*m.B t)
  rw [mul_comm (m.length t),← mul_assoc]
  exact mul_le_mul_of_nonneg_left b (mul_pos u (m.positive t h)).le

namespace Insertion
variable (z : Insertion a)
/-- For an insertion `z` over the stage `a` and every time `t ∈ [0, a.endTime]` (up to the end of
the cycle of `a`), the second component of the principal change `z.beam.gradient z.e t` of the
central temperature gradient (`e` times the temperature amplitude times the covector, at the
label `0`) is at most `quota a.i = 2^(-(i+5))`. For `t ≤ τ + 1/g` this is the early gain bound
`Insertion.early_gain`; afterwards the component is nonpositive by `Passage.negative`. -/
lemma added_heat (t : Time a.endTime) : (z.beam.gradient z.e t).2 ≤ quota a.i := by
  rw [← z.beam.heat_eq]
  rcases le_total t.val a.c.early with h|h
  · apply (liftHeat_above z.entry.pos t.property).trans
    rw [z.beam.path_gain]
    exact z.early_gain t h
  have u := (a.active.passage z.beam z.res).negative ⟨h,t.property.2⟩
  exact (mul_nonpos_of_nonneg_of_nonpos
    (mul_pos z.entry.pos (z.beam.path.positive t t.property)).le u.le).trans (quota_pos _).le

/-- An insertion barely decreases minus the central vertical temperature gradient during the whole
old cycle: for an insertion `z` over the stage `a` and every `t ∈ [0, a.endTime]`,
`a.central t + 2·allotted a.i ≤ z.child.central t + 2·allotted z.child.i`, where `z.child` is the
next stage (of index `a.i + 1`) and `allotted i = 1 - 2^(-i)`. This extends
`Insertion.backward`, which covers only `t ∈ [0, τ]`, and is the step iterated in
`Start.preserve_at`. -/
lemma preserve (h : t ∈ Icc 0 a.endTime) :
    a.central t + 2*allotted a.i ≤ z.child.central t + 2*allotted z.child.i := by
  let v : Time a.endTime := ⟨t,h⟩
  have w := a.station.flow
  have eq := cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid h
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
  change -(track a.ht a.ι a.θ a.X t).g.2 + _ ≤
    -(track z.child.ht z.child.ι z.child.θ z.child.X t).g.2 + 2*allotted (a.i+1)
  linarith only [k,r,z.added_heat v,quota_pos a.i,show 0 < tolerance a.i from level_pos _ _ _]
end Insertion

/-- Throughout its shear cycle a stage has a large central temperature gradient: for every
`t ∈ a.c.band = [τ, a.c.stop]`, `G/2 ≤ a.central t`, where `G = g²` and `a.central t` is minus the
vertical temperature gradient of the stage at the label `0`. This follows from the dominance
bound `‖g + G·ν‖ ≤ δ^10·G` on the cycle and `L ≥ 9/10`; it extends `State.peak` from `t = τ`. -/
lemma State.on_band (a : State s) (h : t ∈ a.c.band) : a.c.G/2 ≤ a.central t := by
  obtain ⟨x,i,rfl⟩ := a.c.onto h
  have k : |(track a.ht a.ι a.θ a.X (a.c.clock x)).g.2 + a.c.G*a.c.L| ≤ a.c.δ^10*a.c.G :=
    (abs_snd _).trans (a.drive.heat x i)
  have u := pow_le_pow_of_le_one a.c.pos.le a.c.le (by decide : 1≤10)
  rw [pow_one] at u
  unfold central
  nlinarith [(abs_le.mp k).2,a.c.tiny,a.c.up,a.c.magnitude]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Start
variable (s : Start)

/-- Persistence with allowances at all later times: for `j ≤ n` and every `t` with
`τ_j ≤ t < S_*` (`τ_j = s.stamp j`, `S_* = s.expiry`),
`G_j/2 ≤ (s.run n).central t + 2·allotted i_n`, where `G_j = g_j²` belongs to the `j`-th stage
and `i_n` is the index of the `n`-th stage. Proved by induction on `n` from `State.on_band` and
`Insertion.preserve`, using that `S_*` is before the end of every cycle. -/
lemma preserve_at {j n : ℕ} (h : j≤n) (a : s.stamp j ≤ t) (b : t<s.expiry) :
    (s.run j).c.G/2 ≤ (s.run n).central t + 2*allotted (s.run n).i := by
  induction n,h using Nat.le_induction with
  | base =>
    exact ((s.run j).on_band ⟨a,(b.trans (s.after j)).le⟩).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (allotted_nn _)))
  | succ n h ih =>
    exact ih.trans ((s.run n).add.preserve
      ⟨(s.run j).c.start.trans a,(b.trans (s.after n)).le⟩)

/-- Persistence at all later times: for `j ≤ n` and every `t` with `τ_j ≤ t < S_*`, the `n`-th
stage satisfies `G_j/2 - 2 ≤ (s.run n).central t`, that is, minus its vertical temperature
gradient at the central label is at least `G_j/2 - 2`. This extends `Start.lower` from `t = τ_j`. -/
lemma lower_at {j n : ℕ} (h : j≤n) (a : s.stamp j ≤ t) (b : t<s.expiry) :
    (s.run j).c.G/2-2 ≤ (s.run n).central t := by
  linarith only [s.preserve_at h a b,allotted_le (s.run n).i]

end Start

/-- The persistent lower bound for the limit on `[0, T]`: if `T < S_* = s.expiry`, `z ∈ [0, T]`
and `τ_j = s.stamp j ≤ z`, then `G_j/2 - 2 ≤ vertical (profile b) z`, where `profile b` consists of
the limiting fields on `[0, T]` of the stages (`Converge.profile`) and `vertical` is minus the 2nd
component of `(adj F)ᵀ ∇θ` at the label `0`, with `F` the deformation gradient and `θ` the
temperature of these fields (`Converge.vertical`). Obtained from `Start.lower_at` for the stages
`i ≥ j` by the convergence `vertical_lim`. -/
theorem Converge.persistent (b : T<s.expiry) {j : ℕ} (z : Time T) (a : s.stamp j ≤ z.val) :
    (s.run j).c.G/2-2 ≤ vertical (profile b) z := by
  apply ge_of_tendsto (vertical_lim b z)
  filter_upwards [eventually_ge_atTop j] with i k
  exact (s.lower_at k a (z.property.2.trans_lt b)).trans
    (central (s.run i) (s.within b i) z).symm.le

namespace Atlas

/-- The persistent lower bound for the Eulerian limit solution along the central trajectory: for
every `t ∈ (0, S_*)` with `τ_j = s.stamp j ≤ t`,
`G_j/2 - 2 ≤ -∂₂θ(t, particle s t)`, where `θ = (solution s).H` is the temperature of the limit
solution, `∂₂` is the derivative in the vertical space variable and `particle s t` is the position
at time `t` of the central label `0`. -/
theorem stays_high {j : ℕ} (a : s.stamp j ≤ t) (o : t ∈ Ioo 0 s.expiry) :
    (s.run j).c.G/2-2 ≤ -Slow.baseD Slow.ver (solution s).H (t,particle s t) := by
  obtain ⟨T,u,w⟩ := exists_between o.2
  have i := vertical_at w (o.1.trans u) (show t ∈ Ioo 0 T from ⟨o.1,u⟩)
  have q : clampTime (o.1.trans u) t = (⟨t,o.1.le,u.le⟩ : Time T) :=
    clamp_eq _ ⟨_,o.1.le,u.le⟩
  rw [q] at i
  exact (Converge.persistent w _ a).trans i.symm.le

/-- The persistent lower bound after the translation of space-time by `offset s`: for every `t`
with `events s j ≤ t < lifespan s` (`events s j = τ_{j+1} - t₀` and `lifespan s = S_* - t₀`,
where `t₀ = τ_1/2` is the time component of `offset s`),
`G_{j+1}/2 - 2 ≤ -∂₂θ(t, trajectory s t)`, where `θ = (flow s).H` is the temperature of the
translated solution, `G_{j+1}` is the squared speed of the cycle of the stage `j + 1` and
`trajectory s` is the translated central trajectory. -/
theorem sustained {j : ℕ} (a : events s j ≤ t) (b : t < lifespan s) :
    (s.run (j+1)).c.G/2-2 ≤
      -Slow.baseD Slow.ver (flow s).H (t,trajectory s t) := by
  have g : s.stamp (j+1) ≤ t+(offset s).1 := sub_le_iff_le_add.mp a
  change _ ≤ -fderiv ℝ (move (offset s) (solution s).H) _ _
  rw [move_diff,move,on_chart]
  exact stays_high g ⟨(s.stamp_pos j).trans_le g,lt_sub_iff_add_lt.mp b⟩

/-- Blowup of the temperature gradient along the central trajectory, as a full one-sided limit:
for every `s : Start`, `-∂₂θ(t, trajectory s t) → +∞` as `t` increases to `lifespan s`, where
`θ = (flow s).H` is the temperature of the translated limit solution and `∂₂` is the derivative
in the vertical space variable. The limit is taken over all `t < lifespan s`, not only along the
times `events s j`; it follows from `sustained` and `Start.peak_growth` (`G_j/2 - 2 → ∞`). -/
theorem blows_up (s : Start) :
    Tendsto (fun t => -Slow.baseD Slow.ver (flow s).H (t,trajectory s t))
      (𝓝[<] (lifespan s)) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro M
  obtain ⟨j,h⟩ := ((s.peak_growth.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop M).exists
  filter_upwards [Ioo_mem_nhdsLT (event_window s j).2] with t i
  exact h.trans (sustained i.1.le i.2)

end Atlas

end
end BoussinesqWholePlane.Fiber
