/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Fixed

/-! # Velocity gradient and vorticity at the origin

This module proves the statements about the velocity gradient of the constructed solution at the
central particle (companion, "An oscillatory velocity gradient", "A different division of time for
the velocity", "A transverse component of the velocity gradient" and "An interval of large positive
vorticity"). The limit velocity gradient `M(t)` is compared with the central velocity gradient
`M_n(t)` of stage `n` plus the rank-one change `(η A/|k|²) k^⊥ ⊗ k` of the wave inserted at that
stage, with error at most `1` up to the next early time. A linear functional of the first row that
annihilates the rank-one term shows that `‖M(t)‖ → ∞`; the vorticity of the rank-one term vanishes
at each return time and is large and positive on an interval before it, so the vorticity is
unbounded above and below and is not integrable in time.

Matrices are `Quad ℝ`, stored by rows `((∂₁u, ∂₂u), (∂₁v, ∂₂v))`, with the norm equal to the
maximum of the absolute entries. Throughout, `τ_n`, `g_n`, `δ_n` are the start time, speed and
inclination of the cycle of stage `n`, and `S_* = s.expiry`.

## Main definitions

* `State.matrix`, `Atlas.actual`, `Atlas.gradientU`: the velocity gradient at the central label of
  a stage, of the limit solution on the central particle, and of a quadruple of fields.
* `Vortex.probe`, `Vortex.spin`: the transverse functional and the scalar vorticity of a matrix.
* `Start.onset`, `Atlas.rises`, `Atlas.drops`, `Atlas.vorticity`: the early times, the ends of the
  shifted pulse intervals and the vorticity of the shifted solution at the origin.

## Main results

* `Atlas.next_matrix`: `‖M(t) - (M_n(t) + gust)‖ ≤ 1` for `0 < t ≤ τ_{n+1} + 1/g_{n+1}`.
* `Atlas.velocity_blowup`: the velocity gradient at the origin tends to infinity at the terminal
  time.
* `Atlas.negative_sequence`, `Atlas.quiet_events`: at the return times the vorticity tends to `-∞`
  and the scaled velocity gradient tends to `0`.
* `Atlas.positive_sequence`, `Atlas.strong_pulses`: at the times `rises s n` the vorticity and the
  scaled vorticity tend to `+∞`.
* `Atlas.infinite_vorticity`: the vorticity at the origin is not integrable on `(0, lifespan s)`.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace State

/-- The velocity gradient of the stage `a` at the central label `0`, as a function of real time: the
component `M = F_t · adj F` of the scene `track a.ht a.ι a.θ a.X t`, i.e. of the scene at label `0`
and at the time `t` clamped to `[0, a.T]`. It is a 2×2 matrix stored by rows, the rows being the
physical gradients of the two velocity components. -/
def matrix (a : State s) (t : ℝ) := (track a.ht a.ι a.θ a.X t).M

end State

namespace Converge

/-- The physical velocity gradient at the label `0` and time `z ∈ [0, T]` of a family `f` of scalar
fields on `ℝ² × [0, T]` indexed by `Piece` (displacement `d₁, d₂`, velocity `v₁, v₂`, acceleration
`a₁, a₂` and temperature `temp`): the component `M` of the scene of the path `body f` with
temperature `f temp` and the identity embedding of the plane, that is `D(v₁, v₂) · adj (I + D(d₁,
d₂))` at `(0, z)`. -/
def matrix (f : Piece → Scalar T) (z : Time T) :=
  (atPath idP (f temp) (body f) 0 z).M

/-- The map `(A, B) ↦ B · adj (I + A)` on pairs of real 2×2 matrices is continuous. -/
private lemma spatial_cont : Continuous (fun p : Quad ℝ × Quad ℝ => spatial (unit+p.1) p.2) := by
  simp only [spatial,product,times,pair,turn,cof,Prod.fst_add,Prod.snd_add]
  fun_prop

/-- The pair `(D(d₁, d₂), D(v₁, v₂))` of real 2×2 matrices at the label `0` and time `z`: the label
gradients of the displacement components and of the velocity components of the family `f`, stored by
rows. -/
def traces (f : Piece → Scalar T) (z : Time T) :=
  (entries (D idP (f d₁,f d₂)) 0 z,entries (D idP (f v₁,f v₂)) 0 z)

/-- The map `(A, B) ↦ B · adj (I + A)` on pairs of real 2×2 matrices (`spatial (unit + A) B`), which
turns the label gradients `A` of the displacement and `B` of the velocity into the physical velocity
gradient. -/
def evaluatePair (p : Quad ℝ × Quad ℝ) := spatial (unit+p.1) p.2

/-- The central velocity gradient is a fixed function of the label gradients of displacement and
velocity: `matrix f z = evaluatePair (traces f z)` for every family `f` and time `z ∈ [0, T]`. -/
lemma matrix_traces (f : Piece → Scalar T) (z : Time T) :
    matrix f z = evaluatePair (traces f z) := by
  change spatial (entries (unit+D idP (f d₁,f d₂)) 0 z) _ = _
  rw [entries_add]
  rfl

/-- If, for every piece `h` and direction `v`, the directional derivatives `column v (a i h)` at the
label `0` and time `z` converge to that of `f h` as `i → ∞`, then the central velocity gradients
converge: `matrix (a i) z → matrix f z`. -/
private lemma matrix_cont {a : ℕ → Piece → Scalar T} {f : Piece → Scalar T} (z : Time T)
    (k : ∀ h v, Tendsto (fun i => column v (a i h) 0 z) atTop (𝓝 (column v (f h) 0 z))) :
    Tendsto (fun i => matrix (a i) z) atTop (𝓝 (matrix f z)) := by
  have r (h q : Piece) :
      Tendsto (fun i => entries (D idP (a i h,a i q)) 0 z)
        atTop (𝓝 (entries (D idP (f h,f q)) 0 z)) :=
    ((k h ex).prodMk_nhds (k h ey)).prodMk_nhds ((k q ex).prodMk_nhds (k q ey))
  have w : Tendsto (fun i => traces (a i) z) atTop (𝓝 (traces f z)) :=
    (r d₁ d₂).prodMk_nhds (r v₁ v₂)
  have e : Continuous evaluatePair := spatial_cont
  simp only [matrix_traces]
  exact (e.tendsto _).comp w

/-- For `T < S_* = s.expiry` and `z ∈ [0, T]`, the central velocity gradients of the stages
restricted to the physical plane and to `[0, T]` (`stage b i`) converge as `i → ∞` to that of the
limit profile: `matrix (stage b i) z → matrix (profile b) z`. -/
lemma matrix_lim (b : T<s.expiry) (z : Time T) :
    Tendsto (fun i => matrix (stage b i) z) atTop (𝓝 (matrix (profile b) z)) :=
  matrix_cont z fun h v => ((timeEval z).continuous.tendsto _).comp (slope b h v 0)

/-- Restriction to the physical plane does not change the central velocity gradient. Let `X` be a
body on the label space `P` (a real normed space) that is `Nice`, i.e. the six scalar components of
its displacement, velocity and acceleration are `C^∞` maps `P → C([0, T], ℝ)`; let `ι` be a
continuous linear map of the plane into `P` and `θ` a temperature field. Then for every `z ∈ [0, T]`
the scene of the restricted pair `(physical ι θ, restrictB ι X)` with the identity embedding has, at
the label `0`, the same component `M` as the scene of `(θ, X)` with the embedding `ι`. -/
lemma physical_M {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Body P T} {θ : Field P T} (v : Nice X) (ι : Hom Plane P) (z : Time T) :
    (atPath idP (physical ι θ) (restrictB ι X) 0 z).M = (atPath ι θ X 0 z).M := by
  have h := v.b
  have e : D idP (restrictV ι X.2.1) = restrictM ι (D ι X.2.1) :=
    Prod.ext (Prod.ext (physical_col h.x ex) (physical_col h.x ey))
      (Prod.ext (physical_col h.y ex) (physical_col h.y ey))
  change spatial (entries (frame idP (restrictV ι X.1)) 0 z)
    (entries (D idP (restrictV ι X.2.1)) 0 z) = _
  rw [e,physical_frame v.a]
  change (atPath ι θ X (ι 0) z).M = _
  rw [map_zero]

/-- For a stage `a` and a time `T ≤ a.T`, the central velocity gradient of the stage cut to `[0, T]`
and restricted to the physical plane equals `a.matrix z` at every time `z ∈ [0, T]`. -/
lemma center_M (a : State s) (k : T≤a.T) (z : Time T) :
    (atPath idP (physical a.ι (cut k a.θ)) (restrictB a.ι (cutB k a.X)) 0 z).M =
      a.matrix z := by
  have u := a.station.flow
  rw [physical_M (u.energy.nice.cut _),cut_atPath _ u.energy.nice u.heat.smooth]
  exact congrArg Scene.M (track_eq a.ht a.ι a.θ a.X (toTime k z)).symm

end Converge

namespace Atlas

/-- The spatial velocity gradient of the fields `w` at the space-time point `z`, as a 2×2 matrix
stored by rows: `((∂₁U, ∂₂U), (∂₁V, ∂₂V))`, where `(U, V)` is the velocity. The gradients are
`Atlas.grad`, which is `0` where the component is not differentiable. -/
def gradientU (w : Limit.Fields) (z : ST) : Quad ℝ :=
  (grad w.U z,grad w.V z)

/-- The velocity gradient of the constructed solution `solution s` at the position of the particle
with label `0`: `actual s t = gradientU (solution s) (t, particle s t)`. It is defined for all real
`t`; the statements of this file about it concern `0 < t < S_* = s.expiry`. -/
def actual (s : Start) (t : ℝ) : Quad ℝ := gradientU (solution s) (t,particle s t)

/-- For `0 < t < T < S_* = s.expiry`, the Eulerian velocity gradient on the central particle is the
central velocity gradient of the limit profile on `[0, T]`: `actual s t = Converge.matrix (profile
a) t` (the time is written `clampTime ht t`, which is `t` here). -/
lemma matrix_at (a : T<s.expiry) (ht : 0<T) (b : t ∈ Ioo 0 T) :
    actual s t = Converge.matrix (profile a) (clampTime ht t) := by
  have k : (t,(0:Plane)) ∈ cylinder s.expiry := ⟨b.1,b.2.trans a⟩
  change (grad (value s v₁) (chart s (t,0)),grad (value s v₂) (chart s (t,0))) = _
  rw [grad_value v₁ k,grad_value v₂ k,J_on a ht b,grad_on a ht v₁ b,grad_on a ht v₂ b]
  rfl

/-- For `t ∈ (0, S_*)`, `S_* = s.expiry`, the central velocity gradients `M_n(t) = (s.run n).matrix
t` of the stages converge to the velocity gradient `actual s t` of the limit solution as `n → ∞`. -/
lemma actual_lim (o : t ∈ Ioo 0 s.expiry) :
    Tendsto (fun n => (s.run n).matrix t) atTop (𝓝 (actual s t)) := by
  obtain ⟨T,u,w⟩ := exists_between o.2
  let z : Time T := ⟨t,o.1.le,u.le⟩
  rw [matrix_at w (o.1.trans u) ⟨o.1,u⟩,show clampTime (o.1.trans u) t = z from clamp_eq _ z]
  apply (matrix_lim w z).congr'
  exact Eventually.of_forall fun i => center_M (s.run i) (s.within w i) z

/-- For every real `t`, the velocity gradient of the shifted solution `flow s` at the spatial origin
is that of `solution s` on the central particle at the shifted time: `gradientU (flow s) (t, 0) =
actual s (t + a)`, where `a = (offset s).1`. The proof uses that the central particle stays at the
origin of the shifted coordinates (`stationary`). -/
lemma moved_M (s : Start) (t : ℝ) :
    gradientU (flow s) (t,0) = actual s (t+(offset s).1) := by
  rw [←stationary s t]
  simp only [gradientU,actual,flow,translate,solution,grad,move_diff,move,on_chart]
  rfl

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

namespace Insertion
variable (z : Insertion a)

/-- For an insertion `z` over the stage `a` and `t ∈ [0, a.endTime]`, the central velocity gradient
`M'` of the child stage differs from the old one `M` plus the principal change of the wave by at
most the tolerance: `‖M'(t) - (M(t) + gust z.beam.path z.e t)‖ ≤ tolerance a.i`. Here `gust` is the
rank-one matrix `(e A/|k|²) k^⊥ ⊗ k` of the central ray and the norm is the maximum of the absolute
entries. -/
lemma new_matrix (k : t ∈ Icc 0 a.endTime) :
    ‖z.child.matrix t - (a.matrix t + gust z.beam.path z.e t)‖ ≤ tolerance a.i := by
  have w := a.station.flow
  have b := cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid k
  unfold State.matrix
  rw [←b]
  exact (z.go.coast t k).1

/-- Up to the early time of the old cycle an insertion changes the central velocity gradient very
little: for `0 ≤ t ≤ τ + 1/g` (`a.c.early`), `‖M'(t) - M(t)‖ + allotted a.i ≤ allotted z.child.i`,
where `M'` and `M` are the central velocity gradients of the child and of `a`, `allotted i = 1 -
2^(-i)` and the index of the child is `a.i + 1` (companion, "A different division of time for the
velocity"). -/
lemma early_matrix (o : 0≤t) (i : t≤a.c.early) :
    ‖z.child.matrix t-a.matrix t‖ + allotted a.i ≤ allotted z.child.i := by
  have k : t ∈ Icc 0 a.endTime := ⟨o,i.trans a.c.early_lt.le⟩
  let v : Time a.endTime := ⟨t,k⟩
  have w := a.station.flow
  have y : ‖z.child.matrix t-a.matrix t‖ ≤
      8*z.beam.gain z.e 0 v*a.endTime+tolerance a.i := by
    unfold State.matrix
    rw [←cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid k]
    change ‖(track a.pos a.extension z.heat z.Q v).M-
      (track a.pos a.ι a.temp a.path v).M‖ ≤ _
    rw [track_eq,track_eq]
    exact (z.go.change (p:=0) (a.real 0 v).speed).1
  have g := z.beam.gain_pos z.entry.pos 0 v
  have h : a.endTime ≤ 1/8 := a.slot.short
  have l : allotted a.i+2*quota a.i+4*tolerance a.i ≤ allotted (a.i+1) := a.plan.next_bound
  change _ ≤ allotted (a.i+1)
  linarith only [y,mul_le_mul_of_nonneg_left h g.le,z.early_gain v i,l,quota_pos a.i,
    show 0 < tolerance a.i from level_pos _ _ _]

end Insertion

namespace Start
variable (s : Start)

/-- The early time `t_n^e = τ_n + 1/g_n` of the shear cycle of the `n`-th stage (`Cycle.early`). -/
def onset (n : ℕ) := (s.run n).c.early

/-- The start of the `n`-th cycle precedes its early time: `τ_n < t_n^e`. -/
lemma above (n : ℕ) : s.stamp n < s.onset n := (s.run n).c.start_lt
/-- The next cycle starts after the early time of the `n`-th one: `t_n^e < τ_{n+1}`. -/
lemma below (n : ℕ) : s.onset n < s.stamp (n+1) := (s.run n).add.space.early
/-- The early times `t_n^e = s.onset n` are strictly increasing in `n`. -/
lemma onset_rising : StrictMono s.onset :=
  strictMono_nat_of_lt_succ fun n => (s.below n).trans (s.above (n+1))
/-- Every early time is before the limit time: `t_n^e < S_* = s.expiry`. -/
lemma onset_lt (n : ℕ) : s.onset n < s.expiry := (s.below n).trans (s.interior _)

/-- Accumulated change of the central velocity gradient before an early time: for `j ≤ n` and `0 ≤ t
≤ t_j^e`, `‖M_n(t) - M_j(t)‖ + allotted i_j ≤ allotted i_n`, where `M_k = (s.run k).matrix` and
`i_k` is the index of stage `k`. It is the sum of the bounds `Insertion.early_matrix` over the
stages from `j` to `n`. -/
lemma drift {j n : ℕ} (h : j≤n) (o : 0≤t) (i : t ≤ s.onset j) :
    ‖(s.run n).matrix t-(s.run j).matrix t‖ + allotted (s.run j).i ≤
      allotted (s.run n).i := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have u := (s.run n).add.early_matrix o (i.trans (s.onset_rising.monotone h))
    let M := fun k => (s.run k).matrix t
    change ‖M (n+1)-M n‖ + _ ≤ allotted (s.run (n+1)).i at u
    linarith only [norm_sub_le_norm_sub_add_norm_sub (M (n+1)) (M n) (M j),ih,u]

/-- The intervals between consecutive early times cover the final times: if `t_k^e ≤ t < S_*` then
there is `j ≥ k` with `t_j^e ≤ t < t_{j+1}^e`. -/
lemma locate {k : ℕ} (a : s.onset k ≤ t) (b : t<s.expiry) :
    ∃ j : ℕ, k ≤ j ∧ s.onset j ≤ t ∧ t < s.onset (j+1) := by
  have h : ∃ n, t < s.onset n := ((s.covered b).mono fun n i => i.trans (s.above n)).exists
  let i := Nat.find h
  have y : t < s.onset i := Nat.find_spec h
  have l : k < i := s.onset_rising.lt_iff_lt.mp (a.trans_lt y)
  refine ⟨i-1,by omega,?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]⟩
  exact le_of_not_gt (Nat.find_min h (by change i-1 < i;omega))

end Start

namespace Atlas

/-- For `t ∈ (0, S_*)` with `t ≤ t_n^e`, the limit velocity gradient on the central particle is
close to that of stage `n`: `‖actual s t - M_n(t)‖ + allotted i_n ≤ 1`, i.e. the distance is at most
`2^(-i_n)`, where `i_n` is the index of stage `n`. -/
lemma matrix_cost {n : ℕ} (o : t ∈ Ioo 0 s.expiry) (b : t ≤ s.onset n) :
    ‖actual s t-(s.run n).matrix t‖ + allotted (s.run n).i ≤ 1 := by
  apply le_of_tendsto (((actual_lim o).sub_const ((s.run n).matrix t)).norm.add_const _)
  filter_upwards [eventually_ge_atTop n] with j k
  exact (s.drift k o.1.le b).trans (allotted_le _)

/-- The signed principal formula at one retained insertion (companion, "A different division of time
for the velocity", the displayed bound for `M(t) - M_j(t)`): for `t ∈ (0, S_*)` with `t ≤
t_{n+1}^e`, `‖actual s t - (M_n(t) + gust)‖ ≤ 1`, where `gust = (η A/|k|²) k^⊥ ⊗ k` is the principal
change of the wave inserted at stage `n` (central ray of `(s.run n).add.beam`, amplitude `η = (s.run
n).add.e`). -/
lemma next_matrix {n : ℕ} (o : t ∈ Ioo 0 s.expiry) (b : t ≤ s.onset (n+1)) :
    ‖actual s t - ((s.run n).matrix t +
      gust (s.run n).add.beam.path (s.run n).add.e t)‖ ≤ 1 := by
  have h := matrix_cost o b
  let a := s.run n
  let z := a.add
  have j := z.new_matrix (show t ∈ Icc 0 a.endTime from ⟨o.1.le,(o.2.trans (s.after n)).le⟩)
  have l : allotted a.i+2*quota a.i+4*tolerance a.i ≤ allotted (a.i+1) := a.plan.next_bound
  apply (norm_sub_le_norm_sub_add_norm_sub _ (z.child.matrix t) _).trans
  change ‖actual s t-z.child.matrix t‖ + allotted (a.i+1) ≤ 1 at h
  linarith only [h,j,l,allotted_nn a.i,quota_pos a.i,show 0 < tolerance a.i from level_pos _ _ _]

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

namespace Vortex

/-- The linear functional `P(F) = (-δ Y) F₁₁ + (δ X) F₁₂` on real 2×2 matrices stored by rows: the
first row of `F` applied to `δ k^⊥`, where `k = (X, Y)` is the covector of the incident wave and
`k^⊥ = (-Y, X)`. It vanishes on every shear along `k` (`tangent`). -/
def probe (δ X Y : ℝ) (F : Quad ℝ) := (-δ*Y)*F.1.1 + (δ*X)*F.1.2

/-- The probe is additive in the matrix: `probe δ X Y (F + G) = probe δ X Y F + probe δ X Y G`. -/
lemma probe_add (δ X Y : ℝ) (F G : Quad ℝ) :
    probe δ X Y (F+G) = probe δ X Y F + probe δ X Y G := by
  simp only [probe,Prod.fst_add,Prod.snd_add]
  ring

/-- The probe of a difference: `probe δ X Y (F - G) = probe δ X Y F - probe δ X Y G`. -/
lemma probe_sub (δ X Y : ℝ) (F G : Quad ℝ) :
    probe δ X Y (F-G) = probe δ X Y F - probe δ X Y G := by
  simp only [probe,Prod.fst_sub,Prod.snd_sub]
  ring

/-- If `|δ X| ≤ 6` and `|δ Y| ≤ 6` then `|probe δ X Y F| ≤ 12 ‖F‖` for every real 2×2 matrix `F`,
the norm being the maximum of the absolute entries. -/
lemma probe_bound {δ X Y : ℝ} (x : |δ*X| ≤ 6) (y : |δ*Y| ≤ 6) (F : Quad ℝ) :
    |probe δ X Y F| ≤ 12*‖F‖ := by
  have a := mul_le_mul y ((abs_fst _).trans (le_max_left ‖F.1‖ ‖F.2‖)) (abs_nonneg F.1.1)
    (by norm_num : (0:ℝ)≤6)
  have b := mul_le_mul x ((abs_snd _).trans (le_max_left ‖F.1‖ ‖F.2‖)) (abs_nonneg F.1.2)
    (by norm_num : (0:ℝ)≤6)
  apply (abs_add_le _ _).trans
  rw [abs_mul,neg_mul,abs_neg,abs_mul (δ*X)]
  rw [Prod.norm_def F]
  apply (add_le_add a b).trans_eq
  ring

/-- The probe annihilates every shear along `k = (X, Y)`: `probe δ X Y (shear (X, Y) A) = 0` for all
real `δ`, `X`, `Y`, `A`, because the first row of `k^⊥ ⊗ k` is a multiple of `k` and `k · k^⊥ = 0`.
-/
lemma tangent (δ X Y A : ℝ) : probe δ X Y (shear (X,Y) A) = 0 := by
  simp only [probe,shear,outer,byScalar,perp]
  ring

/-- The probe of the model shear of the cycle `c`: if `δ ρ ≤ x` and `1/2 ≤ L X - δ Y` then `δ² g/3 ≤
probe δ X Y (g S(x))`, where `δ`, `L`, `ρ`, `g` belong to `c` and `S(x) = c.target x` is the model
shear matrix `(x/ρ) (L, -δ) ⊗ (δ, L)`. -/
lemma probe_model {x X Y : ℝ} (a : c.δ*c.ρ ≤ x) (b : 1/2 ≤ c.L*X-c.δ*Y) :
    c.δ^2*c.g/3 ≤ probe c.δ X Y (c.g • c.target x) := by
  have v : c.δ ≤ x/c.ρ := (le_div_iff₀ c.rt).mpr a
  have e : 1/3 ≤ c.L*(c.L*X-c.δ*Y) := by
    linarith only [mul_le_mul c.up b (by norm_num) c.low.le]
  have k := mul_le_mul v e (by norm_num) (c.pos.le.trans v)
  apply le_trans _ ((mul_le_mul_of_nonneg_left k (mul_pos c.pos c.speed).le).trans_eq ?_)
  · exact le_of_eq (by ring)
  simp only [probe,Cycle.target,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Lower bound for a matrix close to the model shear plus a shear along `k = (X, Y)`. Let `δ`, `L`,
`ρ`, `g` belong to the cycle `c`, and assume `δ ρ ≤ x`, `1/2 ≤ L X - δ Y`, `|δ X| ≤ 6` and `|δ Y| ≤
6`. If `‖F - g S(x)‖ ≤ δ¹⁰ g` with `S = c.target` and `‖N - (F + shear (X, Y) A)‖ ≤ 1` for some real
`A`, then `δ² g ≤ 100 (‖N‖ + 1)`. The amplitude `A` is arbitrary in size and sign. -/
lemma probe_lower {x X Y A : ℝ} {F N : Quad ℝ}
    (a : c.δ*c.ρ ≤ x) (b : 1/2 ≤ c.L*X-c.δ*Y)
    (u : |c.δ*X| ≤ 6) (v : |c.δ*Y| ≤ 6)
    (h : ‖F-c.g • c.target x‖ ≤ c.δ^10*c.g)
    (k : ‖N-(F+shear (X,Y) A)‖ ≤ 1) :
    c.δ^2*c.g ≤ 100*(‖N‖+1) := by
  have r := (abs_le.mp ((probe_bound u v _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤12)))).1
  have q := (abs_le.mp ((probe_bound u v _).trans
    (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ)≤12)))).1
  rw [probe_sub] at r
  rw [probe_sub,probe_add,tangent,add_zero] at q
  have w : c.δ^10 ≤ c.δ^3 := pow_le_pow_of_le_one c.pos.le c.le (by decide)
  linarith only [probe_model a b,r,q,(abs_le.mp (probe_bound u v N)).2,norm_nonneg N,
    mul_le_mul_of_nonneg_right w c.speed.le,
    mul_le_mul_of_nonneg_right c.tiny (mul_pos (sq_pos_of_pos c.pos) c.speed).le]

end Vortex

namespace Passage

/-- In a passage of the trajectory `m` through the cycle `c`, at every clock time `x ∈ [0, 3]` the
covector `(X, Y)` of `m` at the time `c.clock x` satisfies `1/2 ≤ L X - δ Y`, `|δ X| ≤ 6` and `|δ Y|
≤ 6`. -/
lemma transverse (p : Passage c σ m) {x : ℝ} (i : x ∈ Icc 0 3) :
    let X := m.X (c.clock x)
    let Y := m.Y (c.clock x)
    1/2 ≤ c.L*X-c.δ*Y ∧ |c.δ*X| ≤ 6 ∧ |c.δ*Y| ≤ 6 := by
  have u := abs_le.mp (p.horizontal_estimate i)
  have v := abs_le.mp (p.vertical_estimate i)
  have a := pow_le_pow_left₀ c.pos.le c.tiny 5
  have b := pow_le_pow_left₀ c.pos.le c.tiny 6
  have k := pow_le_pow_left₀ i.1 i.2 2
  have q := sq_nonneg x
  refine ⟨?_,?_,?_⟩
  · have y := (neg_le_neg a).trans u.1
    linarith only [mul_le_mul_of_nonneg_left y c.low.le,v.2,b,c.up,c.high]
  · rw [abs_mul,abs_of_pos c.pos]
    apply (mul_le_of_le_one_left (abs_nonneg _) c.le).trans
    exact abs_le.mpr (by constructor <;> linarith only [u.1,u.2,a,k,q])
  apply abs_le.mpr
  constructor <;> linarith only [v.1,v.2,b,mul_le_mul_of_nonneg_left k c.low.le,
    mul_nonneg c.low.le q,c.high]

/-- Let `p : Passage c σ m` and `d : Dominant c σ`, and let `t` lie between the early time `τ + 1/g`
and the end of the cycle `c`. Then every matrix `F` within distance `1` of `(σ t).M + gust m e t`
satisfies `δ² g ≤ 100 (‖F‖ + 1)`; the amplitude `e` is arbitrary (companion, "A transverse component
of the velocity gradient"). -/
lemma large (p : Passage c σ m) (d : Dominant c σ) (a : t ∈ Icc c.early c.stop)
    {F : Quad ℝ} (k : ‖F-((σ t).M+gust m e t)‖ ≤ 1) :
    c.δ^2*c.g ≤ 100*(‖F‖+1) := by
  obtain ⟨x,h,rfl⟩ := c.onto (show t ∈ c.band from ⟨c.start_lt.le.trans a.1,a.2⟩)
  obtain ⟨q,u,v⟩ := p.transverse h
  exact Vortex.probe_lower (c.strict.le_iff_le.mp (c.earlier.le.trans a.1)) q u v (d.vel x h) k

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

namespace Atlas

/-- Between consecutive early times the limit velocity gradient is large: for `t_n^e ≤ t ≤
t_{n+1}^e`, `δ_n² g_n ≤ 100 (‖actual s t‖ + 1)`, where `δ_n`, `g_n` are the inclination and the
speed of the cycle of stage `n`. -/
lemma matrix_lower {n : ℕ} (b : s.onset n ≤ t) (h : t ≤ s.onset (n+1)) :
    (s.run n).c.δ^2*(s.run n).c.g ≤ 100*(‖actual s t‖+1) := by
  have o : t ∈ Ioo 0 s.expiry :=
    ⟨((s.run n).c.start.trans_lt (s.above n)).trans_le b,h.trans_lt (s.onset_lt _)⟩
  have l : t ∈ Icc (s.run n).c.early (s.run n).c.stop := ⟨b,(o.2.trans (s.after n)).le⟩
  let a := s.run n
  have p := a.active.passage a.add.beam a.add.res
  have d : Dominant a.c (track a.pos a.ι a.temp a.path) := a.active.drive
  have w := a.station.flow
  have i := next_matrix o h
  unfold State.matrix at i
  rw [←cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid
    (show t ∈ Icc 0 a.endTime from ⟨o.1.le,l.2⟩)] at i
  exact p.large d l i

/-- The products `δ_n² g_n` of the squared inclination and the speed of the cycle of stage `n` tend
to infinity as `n → ∞`. -/
lemma incline_growth (s : Start) :
    Tendsto (fun n => (s.run n).c.δ^2*(s.run n).c.g) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨n,h⟩ := eventually_atTop.mp (s.grows.eventually_ge_atTop K)
  filter_upwards [eventually_ge_atTop (n+1)] with k q
  cases k with
  | zero => omega
  | succ k =>
    have b := (s.run k).add.space.gap
    let c := (s.run (k+1)).c
    exact (h k (by omega)).trans ((le_mul_of_one_le_left (s.run k).c.speed.le
      (by norm_num : (1:ℝ)≤100)).trans (b.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one c.pos.le c.le (by decide : 2≤16)) c.speed.le)))

/-- The velocity gradient of the constructed solution on the central particle blows up at the limit
time: `‖actual s t‖ → ∞` as `t ↑ S_* = s.expiry` (maximum of the absolute entries). -/
theorem gradient_grows (s : Start) :
    Tendsto (fun t => ‖actual s t‖) (𝓝[<] s.expiry) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  obtain ⟨n,h⟩ := eventually_atTop.mp ((incline_growth s).eventually_ge_atTop (100*(K+1)))
  filter_upwards [Ioo_mem_nhdsLT (s.onset_lt n)] with t q
  obtain ⟨k,a,u,v⟩ := s.locate q.1.le q.2
  linarith only [(h k a).trans (matrix_lower u v.le)]

/-- Blowup of the velocity gradient at the origin for the shifted solution: `‖∇u(t, 0)‖ → ∞` as `t ↑
lifespan s`, where `∇u = gradientU (flow s)` and the norm is the maximum of the absolute entries.
It supplies the velocity-gradient limit in the final statements of `Proof/Origin.lean`,
`Proof/Solution.lean`, `Proof/Embedding.lean` and `Proof/Sobolev.lean`. -/
theorem velocity_blowup (s : Start) :
    Tendsto (fun t => ‖gradientU (flow s) (t,0)‖) (𝓝[<] (lifespan s)) atTop :=
  ((gradient_grows s).comp (shift_limit s)).congr'
    (Eventually.of_forall fun t => congrArg norm (moved_M s t).symm)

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

namespace Passage
variable (p : Passage c σ m) (v : Reentry c j σ m e)
include p v

/-- For a passage `p : Passage c σ m` with return `v : Reentry c j σ m e`, the first covector
component at the return time `τ' = j.t` satisfies `X(τ') ≤ -2/5`. -/
lemma back_x : m.X j.t ≤ -(2/5) := by
  have i : j.t ∈ Icc (c.clock 1) j.t :=
    ⟨(c.strict.monotone (by norm_num : (1:ℝ) ≤ 6/5)).trans (p.later v),le_rfl⟩
  have k := m.pos _ (p.real_time v i)
  rw [(div_eq_iff k.ne').mp v.first]
  linarith only [mul_le_mul_of_nonneg_right v.lo k.le,v.size.1]

/-- For a passage with return (`p`, `v`): if `t ≤ τ' = j.t` and `δ g (τ' - t) ≤ 10⁻⁴`, with `δ`, `g`
those of `c`, then the first covector component satisfies `X(t) ≤ -1/4`. -/
lemma back_slope (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t ≤ j.t) : m.X t ≤ -(1/4) := by
  obtain ⟨x,i,hx⟩ := c.onto (show t ∈ c.band from
    ⟨c.zero.ge.trans ((c.strict.monotone zero_le_one).trans (p.close v h a).1),
      (p.close v h a).2⟩)
  obtain ⟨r,k,hr⟩ := c.onto (show j.t ∈ c.band from
    ⟨c.start_lt.le.trans v.early.le,v.late.le.trans (c.strict.monotone (by norm_num))⟩)
  have u := p.horizontal_estimate i
  have l := p.horizontal_estimate k
  rw [hx] at u
  rw [hr] at l
  have q : r-x = c.frequency*(j.t-t) := by
    rw [←hx,←hr,Cycle.clock,Cycle.clock,add_sub_add_left_eq_sub,←sub_div,
      mul_div_cancel₀ _ c.freq_pos.ne']
  have b : r-x ≤ 1/10000 := by
    rw [q]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right c.pos.le c.rt_high) c.speed.le)
      (sub_nonneg.mpr a)).trans h
  have z := mul_le_mul b (add_le_add k.2 i.2) (add_nonneg k.1 i.1) (by norm_num)
  linarith only [z,(abs_le.mp u).2,(abs_le.mp l).1,p.back_x v,pow_le_pow_left₀ c.pos.le c.tiny 5]

/-- For a passage with return (`p`, `v`): if `t ≤ τ' = j.t` and `δ g (τ' - t) ≤ 10⁻⁴` then `e X(t)
B(t) ≤ -δ G'/64`, where `G' = j.G`. The left side is the time derivative of `e A`. -/
lemma descent (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t ≤ j.t) :
    e*(m.X t*m.B t) ≤ -(c.δ*j.G)/64 := by
  have b := p.bbig v h a
  have y := p.real_time v ⟨(p.close v h a).1,a⟩
  have k := mul_pos v.pos (m.positive t y)
  linarith only [b,mul_le_mul_of_nonneg_right (p.back_slope v h a) k.le]

/-- For a passage with return (`p`, `v`): if `t < τ' = j.t` and `δ g (τ' - t) ≤ 10⁻⁴` then `δ G' (τ'
- t)/64 ≤ e A(t)`, where `G' = j.G`. It follows from `descent` and `A(τ') = 0` by the mean value
theorem. -/
lemma impulse (h : c.δ*c.g*(j.t-t) ≤ 1/10000) (a : t < j.t) :
    (c.δ*j.G)*(j.t-t)/64 ≤ e*m.A t := by
  have u (x : ℝ) (b : x ∈ Icc t j.t) :
      HasDerivAt (fun y => e*m.A y) (e*(m.X x*m.B x)) x :=
    (m.da _ (p.real_time v ⟨(p.close v h a.le).1.trans b.1,b.2⟩)).const_mul e
  obtain ⟨x,b,k⟩ := exists_hasDerivAt_eq_slope (fun y => e*m.A y)
    (fun y => e*(m.X y*m.B y)) a (fun y i => (u y i).continuousAt.continuousWithinAt)
    (fun y i => u y (Ioo_subset_Icc_self i))
  have w : c.δ*c.g*(j.t-x) ≤ 1/10000 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left b.1.le _) (mul_pos c.pos c.speed).le).trans h
  have i := p.descent v w b.2.le
  rw [k,v.turn,mul_zero,zero_sub,div_le_iff₀ (sub_pos.mpr a)] at i
  linarith only [i]

end Passage

namespace Vortex

/-- The left end `L^* = τ' - 1/(10000 δ g)` of the pulse interval before the return time `τ' = j.t`,
with `δ`, `g` those of the old cycle `c`. -/
def left (c j : Cycle) := j.t - (1/10000)/(c.δ*c.g)
/-- The right end `R^* = τ' - 1/(20000 δ g)` of the pulse interval before the return time `τ' =
j.t`, with `δ`, `g` those of the old cycle `c`. -/
def right (c j : Cycle) := j.t - (1/20000)/(c.δ*c.g)
/-- The pulse interval `[L^*, R^*] = [left c j, right c j]`, on which the vorticity of the inserted
wave is large and positive (`crest`). -/
def pulse (c j : Cycle) := Icc (left c j) (right c j)

/-- The pulse interval ends before the return time: `right c j < j.t`. -/
lemma before (c j : Cycle) : right c j < j.t :=
  sub_lt_self _ (div_pos (by norm_num) (mul_pos c.pos c.speed))

/-- The length of the pulse interval: `(R^* - L^*) δ g = 1/20000`, with `δ`, `g` those of `c`. -/
lemma width (c j : Cycle) : (right c j-left c j)*(c.δ*c.g) = 1/20000 := by
  rw [right,left,sub_sub_sub_cancel_left,←sub_div,div_mul_cancel₀ _ (mul_pos c.pos c.speed).ne']
  norm_num

/-- The pulse interval is nondegenerate: `left c j < right c j`. -/
lemma spans (c j : Cycle) : left c j < right c j := by
  apply sub_lt_sub_left
  exact div_lt_div_of_pos_right (by norm_num) (mul_pos c.pos c.speed)

/-- For `t` in the pulse interval of `c`, `j`: `1/20000 ≤ δ g (j.t - t) ≤ 1/10000` and `t < j.t`,
with `δ`, `g` those of `c`. -/
lemma near (k : t ∈ pulse c j) :
    1/20000 ≤ c.δ*c.g*(j.t-t) ∧ c.δ*c.g*(j.t-t) ≤ 1/10000 ∧ t<j.t := by
  have a := mul_pos c.pos c.speed
  rw [mul_comm (c.δ*c.g),← div_le_iff₀ a,← le_div_iff₀ a]
  exact ⟨le_sub_comm.mpr k.2,sub_le_comm.mpr k.1,k.2.trans_lt (before c j)⟩

/-- For a passage `p : Passage c σ m` with return `v : Reentry c j σ m e`, the pulse interval lies
in the time interval `c.band` of the old cycle. -/
lemma in_band (p : Passage c σ m) (v : Reentry c j σ m e) (k : t ∈ pulse c j) :
    t ∈ c.band := by
  have h := p.close v (near k).2.1 (near k).2.2.le
  exact ⟨c.zero.ge.trans ((c.strict.monotone zero_le_one).trans h.1),h.2⟩

/-- For a passage with return (`p`, `v`) and separated cycles `Spaced c j`, the amplitude of the
wave is large on the pulse interval: `2 j.g ≤ e A(t)` for `t ∈ pulse c j`. -/
lemma charge (p : Passage c σ m) (v : Reentry c j σ m e) (z : Spaced c j)
    (k : t ∈ pulse c j) : 2*j.g ≤ e*m.A t := by
  obtain ⟨a,b,d⟩ := near k
  have i := mul_le_mul_of_nonneg_right (p.impulse v b d) c.speed.le
  have q : 2560000*c.g ≤ j.g := by
    have u := pow_le_pow_of_le_one j.pos.le j.le (by decide : 2≤16)
    linarith only [z.gap,mul_le_mul_of_nonneg_right
      (u.trans (pow_le_pow_left₀ j.pos.le j.tiny 2)) j.speed.le,j.speed]
  apply le_of_mul_le_mul_right _ c.speed
  have h := mul_le_mul_of_nonneg_right a j.magnitude.le
  unfold Cycle.G at i h
  linarith only [mul_le_mul_of_nonneg_right q j.speed.le,i,h]

end Vortex

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

namespace Vortex

/-- The scalar vorticity `ω(F) = F₂₁ - F₁₂` of a real 2×2 matrix stored by rows; for a velocity
gradient `((∂₁u, ∂₂u), (∂₁v, ∂₂v))` it is `∂₁v - ∂₂u`. -/
def spin (F : Quad ℝ) := F.2.1-F.1.2

/-- The vorticity is additive: `spin (F + G) = spin F + spin G`. -/
lemma spin_add (F G : Quad ℝ) : spin (F+G) = spin F + spin G := by
  simp only [spin,Prod.fst_add,Prod.snd_add]
  ring

/-- The vorticity of a difference: `spin (F - G) = spin F - spin G`. -/
lemma spin_sub (F G : Quad ℝ) : spin (F-G) = spin F - spin G := by
  simp only [spin,Prod.fst_sub,Prod.snd_sub]
  ring

/-- `|spin F| ≤ 2 ‖F‖` for every real 2×2 matrix `F` (maximum of the absolute entries). -/
lemma spin_bound (F : Quad ℝ) : |spin F| ≤ 2*‖F‖ := by
  have a := (abs_fst F.2).trans (le_max_right ‖F.1‖ ‖F.2‖)
  have b := (abs_snd F.1).trans (le_max_left ‖F.1‖ ‖F.2‖)
  exact (abs_sub _ _).trans ((add_le_add a b).trans_eq (by rw [two_mul];rfl))

/-- For `t ∈ [0, T]`, where the covector of `m` does not vanish, the vorticity of the rank-one
change is the amplitude: `spin (gust m e t) = e A(t)`. -/
lemma spin_gust (a : t ∈ Icc 0 T) : spin (gust m e t) = e*m.A t := by
  rw [spin,gust,shear_entries]
  dsimp only
  rw [sub_neg_eq_add,← add_div,div_eq_iff (m.nz _ a).ne']
  ring

/-- Under `Reentry c j σ m e` the rank-one change vanishes at the return time: `gust m e j.t = 0`,
because `A(j.t) = 0`. -/
lemma gust_turn (v : Reentry c j σ m e) : gust m e j.t = 0 := by
  simp [gust,v.turn,shear,outer,byScalar]

/-- The vorticity of the model shear of the cycle `c`: `spin (g S(x)) = -g x/ρ`, with `S =
c.target`. -/
lemma model_spin (c : Cycle) (x : ℝ) : spin (c.g • c.target x) = -(c.g*(x/c.ρ)) := by
  simp only [spin,Cycle.target,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -c.g*(x/c.ρ) * c.circle

/-- Under `Dominant c σ` the velocity gradient of the scene satisfies `‖M(t)‖ ≤ 5 g` for every time
`t` in `c.band`. -/
lemma base_size (d : Dominant c σ) (a : t ∈ c.band) : ‖(σ t).M‖ ≤ 5*c.g := by
  obtain ⟨x,h,rfl⟩ := c.onto a
  apply (norm_le_norm_sub_add _ (c.g • c.target x)).trans
  have h' := d.vel x h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos c.speed]
  linarith only [h',mul_le_mul_of_nonneg_right (pow_le_one₀ c.pos.le c.le (n:=10)) c.speed.le,
    mul_le_mul_of_nonneg_left (c.target_le _ h) c.speed.le]

/-- For a passage `p : Passage c σ m` with return `v : Reentry c j σ m e` and `Dominant c σ`, the
vorticity of the scene at the return time `τ' = j.t` satisfies `spin M(τ') ≤ -g`, with `g = c.g`. -/
lemma back (p : Passage c σ m) (v : Reentry c j σ m e) (d : Dominant c σ) :
    spin (σ j.t).M ≤ -c.g := by
  have a : j.t ∈ c.band :=
    ⟨c.start_lt.le.trans v.early.le,v.late.le.trans (c.strict.monotone (by norm_num))⟩
  obtain ⟨x,h,k⟩ := c.onto a
  have e : (6:ℝ)/5 ≤ x/c.ρ := by
    rw [le_div_iff₀ c.rt]
    apply (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤6/5) c.rt_high).trans
    exact c.strict.le_iff_le.mp ((p.later v).trans_eq k.symm)
  have i := (abs_le.mp ((spin_bound _).trans
    (mul_le_mul_of_nonneg_left (d.vel x h) (by norm_num : (0:ℝ)≤2)))).2
  rw [spin_sub,model_spin,k] at i
  linarith only [i,mul_le_mul_of_nonneg_left e c.speed.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.pos.le c.tiny 10) c.speed.le,c.speed]

/-- The trough at the return time (companion, "Vorticity at the return"): for a passage with return
(`p`, `v`) and `Dominant c σ`, every matrix `F` within distance `1` of `(σ τ').M + gust m e τ'`, `τ'
= j.t`, satisfies `spin F ≤ 2 - g` and `‖F‖ ≤ 5 g + 1`, with `g = c.g`. -/
lemma trough (p : Passage c σ m) (v : Reentry c j σ m e) (d : Dominant c σ)
    {F : Quad ℝ} (k : ‖F-((σ j.t).M + gust m e j.t)‖ ≤ 1) :
    spin F ≤ 2-c.g ∧ ‖F‖ ≤ 5*c.g+1 := by
  rw [gust_turn v,add_zero] at k
  constructor
  · have i := (abs_le.mp ((spin_bound _).trans
      (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ)≤2)))).2
    rw [spin_sub] at i
    linarith only [i,back p v d]
  apply (norm_le_norm_sub_add _ (σ j.t).M).trans
  rw [add_comm (5*c.g)]
  exact add_le_add k (base_size d
    ⟨c.start_lt.le.trans v.early.le,v.late.le.trans (c.strict.monotone (by norm_num))⟩)

/-- The crest on the pulse interval (companion, "An interval of large positive vorticity"): for a
passage with return (`p`, `v`), separated cycles `Spaced c j` and `Dominant c σ`, if `t ∈ pulse c j`
then every matrix `F` within distance `1` of `(σ t).M + gust m e t` satisfies `j.g ≤ spin F`. -/
lemma crest (p : Passage c σ m) (v : Reentry c j σ m e) (z : Spaced c j)
    (d : Dominant c σ) (k : t ∈ pulse c j)
    {F : Quad ℝ} (r : ‖F-((σ t).M + gust m e t)‖ ≤ 1) : j.g ≤ spin F := by
  have a := in_band p v k
  have i := (abs_le.mp ((spin_bound _).trans
    (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ)≤2)))).1
  rw [spin_sub,spin_add,spin_gust (c.time p.valid a)] at i
  have b := (abs_le.mp ((spin_bound _).trans
    (mul_le_mul_of_nonneg_left (base_size d a) (by norm_num : (0:ℝ)≤2)))).1
  linarith only [i,b,charge p v z k,z.stride,z.one]

end Vortex

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Scales Temporal Converge Piece
variable {T M H' β e t : ℝ} {m : Return.Motion T M H' β}
  {c j : Cycle} {σ : ℝ → Scene} {s : Start} {a : State s}

open Vortex

namespace Atlas

/-- The bound `next_matrix` written with the central scene of stage `n` restricted to the time
interval of its cycle: for `t ∈ (0, S_*)` with `t ≤ t_{n+1}^e`, `‖actual s t - (M(t) + gust)‖ ≤ 1`,
where `M` is the velocity gradient of `track a.pos a.ι a.temp a.path` for `a = s.run n` and `gust`
is the principal change of the wave inserted at stage `n`. This is the form to which the `Passage`
and `Dominant` estimates apply. -/
lemma shadow {n : ℕ} (o : t ∈ Ioo 0 s.expiry) (b : t ≤ s.onset (n+1)) :
    let a := s.run n
    ‖actual s t - ((track a.pos a.ι a.temp a.path t).M +
      gust a.add.beam.path a.add.e t)‖ ≤ 1 := by
  let a := s.run n
  have w := a.station.flow
  have i := next_matrix o b
  unfold State.matrix at i
  rw [←cut_track a.ι w.energy.nice w.heat.smooth a.ht a.pos a.valid
    (show t ∈ Icc 0 a.endTime from ⟨o.1.le,(o.2.trans (s.after n)).le⟩)] at i
  exact i

/-- At the return time `τ_{n+1} = s.stamp (n+1)` the limit velocity gradient on the central particle
has vorticity at most `2 - g_n` and norm at most `5 g_n + 1`, where `g_n` is the speed of the cycle
of stage `n`. -/
lemma min_at (s : Start) (n : ℕ) :
    spin (actual s (s.stamp (n+1))) ≤ 2-(s.run n).c.g ∧
    ‖actual s (s.stamp (n+1))‖ ≤ 5*(s.run n).c.g+1 := by
  have o : s.stamp (n+1) ∈ Ioo 0 s.expiry := ⟨s.stamp_pos n,s.interior _⟩
  let a := s.run n
  exact trough (a.active.passage a.add.beam a.add.res) a.add.entry a.active.drive
    (shadow o (s.above _).le)

/-- The left end `L_n^* = τ_{n+1} - 1/(10000 δ_n g_n)` of the `n`-th pulse interval, in the time
variable of the construction. -/
def lead (s : Start) (n : ℕ) := Vortex.left (s.run n).c (s.run (n+1)).c
/-- The right end `R_n^* = τ_{n+1} - 1/(20000 δ_n g_n)` of the `n`-th pulse interval, in the time
variable of the construction. -/
def tail (s : Start) (n : ℕ) := Vortex.right (s.run n).c (s.run (n+1)).c

/-- The `n`-th pulse interval begins after the start of the `n`-th cycle: `τ_n < L_n^*`. -/
lemma opens (s : Start) (n : ℕ) : s.stamp n < lead s n := by
  let a := s.run n
  let j := a.add.child.c
  have u : Vortex.left a.c j ∈ pulse a.c j := ⟨le_rfl,(spans _ _).le⟩
  have k : 1 ≤ a.c.δ*a.c.g*(j.t-a.c.t) := a.add.delay
  change a.c.t < Vortex.left a.c j
  apply lt_of_mul_lt_mul_left _ (mul_pos a.c.pos a.c.speed).le
  linarith only [k,(Vortex.near u).2.1]

/-- The `n`-th pulse interval ends before the next return time: `R_n^* < τ_{n+1}`. -/
lemma shuts (s : Start) (n : ℕ) : tail s n < s.stamp (n+1) := before _ _

/-- The `n`-th pulse interval is nondegenerate: `L_n^* < R_n^*`. -/
lemma width_pos (s : Start) (n : ℕ) : lead s n < tail s n := spans _ _

/-- Every time `t` in the `n`-th pulse interval `[L_n^*, R_n^*]` satisfies `0 < t < τ_{n+1}`. -/
lemma segment (s : Start) {n : ℕ} (h : t ∈ Icc (lead s n) (tail s n)) :
    0<t ∧ t < s.stamp (n+1) := by
  have a := (s.run n).c.start.trans_lt (opens s n)
  exact ⟨a.trans_le h.1,h.2.trans_lt (shuts s n)⟩

/-- On the `n`-th pulse interval the vorticity of the limit solution on the central particle is
large and positive: `g_{n+1} ≤ spin (actual s t)` for `t ∈ [L_n^*, R_n^*]`. -/
lemma max_at {n : ℕ} (k : t ∈ Icc (lead s n) (tail s n)) :
    (s.run (n+1)).c.g ≤ spin (actual s t) := by
  let a := s.run n
  obtain ⟨u,v⟩ := segment s k
  have o : t ∈ Ioo 0 s.expiry := ⟨u,v.trans (s.interior _)⟩
  exact crest (a.active.passage a.add.beam a.add.res) a.add.entry a.add.space
    a.active.drive k (shadow o (v.trans (s.above _)).le)

/-- The vorticity `ω₀(t) = ∂₁v(t, 0) - ∂₂u(t, 0)` of the shifted solution `flow s` at the spatial
origin, where `(u, v)` is its velocity. -/
def vorticity (s : Start) (t : ℝ) := spin (gradientU (flow s) (t,0))

/-- For every real `t`, `vorticity s t = spin (actual s (t + a))` with `a = (offset s).1`: the
vorticity at the origin of the shifted solution is that of `solution s` on the central particle. -/
lemma vorticity_eq (s : Start) (t : ℝ) :
    vorticity s t = spin (actual s (t+(offset s).1)) := by
  rw [vorticity,moved_M]

/-- At the shifted return time `r_n = events s n` the shifted solution has `ω₀(r_n) ≤ 2 - g_n` and
`‖∇u(r_n, 0)‖ ≤ 5 g_n + 1`, where `g_n` is the speed of the cycle of stage `n`. -/
lemma return_values (s : Start) (n : ℕ) :
    vorticity s (events s n) ≤ 2-(s.run n).c.g ∧
    ‖gradientU (flow s) (events s n,0)‖ ≤ 5*(s.run n).c.g+1 := by
  rw [vorticity_eq,moved_M,events,sub_add_cancel]
  exact min_at s n

/-- The vorticity at the origin tends to `-∞` along the return times: `ω₀(r_n) → -∞` as `n → ∞`,
with `r_n = events s n`. -/
theorem negative_sequence (s : Start) : Tendsto (vorticity s ∘ events s) atTop atBot := by
  apply Filter.tendsto_atBot.mpr
  intro M
  filter_upwards [s.grows.eventually_ge_atTop (2-M)] with n h
  rw [Function.comp_apply]
  linarith only [(return_values s n).1,h]

/-- The times `l_n = L_{n+1}^* - a` in the shifted time variable (`a = (offset s).1`): the left ends
of the pulse intervals, starting with the second one. -/
def rises (s : Start) (n : ℕ) := lead s (n+1)-(offset s).1
/-- The right ends `R_{n+1}^* - a` of the same pulse intervals in the shifted time variable. -/
def drops (s : Start) (n : ℕ) := tail s (n+1)-(offset s).1

/-- Interlacing of the times: `r_n < l_n < drops s n < r_{n+1}`, where `r_n = events s n` and `l_n =
rises s n`. -/
lemma separation (s : Start) (n : ℕ) :
    events s n < rises s n ∧ rises s n < drops s n ∧ drops s n < events s (n+1) :=
  ⟨sub_lt_sub_right (opens s _) _,sub_lt_sub_right (width_pos s _) _,
    sub_lt_sub_right (shuts s _) _⟩

/-- The times `l_n = rises s n` converge to the terminal time `lifespan s` from below (within `(-∞,
lifespan s)`). -/
lemma rise_end (s : Start) : Tendsto (rises s) atTop (𝓝[<] (lifespan s)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (event_end s)
    ((event_end s).comp (tendsto_add_atTop_nat 1)) ?_ ?_,?_⟩
  · exact fun n => (separation s n).1.le
  · exact fun n => ((separation s n).2.1.trans (separation s n).2.2).le
  exact Eventually.of_forall fun n =>
    ((separation s n).2.1.trans (separation s n).2.2).trans (event_window s (n+1)).2

/-- On the shifted pulse interval `[rises s n, drops s n]` the vorticity at the origin is large and
positive: `g_{n+2} ≤ ω₀(t)`, where `g_{n+2}` is the speed of the cycle of stage `n + 2`. -/
lemma high_vorticity {n : ℕ} (k : t ∈ Icc (rises s n) (drops s n)) :
    (s.run (n+1+1)).c.g ≤ vorticity s t := by
  rw [vorticity_eq]
  exact max_at (n:=n+1) ⟨sub_le_iff_le_add.mp k.1,le_sub_iff_add_le.mp k.2⟩

/-- The vorticity at the origin tends to `+∞` along the times `l_n = rises s n`: `ω₀(l_n) → +∞` as
`n → ∞`. -/
theorem positive_sequence (s : Start) : Tendsto (vorticity s ∘ rises s) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n => (s.run (n+1+1)).c.g)
  · exact fun n => high_vorticity ⟨le_rfl,(separation s n).2.1.le⟩
  exact s.grows.comp (tendsto_add_atTop_nat 2)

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

namespace Vortex

/-- For separated cycles `Spaced c j`: if `U ≤ j.stop` and `‖F‖ ≤ 5 c.g + 1` then `(U - j.t) ‖F‖ ≤
j.δ`. -/
lemma quiet (q : Spaced c j) {U : ℝ} (a : U ≤ j.stop)
    {F : Quad ℝ} (h : ‖F‖ ≤ 5*c.g+1) : (U-j.t)*‖F‖ ≤ j.δ := by
  have u : (U-j.t)*j.frequency ≤ 3 := by
    apply (le_div_iff₀ j.freq_pos).mp
    exact sub_le_iff_le_add'.mpr a
  have v : ‖F‖ ≤ 6*c.g := by linarith only [q.one,h]
  apply le_of_mul_le_mul_right _ j.freq_pos
  have w := pow_le_pow_of_le_one j.pos.le j.le (by decide : 2≤16)
  have k := mul_le_mul_of_nonneg_left j.rt_low (mul_pos (sq_pos_of_pos j.pos) j.speed).le
  have i := mul_le_mul u v (norm_nonneg F) (by norm_num)
  have l := mul_le_mul_of_nonneg_right w j.speed.le
  unfold Cycle.frequency at i ⊢
  linarith only [q.gap,l,k,i,c.speed]

end Vortex

namespace Atlas

/-- The scaled velocity gradient at the origin tends to zero along the return times: `(T - r_n)
‖∇u(r_n, 0)‖ → 0` as `n → ∞`, where `T = lifespan s`, `r_n = events s n` and `∇u = gradientU (flow
s)`. -/
lemma quiet_events (s : Start) : Tendsto
    (fun n => (lifespan s-events s n)*‖gradientU (flow s) (events s n,0)‖)
    atTop (𝓝 0) := by
  apply squeeze_zero _ _ (s.angle_zero.comp (tendsto_add_atTop_nat 1))
  · exact fun n => mul_nonneg (sub_nonneg.mpr (event_window s n).2.le) (norm_nonneg _)
  intro n
  rw [show lifespan s-events s n = s.expiry-s.stamp (n+1) by
    unfold lifespan events;ring]
  exact Vortex.quiet (s.run n).add.space (s.stay (n+1)) (return_values s n).2

/-- The length of the shifted pulse interval: `(drops s n - rises s n) δ_{n+1} g_{n+1} = 1/20000`,
with `δ_{n+1}`, `g_{n+1}` the inclination and speed of the cycle of stage `n + 1`. -/
lemma pulse_width (s : Start) (n : ℕ) :
    (drops s n-rises s n)*((s.run (n+1)).c.δ*(s.run (n+1)).c.g) = 1/20000 := by
  rw [drops,rises,sub_sub_sub_cancel_right]
  exact Vortex.width _ _

/-- The length of the `n`-th shifted pulse interval times the lower bound `g_{n+2}` for the
vorticity on it tends to infinity as `n → ∞`. -/
lemma pulse_mass (s : Start) :
    Tendsto (fun n => (drops s n-rises s n)*(s.run (n+1+1)).c.g) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro K
  have q : Tendsto (fun n => (s.run (n+1)).c.δ*K) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,zero_mul] using
      (s.angle_zero.comp (tendsto_add_atTop_nat 1)).mul_const K
  filter_upwards [q.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20000))] with n h
  apply le_of_mul_le_mul_left _ (s.run (n+1)).c.pos
  have y := mul_le_mul_of_nonneg_left (s.run (n+1)).add.space.level.le
    (sub_nonneg.mpr (separation s n).2.1.le)
  apply h.le.trans
  rw [←pulse_width s n,mul_left_comm]
  exact mul_le_mul_of_nonneg_left y (s.run (n+1)).c.pos.le

/-- The scaled vorticity at the origin is unbounded above along the times `l_n = rises s n`: `(T -
l_n) ω₀(l_n) → +∞` as `n → ∞`, where `T = lifespan s`. -/
theorem strong_pulses (s : Start) :
    Tendsto (fun n => (lifespan s-rises s n)*vorticity s (rises s n)) atTop atTop := by
  refine tendsto_atTop_mono ?_ (pulse_mass s)
  intro n
  obtain ⟨_,a,b⟩ := separation s n
  have h := b.trans (event_window s (n+1)).2
  exact mul_le_mul (sub_le_sub h.le le_rfl)
    (high_vorticity (s:=s) (n:=n) ⟨le_rfl,a.le⟩) (s.run _).c.speed.le
    (sub_nonneg.mpr (a.trans h).le)

/-- The vorticity at the origin of the shifted solution is not integrable in time: `ω₀ = vorticity
s` is not `IntegrableOn` the interval `(0, lifespan s)` for Lebesgue measure. The proof shows that
the integral of `|ω₀|` over a single interval `[rises s n, drops s n]` would exceed any finite value
of the integral of `|ω₀|` over `(0, lifespan s)`. -/
theorem infinite_vorticity (s : Start) :
    ¬IntegrableOn (vorticity s) (Ioo 0 (lifespan s)) volume := by
  intro h
  let f (t : ℝ) := ‖vorticity s t‖
  have u : IntegrableOn f (Ioo 0 (lifespan s)) volume := h.norm
  obtain ⟨n,g⟩ := ((pulse_mass s).eventually_gt_atTop (∫ t in Ioo 0 (lifespan s), f t)).exists
  obtain ⟨a,b,d⟩ := separation s n
  have k : Icc (rises s n) (drops s n) ⊆ Ioo 0 (lifespan s) :=
    Icc_subset_Ioo ((event_window s n).1.trans a) (d.trans (event_window s (n+1)).2)
  have i : ∀ t ∈ Icc (rises s n) (drops s n), (s.run (n+1+1)).c.g ≤ f t :=
    fun _ q => (high_vorticity q).trans (le_abs_self _)
  have l := setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne i (u.mono_set k)
  rw [Real.volume_real_Icc_of_le b.le,smul_eq_mul] at l
  exact (not_le.mpr g) (l.trans (setIntegral_mono_set u
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ p => k p)))

end Atlas

end
end BoussinesqWholePlane.Fiber
