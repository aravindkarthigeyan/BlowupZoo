/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Zone
import BoussinesqWholePlane.Proof.PostReturn

/-!
# The shear and return cycle in physical time

This module carries the abstract return analysis (`Return.Motion`, `Return.ShearWindow`,
`Return.Returned`) over to physical time and to the central label of a material solution, and
closes the estimates at the central label for one stage of the construction.

One stage is described by a `Cycle`: a start time `τ`, a speed scale `g`, and a unit direction
`ν = (δ, L)` with tiny inclination `δ`; `G = g²`, `ρ = √L`, and the clock is
`x ↦ τ + x/(δ ρ g)` for `x ∈ [0, 3]`. A scene `σ : ℝ → Scene` records, at each time, the
velocity gradient `M = (σ t).M` and the temperature gradient `b = (σ t).g` at the central label
(`track`). On a cycle the scene is required to stay close to the model shear `g S(x)`,
`S(x) = (x/ρ) e ⊗ ν`, and to the model temperature gradient `-G ν` (`Dominant`). A wave is
described by a `Return.Motion` `m`: a covector `k = (X, Y)` with `k' = -Mᵀ k`, and a scalar pair
`(A, B)`; its amplitude is `e`.

The module proves, in order:

* the time dilation by `g` (`dilation`) turns a `Passage` into a `Return.ShearWindow`, so that the
  normalized return theorem gives the return in physical time (`Passage.next`, `Reentry`): `A`
  vanishes at a time `τ'`, where the covector points along `-(δ', L')` with
  `2δ/5 ≤ δ' ≤ 3δ/5`, the gain `|k| B` is at least `exp (1/(32 √δ))/2` times its values up to
  the early time `τ + 1/g`, and the pressure quantity `coefficient` is nonpositive from the early
  time to the end of the cycle;
* if the next speed scale `g'` is separated from `g` (`Spaced`), the old scene is negligible on
  the new cycle (`Passage.after`, `After`) and the rescaled wave is a `Return.Returned`
  (`After.returned`), so its principal changes `gust`, `liftHeat` of the velocity and
  temperature gradients follow the new model shear (`After.gust_near`, `After.temp_near`);
* hence a scene that differs from the old scene plus these changes by a small error is again
  `Dominant` on the new cycle (`Fitted.dominant`);
* for a beam in resonance with a material solution these statements hold for the central ray
  (`Resonance.passage`, `Sprout.StepMade.dominant`, `Reentry.pressure`), and `Active.launch`
  produces the beam, its return and the next cycle.

## Main definitions

* `Cycle`, `Cycle.clock`, `Cycle.target`: the parameters of one stage, its clock and the model
  shear matrix.
* `Shearing`, `Dominant`: closeness of a scene to the model on a cycle.
* `AlongFlow`, `Passage`: a trajectory transported by a scene, and the hypotheses of the return.
* `dilation`: time dilation of a `Return.Motion`.
* `Reentry`: the return, with the amplitude normalized to the next scale.
* `Spaced`, `After`, `After.returned`, `Fitted`: the passage from one cycle to the next.
* `gust`, `liftHeat`: the principal changes of the velocity and temperature gradients.
* `track`, `Beam.path`, `Cycle.direction`, `Active`: the central scene and trajectory of a
  material solution and its beam, the label covector, and the standing hypotheses.

## Main results

* `Passage.next`: existence of the return and of the next cycle with a prescribed speed scale.
* `Fitted.dominant`, `Sprout.StepMade.dominant`: dominance for the next exact solution.
* `Reentry.pressure`: the one-sided torque bound at the central label.
* `Active.launch`: the beam, its return and the next cycle from the standing hypotheses.

The module formalizes, from the companion, the subsections "A local model" and "An incident
oscillation" (PDF pages 6-7), the dominance condition of "From one return to infinitely many"
(page 8), "Rescaling a wave with a past history" (page 36), "The new inclination and
normalization" (page 41), the central torque bound used in "A small neighborhood in all variables"
(page 42, `Reentry.pressure`), and "How the returned wave becomes the next shear" and "Closing the
central estimates and starting from rest" (pages 46-47).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A continuous real path on `[0, T]` has at most one rate: if both `g` and `h` are rates of `f`
(`f t - f 0 = ∫₀ᵗ g = ∫₀ᵗ h` for every `t ∈ [0, T]`), then `g = h`. -/
lemma Rate.unique {f g h : Line T} (a : Rate ht f g) (b : Rate ht f h) : g=h := by
  apply ContinuousMap.ext
  intro t
  have i := uniqueDiffOn_Icc ht t.val t.property
  have d : HasDerivWithinAt (contPath ht f g) (h t) (Icc 0 T) t.val :=
    (contPath_d f h ht t).hasDerivWithinAt.congr (fun x k =>
      (a.onTime k).trans (b.onTime k).symm) ((a.eq t).trans (b.eq t).symm)
  exact ((contPath_d f g ht t).hasDerivWithinAt.derivWithin i).symm.trans (d.derivWithin i)

/-- The time derivative of a scalar field is unique: if `Step ht f g` and `Step ht f h` hold (at
every parameter, `g` and `h` are rates of `f` on `[0, T]`), then `g = h`. -/
lemma Step.unique (a : Step ht f g) (b : Step ht f h) : g=h :=
  funext fun p => (a p).unique (b p)

/-- Jacobi's formula in integrated form: if the matrix field `G` is the time derivative of the
matrix field `F` (`Evolves ht F G`), then `det F` has time derivative the trace of
`spatial F G = G · cof F`, in the sense of `Step`. -/
lemma Evolves.det (a : Evolves ht F G) :
    Step ht (Fiber.det F) ((spatial F G).1.1+(spatial F G).2.2) := by
  have j := (a.x.x.mul a.y.y).sub (a.x.y.mul a.y.x)
  have t : (G.1.1*F.2.2+F.1.1*G.2.2)-(G.1.2*F.2.1+F.1.2*G.2.1) =
      (spatial F G).1.1+(spatial F G).2.2 := by
    simp only [spatial,turn,product,cof,Fiber.times,Fiber.pair];ring
  rw [t] at j
  exact j

/-- For a scene `s` whose spatial velocity gradient `M = s.M` has zero trace, and any label covector
`n` with transported covector `k = s.k n`: if `w = M k^⊥` then `(w₂, -w₁) = -Mᵀ k`. Here
`k^⊥ = (-k₂, k₁)` and `ᵀ` is the transpose (`turn`). -/
lemma Scene.trace_of {s : Scene} (i : s.M.1.1+s.M.2.2=0) (n : Plane) :
    let w := times s.M (s.w n)
    (w.2,-w.1) = -times (turn s.M) (s.k n) := by
  dsimp only
  apply Prod.ext <;> simp only [Scene.w,perp,times,turn,pair,Prod.fst_neg,Prod.snd_neg]
  · linear_combination (s.k n).1*i
  linear_combination (s.k n).2*i

end
omit [NormedSpace ℝ P] in
/-- On a `Sheet Γ ht J C x` (the frame `J.1` evolves in time with `det J.1 = 1`) the spatial
velocity gradient `M` of the scene at every parameter `p` and time `t ∈ [0, T]` has zero trace. -/
lemma Sheet.trace (a : Sheet Γ ht J C x) (p : P) (t : Time T) :
    (scene J C x p t).M.1.1+(scene J C x p t).M.2.2 = 0 := by
  have b := a.change.pos.det
  rw [a.area] at b
  exact congrArg (fun v : Field P T => v p t) (b.unique (Step.one ht))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

omit [NormedSpace ℝ P] in
/-- Covector transport for a resonant beam. If the beam `d` is in resonance with `(J, x)` in the
direction `n`, `(J, C, x)` is a `Sheet` and `aligned J.1 C` holds, then at every parameter `p` and
time `t ∈ [0, T]` the velocity `(v, w)` of the covector `k = d.vector p t` of the ray `d.ray p`
equals `-Mᵀ k`, where `M` is the spatial velocity gradient of `scene J C x p t`. -/
lemma Resonance.velocity (i : Resonance d J x n) (a : Sheet Γ ht J C x) (c : aligned J.1 C)
    (p : P) (t : Time T) :
    ((d.ray p).v t,(d.ray p).w t) = -times (turn (scene J C x p t).M) (d.vector p t) := by
  have j : d.vector p t = (scene J C x p t).k n := (i.covec_eq C p t).symm
  have u := Scene.trace_of (a.trace p t) n
  dsimp only at u
  rw [j,←u,←(a.trueAt c p t).turn]
  apply Prod.ext
  · exact congrArg (fun v : Field P T => v p t) i.v
  exact congrArg (fun v : Field P T => v p t) i.w

/-- The point of `[0, T]` nearest to the real number `t` (the projection `max 0 (min T t)`), as an
element of `Time T`; `0 < T` is required. This is Mathlib's `Set.projIcc 0 T` under a local name. -/
def clampTime (ht : 0<T) (t : ℝ) : Time T := Set.projIcc 0 T ht.le t

/-- `clampTime ht` fixes every point of `[0, T]`. This is `Set.projIcc_val` specialized to the
interval `[0, T]`. -/
lemma clamp_eq (ht : 0<T) (t : Time T) : clampTime ht t = t := Set.projIcc_val _ _

/-- The scene of the material solution `(θ, X)` with parameter embedding `ι` at the central
parameter `0 : P`, as a function of real time: `track ht ι θ X t = atPath ι θ X 0 (clampTime ht t)`,
so it is constant before `0` and after `T`. Its components `M` and `g` are the velocity gradient and
the temperature gradient at the central label, to which the `Cycle` estimates of this file are
applied. -/
def track (ht : 0<T) (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (t : ℝ) :=
  atPath ι θ X 0 (clampTime ht t)

/-- For `t ∈ [0, T]`, `track ht ι θ X t` is the scene `atPath ι θ X 0 t` at the central
parameter. -/
lemma track_eq (ht : 0<T) (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (t : Time T) :
    track ht ι θ X t = atPath ι θ X 0 t := by unfold track;rw [clamp_eq]

omit [NormedSpace ℝ P]
namespace Beam
variable (d : Beam ht M H l β)

/-- The `Return.Motion T M H β₀` (`β₀ = β 0`) of the central ray `d.ray 0` of the beam: its covector
`(x, y)`, the first and second time derivatives of the covector and the pulse amplitudes `(a, b)`,
extended from `[0, T]` to functions on `ℝ` (see `Ray.Pulse.path`). -/
def path := (d.ray 0).pulse.path

/-- On `[0, T]` the first covector component of `d.path` is that of the central ray:
`d.path.X t = (d.ray 0).x t`. -/
lemma path_x (t : Time T) : d.path.X t = (d.ray 0).x t := (d.ray 0).dx.eq t
/-- On `[0, T]` the second covector component of `d.path` is that of the central ray:
`d.path.Y t = (d.ray 0).y t`. -/
lemma path_y (t : Time T) : d.path.Y t = (d.ray 0).y t := (d.ray 0).dy.eq t
/-- On `[0, T]`, `d.path.V t = (d.ray 0).v t`, the time derivative of the first covector component
of the central ray. -/
lemma path_v (t : Time T) : d.path.V t = (d.ray 0).v t := (d.ray 0).dv.eq t
/-- On `[0, T]`, `d.path.W t = (d.ray 0).w t`, the time derivative of the second covector component
of the central ray. -/
lemma path_w (t : Time T) : d.path.W t = (d.ray 0).w t := (d.ray 0).dw.eq t
/-- On `[0, T]` the first amplitude of `d.path` is the seed of the beam at the central parameter:
`d.path.A t = d.seed 0 t`. -/
lemma path_a (t : Time T) : d.path.A t = d.seed 0 t := (d.ray 0).pulse.da.eq t
/-- On `[0, T]` the second amplitude of `d.path` is the amplitude of the beam at the central
parameter: `d.path.B t = d.amp 0 t`. -/
lemma path_b (t : Time T) : d.path.B t = d.amp 0 t := (d.ray 0).pulse.db.eq t
/-- On `[0, T]` the covector of `d.path` is the covector of the central ray:
`(d.path.X t, d.path.Y t) = d.vector 0 t`. -/
lemma path_k (t : Time T) : (d.path.X t,d.path.Y t) = d.vector 0 t :=
  Prod.ext (d.path_x t) (d.path_y t)
/-- On `[0, T]` the covector length of `d.path` is `√((d.ray 0).mass t)`, the Euclidean length of
the covector of the central ray. -/
lemma path_length (t : Time T) : d.path.length t = Real.sqrt ((d.ray 0).mass t) :=
  (d.ray 0).pulse.length_eq t
/-- For every real `e` and `t ∈ [0, T]`, `e` times the gain `|k| B` of `d.path` at `t` equals the
beam gain `d.gain e 0 t = e · d.amp 0 t · |k|` at the central parameter. -/
lemma path_gain (e : ℝ) (t : Time T) : e*d.path.gain t = d.gain e 0 t := by
  rw [Return.Motion.gain,path_length,path_b,gain]
  ring

end Beam

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

/-- If `0 < g` and `t ∈ [0, T g]`, then `t / g ∈ [0, T]`. -/
lemma contracted (p : 0<g) (i : t ∈ Icc 0 (T*g)) : t/g ∈ Icc 0 T :=
  ⟨div_nonneg i.1 p.le,(div_le_iff₀ p).mpr i.2⟩

/-- Chain rule for the dilation `x ↦ x / g`: if `f` has derivative `a` at `t / g`, then
`x ↦ f (x / g)` has derivative `a / g` at `t`. -/
lemma contract_d {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a (t/g)) :
    HasDerivAt (fun x => f (x/g)) (a/g) t := by
  change HasDerivAt (f ∘ fun x => x/g) (a/g) t
  simpa only [mul_one_div] using d.comp t ((hasDerivAt_id' t).div_const g)

/-- Time dilation of a trajectory by a factor `g > 0`: the motion `t ↦ m (t / g)` on `[0, T g]`. The
covector `X, Y` is only reparametrized; its derivatives become `V(t/g)/g`, `W(t/g)/g`, `R(t/g)/g²`,
`S(t/g)/g²`; the scalar pair becomes `A(t/g) · g`, `B(t/g)`; and the constants become `M/g`, `H/g²`,
`β/g²`. Thus time is multiplied by `g` and the temperature scale `β` is divided by `g²`, while the
gain `|k| B` is unchanged (`dilated_gain`). With `g` the speed of a `Cycle` this is the
normalization `M/g`, `β/G` of the companion ("Rescaling a wave with a past history"). -/
def dilation (p : 0<g) (m : Return.Motion T M H β) :
    Return.Motion (T*g) (M/g) (H/g^2) (β/g^2) where
  X t := m.X (t/g)
  Y t := m.Y (t/g)
  V t := m.V (t/g)/g
  W t := m.W (t/g)/g
  R t := m.R (t/g)/g^2
  S t := m.S (t/g)/g^2
  A t := m.A (t/g)*g
  B t := m.B (t/g)
  time := mul_nonneg m.time p.le
  start := div_nonneg m.start p.le
  load := div_nonneg m.load (sq_nonneg _)
  budget := by
    apply le_trans _ m.budget
    exact le_of_eq (by field_simp)
  incident := by rw [zero_div];exact m.incident
  initial := by rw [zero_div,m.initial,zero_mul]
  resting := by
    rw [zero_div,←neg_div,div_mul_eq_mul_div,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right m.resting p.le
  nz _ i := m.nz _ (contracted p i)
  dx _ i := contract_d (m.dx _ (contracted p i))
  dy _ i := contract_d (m.dy _ (contracted p i))
  dv _ i := by
    have d := contract_d (g:=g) (m.dv _ (contracted p i))
    apply (d.div_const g).congr_deriv
    rw [div_div, pow_two]
  dw _ i := by
    have d := contract_d (g:=g) (m.dw _ (contracted p i))
    apply (d.div_const g).congr_deriv
    rw [div_div, pow_two]
  da _ i := by
    apply ((contract_d (m.da _ (contracted p i))).mul_const g).congr_deriv
    rw [div_mul_cancel₀ _ p.ne']
  db _ i := by
    apply (contract_d (m.db _ (contracted p i))).congr_deriv
    rw [div_right_comm]
    congr 1
    field_simp
  curvature t i := by
    have d := div_le_div_of_nonneg_right (m.curvature _ (contracted p i)) (sq_nonneg g)
    simpa only [add_div,←neg_div,div_mul_eq_mul_div,←mul_div_assoc] using d

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

/-- The parameters of one stage of the shear and return cycle (companion, "A local model"): a start
time `t = τ ≥ 0`, a speed scale `g > 0`, and the unit direction `ν = (δ, L)` with small inclination
`0 < δ ≤ 10⁻²⁷`, `L = √(1 - δ²) ≥ 9/10` and `ρ = √L`. Derived from these are `G = g²` (the
temperature scale), the frequency `δ ρ g` and the clock `x ↦ τ + x/(δ ρ g)`, which is used for
`x ∈ [0, 3]`. -/
structure Cycle where
  /-- The start time `τ` of the stage, in physical time. -/
  t : ℝ
  /-- The speed scale `g`: on this stage the velocity gradient has size `g` and the temperature
  gradient has size `G = g²`. -/
  g : ℝ
  /-- The small inclination `δ`, the first component of the unit direction `ν = (δ, L)`. -/
  δ : ℝ
  /-- The large second component `L = √(1 - δ²)` of the unit direction `ν = (δ, L)`. -/
  L : ℝ
  /-- The number `ρ = √L`. -/
  ρ : ℝ
  /-- The start time is nonnegative: `0 ≤ t`. -/
  start : 0 ≤ t
  /-- The speed scale is positive: `0 < g`. -/
  speed : 0 < g
  /-- The inclination is positive: `0 < δ`. -/
  pos : 0 < δ
  /-- Smallness of the inclination: `δ ≤ (10⁻⁹)³ = 10⁻²⁷`. -/
  small : δ ≤ (1/1000000000:ℝ)^3
  /-- The second component satisfies `L ≥ 9/10`. -/
  up : 9/10 ≤ L
  /-- `(δ, L)` is a unit vector: `δ² + L² = 1`. -/
  circle : δ^2+L^2=1
  /-- `ρ` is a square root of `L`: `ρ² = L`. -/
  root : ρ^2=L
  /-- `ρ` is the positive root: `0 < ρ`. -/
  rt : 0 < ρ

namespace Cycle
variable (c : Cycle)

/-- The temperature scale `G = g²` of the cycle. -/
def G := c.g^2
/-- The unit direction `ν = (δ, L)` of the cycle; the model temperature gradient is `-G ν`. -/
def ν : Plane := (c.δ,c.L)
/-- The start time in dilated units: `s = τ g`. -/
def s := c.t*c.g
/-- The frequency `δ ρ g` of the cycle, the rate at which the clock variable advances in physical
time. -/
def frequency := c.δ*c.ρ*c.g
/-- The affine clock of the cycle, from the clock variable `x` to physical time:
`c.clock x = τ + x/(δ ρ g)`. It is used for `x ∈ [0, 3]`; the companion writes `ξ = δ ρ g (t - τ)`
for the inverse map. -/
def clock (x : ℝ) := c.t + x/c.frequency
/-- The end `τ + 3/(δ ρ g)` of the cycle in physical time, i.e. the clock at `x = 3`. -/
def stop := c.clock 3
/-- The early time `τ + 1/g` of the cycle, i.e. the clock at `x = δ ρ` (`Cycle.earlier`); it is one
unit after the start in dilated time. -/
def early := c.t + 1/c.g
/-- The physical time interval `[τ, τ + 3/(δ ρ g)]` occupied by the cycle, the image of `[0, 3]`
under the clock. -/
def band := Icc c.t c.stop

/-- The direction `ν = (δ, L)` of a cycle is a unit vector: `ν · ν = 1`. -/
lemma unit : sq c.ν = 1 := by simpa only [sq,ν,pair,pow_two] using c.circle
/-- The temperature scale `G = g²` of a cycle is positive. -/
lemma magnitude : 0<c.G := pow_pos c.speed _
/-- For a cycle, `0 < L`. -/
lemma low : 0<c.L := by linarith [c.up]
/-- For a cycle, `L ≤ 1`. -/
lemma high : c.L≤1 := by nlinarith [c.circle,sq_nonneg c.δ]
/-- For a cycle, `ρ ≥ 9/10`. -/
lemma rt_low : 9/10 ≤ c.ρ := by nlinarith [c.rt,c.root,c.up]
/-- For a cycle, `ρ ≤ 1`. -/
lemma rt_high : c.ρ ≤ 1 := by nlinarith [c.root,c.high]
/-- For a cycle, `δ ≤ 1/1000`. -/
lemma tiny : c.δ ≤ 1/1000 := c.small.trans (by norm_num)
/-- For a cycle, `δ ≤ 1`. -/
lemma le : c.δ≤1 := c.tiny.trans (by norm_num)
/-- For a cycle, `0 < δ ρ`. -/
lemma ap : 0<c.δ*c.ρ := mul_pos c.pos c.rt
/-- For a cycle, `δ ρ ≤ 1`. -/
lemma au : c.δ*c.ρ ≤ 1 := (mul_le_of_le_one_right c.pos.le c.rt_high).trans c.le
/-- The frequency `δ ρ g` of a cycle is positive. -/
lemma freq_pos : 0<c.frequency := mul_pos c.ap c.speed
/-- The clock `x ↦ τ + x/(δ ρ g)` of a cycle is strictly increasing on `ℝ`. -/
lemma strict : StrictMono c.clock :=
  Return.clock_strictMono c.freq_pos
/-- The clock of a cycle starts at the start time: `c.clock 0 = τ`. -/
lemma zero : c.clock 0 = c.t := by simp [clock]
/-- The clock reaches the early time at `x = δ ρ`: `c.clock (δ ρ) = τ + 1/g`. -/
lemma earlier : c.clock (c.δ*c.ρ) = c.early := by
  rw [clock,early,frequency]
  have m := c.ap
  rw [←div_div,div_self m.ne']
/-- The start time of a cycle is before its early time: `τ < τ + 1/g`. -/
lemma start_lt : c.t < c.early := lt_add_of_pos_right _ (one_div_pos.mpr c.speed)
/-- The early time `τ + 1/g` of a cycle is before its end `τ + 3/(δ ρ g)`. -/
lemma early_lt : c.early < c.stop := by
  rw [← c.earlier,stop]
  exact c.strict (c.au.trans_lt (by norm_num))
/-- A cycle has positive duration: `c.t < c.stop`. -/
lemma span : c.t < c.stop := c.start_lt.trans c.early_lt
/-- The end time of a cycle is positive: `0 < c.stop`. -/
lemma positive : 0 < c.stop := c.start.trans_lt c.span

/-- The clock maps `[0, 3]` into the time interval `c.band` of the cycle. -/
lemma into {x : ℝ} (i : x ∈ Icc 0 3) : c.clock x ∈ c.band :=
  ⟨c.zero.ge.trans (c.strict.monotone i.1),c.strict.monotone i.2⟩

/-- The clock maps `[0, 3]` onto the time interval of the cycle: every `y ∈ c.band` is `c.clock x`
for some `x ∈ [0, 3]`. -/
lemma onto {y : ℝ} (i : y ∈ c.band) : ∃ x ∈ Icc (0:ℝ) 3, c.clock x = y := by
  let x := (y-c.t)*c.frequency
  have q : c.clock x = y := by
    rw [clock,show x = (y-c.t)*c.frequency from rfl,mul_div_cancel_right₀ _ c.freq_pos.ne'];ring
  refine ⟨x,⟨c.strict.le_iff_le.mp ?_,c.strict.le_iff_le.mp ?_⟩,q⟩
  · rw [c.zero,q];exact i.1
  rw [q];exact i.2

/-- The physical clock in dilated time is the normalized clock of `Return.ShearWindow`: for every
real `x`, `(c.clock x) · g = Return.clock c.s c.δ c.ρ x = s + x/(δ ρ)` with `s = τ g`. -/
lemma scale (x : ℝ) : c.clock x*c.g = Return.clock c.s c.δ c.ρ x := by
  have m := c.speed
  rw [Return.clock,s,clock,frequency,add_mul,←div_div,div_mul_cancel₀ _ m.ne']

/-- In dilated time the cycle ends at `s + 3/(δ ρ)`: `c.stop · g = c.s + 3/(δ ρ)`. -/
lemma scale_stop : c.stop*c.g = c.s+3/(c.δ*c.ρ) := c.scale 3
/-- In dilated time the early time is one unit after the start: `c.early · g = c.s + 1`. -/
lemma scale_early : c.early*c.g = c.s+1 := by
  rw [early,add_mul,one_div,inv_mul_cancel₀ c.speed.ne'];rfl

/-- If the cycle ends by time `T` (`c.stop ≤ T`), then every time `y` in `c.band` lies in
`[0, T]`. -/
lemma time {y : ℝ} (a : c.stop≤T) (i : y∈c.band) : y ∈ Icc 0 T :=
  ⟨c.start.trans i.1,i.2.trans a⟩

end Cycle

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The model shear matrix of the cycle at clock time `x`: `S(x) = (x/ρ) e ⊗ ν` with `ν = (δ, L)`
and `e = (L, -δ)`, i.e. the matrix with rows `(x/ρ) (Lδ, L²)` and `(x/ρ) (-δ², -δL)`. It is the
target for the normalized velocity gradient `M/g` at the central label (companion, "A local model",
the displayed formula for `S(ξ)`). -/
def Cycle.target (c : Cycle) (x : ℝ) : Quad ℝ :=
  ((x/c.ρ*c.L*c.δ,x/c.ρ*c.L*c.L), (-(x/c.ρ*c.δ*c.δ),-(x/c.ρ*c.δ*c.L)))

/-- The hypotheses on the scene `σ` (a function of real time, in applications the scene at the
central label) that the return analysis on the cycle `c` uses: the velocity gradient follows the
model shear `g S(x)` over the whole clock interval, and at the start time the vertical temperature
derivative is close to `-G L`. It is implied by `Dominant` (`Dominant.shear`). -/
structure Shearing (c : Cycle) (σ : ℝ → Scene) : Prop where
  /-- For clock times `x ∈ [0, 3]`: `‖M(c.clock x) - g S(x)‖ ≤ δ¹⁰ g`, where `M = (σ ·).M` is the
  velocity gradient, `S = c.target` and the norm is the maximum of the absolute entries. -/
  vel : ∀ x ∈ Icc (0:ℝ) 3, ‖(σ (c.clock x)).M - c.g • c.target x‖ ≤ c.δ^10*c.g
  /-- At the start time `τ = c.t` the temperature gradient `b = (σ τ).g` satisfies
  `|-b₂/G - L| ≤ δ¹⁰`. -/
  heat : |-(σ c.t).g.2 / c.G - c.L| ≤ c.δ^10

/-- The trajectory `m` is transported by the scene `σ` on `[0, T]`: with `M = (σ t).M` the velocity
gradient and `b = (σ t).g` the temperature gradient, the covector `k = (X, Y)` of `m` solves
`k' = -Mᵀ k`, and the constant buoyancy coefficient of `m` is `β = -b · k^⊥` with `k^⊥ = (-k₂, k₁)`
(companion, "An incident oscillation"). -/
structure AlongFlow (m : Return.Motion T M H β) (σ : ℝ → Scene) : Prop where
  /-- Covector transport: for `t ∈ [0, T]`, `(V t, W t) = -Mᵀ (X t, Y t)` with `M = (σ t).M`. -/
  velocity : ∀ t ∈ Icc (0:ℝ) T, (m.V t,m.W t) =
    -times (turn (σ t).M) (m.X t,m.Y t)
  /-- For `t ∈ [0, T]`, `β = -b · k^⊥` with `b = (σ t).g`, `k = (X t, Y t)` and
  `k^⊥ = (-k₂, k₁)`. -/
  right : ∀ t ∈ Icc (0:ℝ) T, β = -pair (σ t).g (perp (m.X t,m.Y t))

/-- The hypotheses of the return analysis for the trajectory `m` on the cycle `c` and the scene `σ`
(companion, "Rescaling a wave with a past history"): the cycle ends by time `T`, `m` is transported
by `σ`, its covector equals `e₁ = (1, 0)` at the start time, `σ` follows the model shear
(`Shearing`), and the one-sided constants `M`, `H` of `m` satisfy the budget `M + H T ≤ δ g`. -/
structure Passage (c : Cycle) (σ : ℝ → Scene) (m : Return.Motion T M H β) : Prop where
  /-- The cycle ends within the lifetime of the trajectory: `c.stop ≤ T`. -/
  valid : c.stop≤T
  /-- The trajectory is transported by the scene on `[0, T]` (`AlongFlow`). -/
  follows : AlongFlow m σ
  /-- At the start time `τ = c.t` the covector is `(X, Y) = (1, 0)`. -/
  start : (m.X c.t,m.Y c.t) = (1,0)
  /-- The scene follows the model shear of the cycle (`Shearing`). -/
  shear : Shearing c σ
  /-- The budget `M + H T ≤ δ g` on the initial-rate constant `M` and the one-sided curvature
  constant `H` of the trajectory. -/
  budget : M+H*T ≤ c.δ*c.g

namespace Passage
variable (u : Passage c σ m)

include u
/-- In a passage the buoyancy coefficient is minus the vertical temperature derivative at the start
time: `β = -b₂(τ)` with `b = (σ ·).g`, because the covector is `e₁` there. -/
lemma bias : β = -(σ c.t).g.2 := by
  rw [u.follows.right c.t ⟨c.start,c.span.le.trans u.valid⟩, u.start]
  simp [pair,perp]

/-- In a passage the normalized buoyancy coefficient is close to `L`: `|β/G - L| ≤ δ¹⁰`. -/
lemma near : |β/c.G-c.L| ≤ c.δ^10 := u.bias.symm ▸ u.shear.heat

/-- In a passage the buoyancy coefficient is bounded below: `G/2 ≤ β`. -/
lemma lower : c.G/2 ≤ β := by
  have h := (abs_le.mp u.near).1
  have b : (1:ℝ)/2 ≤ β/c.G := by
    have j := pow_le_of_le_one c.pos.le c.le (show 10≠0 by decide)
    linarith [c.up,c.tiny]
  rw [le_div_iff₀ c.magnitude] at b
  linarith only [b]

/-- In a passage the dilated trajectory `dilation c.speed m` is transported by the normalized
velocity gradient: for `x ∈ [0, 3]`, at the dilated time `t = Return.clock c.s c.δ c.ρ x` (which is
`(c.clock x) · g`), its covector `k` and covector velocity `k'` satisfy
`k'(t) = -(M(c.clock x)/g)ᵀ k(t)` with `M = (σ ·).M`. -/
lemma vel (x : ℝ) (i : x ∈ Icc 0 3) :
    let t := Return.clock c.s c.δ c.ρ x
    let j := (σ (c.clock x)).M
    let d := dilation c.speed m
    (d.V t,d.W t) = -times (turn (c.g⁻¹ • j)) (d.X t,d.Y t) := by
  have h := u.follows.velocity _ (c.time u.valid (c.into i))
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  dsimp only at a b
  rw [← c.scale]
  dsimp only [dilation]
  rw [mul_div_cancel_right₀ _ c.speed.ne',a,b]
  apply Prod.ext <;> simp only [times,pair,turn,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,div_eq_mul_inv] <;> ring

/-- In a passage the normalized velocity gradient is close to the model shear:
`‖M(c.clock x)/g - S(x)‖ ≤ δ¹⁰` for `x ∈ [0, 3]`, with `M = (σ ·).M` and `S = c.target`. -/
lemma scaled (x : ℝ) (i : x ∈ Icc 0 3) :
    ‖c.g⁻¹ • (σ (c.clock x)).M - c.target x‖ ≤ c.δ^10 := by
  have h := u.shear.vel x i
  have a : c.g⁻¹ • (σ (c.clock x)).M - c.target x =
      c.g⁻¹ • ((σ (c.clock x)).M - c.g • c.target x) := by
    rw [smul_sub,inv_smul_smul₀ c.speed.ne']
  rw [a,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c.speed)]
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr c.speed).le).trans
    (le_of_eq (by have j := c.speed;field_simp))

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

namespace Passage
variable (u : Passage c σ m)

/-- The `Return.ShearWindow` of a passage: the dilated trajectory `dilation c.speed m`, the window
start `s = τ g` in dilated time, the parameters `(δ, L, ρ)` of the cycle, and as shear coefficients
`a, b, c, d` the four entries of the normalized velocity gradient `M(c.clock x)/g`. It places the
passage in the normalized setting of `Return.ShearWindow.next`. -/
def window (u : Passage c σ m) :
    Return.ShearWindow (dilation c.speed m) c.s c.δ c.L c.ρ where
  pos := c.pos
  small := c.small
  up := c.up
  circle := c.circle
  root := c.root
  rt := c.rt
  start := mul_nonneg c.start c.speed.le
  finish := c.scale_stop ▸ mul_le_mul_of_nonneg_right u.valid c.speed.le
  left := by
    change m.X (c.t*c.g/c.g) = 1
    rw [mul_div_cancel_right₀ _ c.speed.ne']
    exact congrArg Prod.fst u.start
  zero := by
    change m.Y (c.t*c.g/c.g) = 0
    rw [mul_div_cancel_right₀ _ c.speed.ne']
    exact congrArg Prod.snd u.start
  load := by
    rw [show M/c.g+H/c.g^2*(T*c.g) = (M+H*T)/c.g from by
      have i := c.speed
      field_simp]
    exact (div_le_iff₀ c.speed).mpr u.budget
  near := u.near
  a x := (c.g⁻¹ • (σ (c.clock x)).M).1.1
  b x := (c.g⁻¹ • (σ (c.clock x)).M).1.2
  c x := (c.g⁻¹ • (σ (c.clock x)).M).2.1
  d x := (c.g⁻¹ • (σ (c.clock x)).M).2.2
  vel x i _ h := h.symm ▸ congrArg Prod.fst (u.vel x i)
  rot x i _ h := h.symm ▸ congrArg Prod.snd (u.vel x i)
  A x i := (abs_fst _).trans ((le_max_left _ _).trans (u.scaled x i))
  B x i := (abs_snd _).trans ((le_max_left _ _).trans (u.scaled x i))
  C x i := by
    rw [←sub_neg_eq_add]
    exact (abs_fst _).trans ((le_max_right _ _).trans (u.scaled x i))
  D x i := by
    rw [←sub_neg_eq_add]
    exact (abs_snd _).trans ((le_max_right _ _).trans (u.scaled x i))

include u
/-- For every real `x`, the first covector component of the local shear data of `u.window` at the
window variable `x` is `m.X (c.clock x)`. -/
lemma horizontal (x : ℝ) : u.window.localData.v x = m.X (c.clock x) := by
  change m.X (Return.clock c.s c.δ c.ρ x /c.g) = _
  rw [←c.scale,mul_div_cancel_right₀ _ c.speed.ne']

/-- For every real `x`, the second covector component of the local shear data of `u.window` at the
window variable `x` is `m.Y (c.clock x)`. -/
lemma vertical (x : ℝ) : u.window.localData.w x = m.Y (c.clock x) := by
  change m.Y (Return.clock c.s c.δ c.ρ x /c.g) = _
  rw [←c.scale,mul_div_cancel_right₀ _ c.speed.ne']

/-- For every real `x`, the covector length `radius` of the local shear data of `u.window` at the
window variable `x` is the covector length `m.length (c.clock x)` of the trajectory. -/
lemma radius (x : ℝ) :
    Return.LocalShear.Incident.radius u.window.localData x = m.length (c.clock x) := by
  rw [Return.LocalShear.Incident.radius,u.horizontal,u.vertical]
  rfl

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The quadratic form `k · (M k^⊥)` at time `t`, where `k = (X t, Y t)` is the covector of `m`,
`M = (σ t).M` is the velocity gradient of the scene and `k^⊥ = (-k₂, k₁)`. -/
def work (σ : ℝ → Scene) (m : Return.Motion T M H β) (t : ℝ) :=
  let k := (m.X t,m.Y t)
  pair k (times (σ t).M (perp k))

/-- The pressure quantity of the wave carried by `m` at physical time `t`:
`B k₂ - 2 A (k · M k^⊥)/|k|²`, with `k = (X, Y)`, `(A, B)` the scalar pair of `m` and `M = (σ t).M`.
It is the physical-time form of `Return.LocalShear.Incident.pressure` (`Passage.pressure_eq`); for a
resonant beam, `e` times it is the torque at the central parameter (`Resonance.torque_eq`). -/
def coefficient (σ : ℝ → Scene) (m : Return.Motion T M H β) (t : ℝ) :=
  m.B t*m.Y t - 2*m.A t*work σ m t/m.mass t

namespace Passage
variable (u : Passage c σ m)

include u
/-- In a passage, for every real `x`, the work of the local shear data of `u.window` at the window
variable `x` is `work σ m (c.clock x) / g`. -/
lemma work_eq (x : ℝ) :
    u.window.localData.work x = c.g⁻¹ * work σ m (c.clock x) := by
  rw [Return.LocalShear.work,u.horizontal,u.vertical]
  change m.X _*(-(c.g⁻¹*(σ (c.clock x)).M.1.1)*m.Y _ +
    c.g⁻¹*(σ (c.clock x)).M.1.2*m.X _) +
    m.Y _*(-(c.g⁻¹*(σ (c.clock x)).M.2.1)*m.Y _ +
    c.g⁻¹*(σ (c.clock x)).M.2.2*m.X _) = _
  simp only [work,pair,times,perp]
  ring

/-- In a passage, for every real `x`, the pressure quantity `Return.LocalShear.Incident.pressure` of
the local shear data of `u.window`, for the amplitudes of the dilated trajectory read in the window
variable, equals the physical quantity `coefficient σ m (c.clock x)`. -/
lemma pressure_eq (x : ℝ) :
    Return.LocalShear.Incident.pressure u.window.localData
      ((dilation c.speed m).A ∘ Return.clock c.s c.δ c.ρ)
      ((dilation c.speed m).B ∘ Return.clock c.s c.δ c.ρ) x = coefficient σ m (c.clock x) := by
  rw [Return.LocalShear.Incident.pressure,u.work_eq,u.vertical,u.horizontal]
  simp only [Function.comp_apply,dilation,←c.scale,mul_div_cancel_right₀ _ c.speed.ne',
    coefficient,Return.Motion.mass]
  have h := c.speed
  congr 2
  field_simp

/-- In a passage, if the pressure quantity of the local shear data of `u.window` (for the amplitudes
of the dilated trajectory) is nonpositive for all window variables `x ∈ [δ ρ, 3]`, then
`coefficient σ m t ≤ 0` for all physical times `t ∈ [c.early, c.stop]`. -/
lemma from_sign (h : ∀ x ∈ Icc (c.δ*c.ρ) 3, Return.LocalShear.Incident.pressure u.window.localData
      ((dilation c.speed m).A ∘ Return.clock c.s c.δ c.ρ)
      ((dilation c.speed m).B ∘ Return.clock c.s c.δ c.ρ) x ≤ 0) (t : ℝ)
    (l : t ∈ Icc c.early c.stop) : coefficient σ m t ≤ 0 := by
  obtain ⟨x,i,rfl⟩ := c.onto (show t ∈ c.band from ⟨c.start_lt.le.trans l.1,l.2⟩)
  have k : c.δ*c.ρ ≤ x := c.strict.le_iff_le.mp (c.earlier.le.trans l.1)
  rw [←u.pressure_eq]
  exact h _ ⟨k,i.2⟩

end Passage

/-- Dilation does not change the gain: for `g > 0` and every real `t`, the gain `|k| B` of
`dilation _ m` at time `t g` equals the gain of `m` at time `t`. -/
lemma dilated_gain (m : Return.Motion T M H β) (i : 0<g) (t : ℝ) :
    (dilation i m).gain (t*g) = m.gain t := by
  simp only [Return.Motion.gain,Return.Motion.length,Return.Motion.mass,dilation,
    mul_div_cancel_right₀ _ i.ne']

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The gain factor `exp (1/(32 √δ))` of the return on the cycle `c`. -/
def Cycle.factor (c : Cycle) := Real.exp (1/(32*Real.sqrt c.δ))

/-- The outcome of the return on the cycle `c`, in physical time, with the amplitude normalized to
the next scale (companion, "The new inclination and normalization"). Here `j` is the next cycle,
whose start time `τ' = j.t` is the return time; `m` is the trajectory with covector `k = (X, Y)`,
scalar pair `(A, B)` and gain `|k| B`; `σ` is the scene; and `e > 0` is the amplitude multiplying
the wave. The return time lies strictly between the early time of `c` and its clock time `21/10`;
there `A` vanishes, `e |k| B = j.G`, the unit covector `k/|k|` is `-(j.δ, j.L)` with
`2δ/5 ≤ j.δ ≤ 3δ/5`, and `1 ≤ δ |k| ≤ 12` (`δ = c.δ`). Moreover `e |k| B` is at most
`2 j.G / c.factor` up to the early time of `c` and at most `12 j.G` up to the end of `c`, and
`coefficient σ m` is nonpositive from the early time to the end of `c`. Existence is
`Passage.next`. -/
structure Reentry (c j : Cycle) (σ : ℝ → Scene) (m : Return.Motion T M H β) (e : ℝ) : Prop where
  /-- The amplitude is positive: `0 < e`. -/
  pos : 0<e
  /-- The return time `j.t` is after the early time `c.t + 1/c.g` of the old cycle. -/
  early : c.early < j.t
  /-- The return time `j.t` is before the old clock reaches `21/10`. -/
  late : j.t < c.clock (21/10)
  /-- Lower bound for the new inclination: `2/5 · c.δ ≤ j.δ`. -/
  lo : 2/5*c.δ ≤ j.δ
  /-- Upper bound for the new inclination: `j.δ ≤ 3/5 · c.δ`. -/
  hi : j.δ ≤ 3/5*c.δ
  /-- The first amplitude vanishes at the return time: `m.A j.t = 0`. -/
  turn : m.A j.t = 0
  /-- Normalization of the amplitude: `e` times the gain `|k| B` at the return time is the new
  temperature scale `j.G = j.g²`. -/
  norm : e*m.gain j.t = j.G
  /-- First component of the unit covector at the return time: `X/|k| = -j.δ`. -/
  first : m.X j.t/m.length j.t = -j.δ
  /-- Second component of the unit covector at the return time: `Y/|k| = -j.L`. -/
  second : m.Y j.t/m.length j.t = -j.L
  /-- Size of the covector at the return time: `1 ≤ c.δ |k(j.t)| ≤ 12`. -/
  size : 1 ≤ c.δ*m.length j.t ∧ c.δ*m.length j.t ≤ 12
  /-- Early gain: for all `t ∈ [0, c.early]`, `c.factor · (e · m.gain t) ≤ 2 j.G`, where
  `c.factor = exp (1/(32 √c.δ))`. -/
  boost : ∀ t ∈ Icc 0 c.early, c.factor*(e*m.gain t) ≤ 2*j.G
  /-- For all `t ∈ [0, c.stop]`, `e · m.gain t ≤ 12 j.G`. -/
  bound : ∀ t ∈ Icc 0 c.stop, e*m.gain t ≤ 12*j.G
  /-- For all `t ∈ [c.early, c.stop]` the pressure quantity is nonpositive:
  `coefficient σ m t ≤ 0`. -/
  sign : ∀ t ∈ Icc c.early c.stop, coefficient σ m t ≤ 0

/-- Construction of the next cycle from a return direction. Let `c` be a cycle and `(x, y)` a vector
of length `d > 0` (`d² = x² + y²`) with `y < 0` and `2/5 · c.δ ≤ -x/d ≤ 3/5 · c.δ`. Then for every
start time `t ≥ 0` and speed `g > 0` there is a cycle `j` with `j.t = t`, `j.g = g`, `j.δ = -x/d`
and `j.L = -y/d`. -/
lemma direction_cycle {x y d : ℝ} (p : 0<d) (l : d^2=x^2+y^2) (k : y<0)
    (a : 2/5*c.δ ≤ -x/d) (b : -x/d ≤ 3/5*c.δ)
    (s : 0≤t) (v : 0<g) :
    ∃ j : Cycle, j.t=t ∧ j.g=g ∧ j.δ= -x/d ∧ j.L= -y/d := by
  have i : 0 < -x/d := by linarith [c.pos]
  have u : -x/d ≤ (1/1000000000:ℝ)^3 := by linarith [c.small]
  have q : 0 < -y/d := div_pos (neg_pos.mpr k) p
  have r : (-x/d)^2+(-y/d)^2=1 := by
    rw [div_pow,div_pow,neg_sq,neg_sq,←add_div,←l,div_self (by positivity)]
  have w : 9/10 ≤ -y/d := by nlinarith
  exact ⟨⟨t,g,-x/d,-y/d,Real.sqrt (-y/d),s,v,i,u,w,r,Real.sq_sqrt q.le,
    Real.sqrt_pos.mpr q⟩,rfl,rfl,rfl,rfl⟩

namespace Passage
variable (u : Passage c σ m)

include u
omit u in
/-- For any trajectory `m` and `t ∈ [0, T]` the gain `|k| B` is positive: `0 < m.gain t`. -/
lemma gain_pos (t : ℝ) (h : t ∈ Icc 0 T) : 0 < m.gain t :=
  mul_pos (m.pos t h) (m.positive _ h)

/-- In a passage the start time of the cycle lies in `[0, T]`. -/
lemma start_time : c.t ∈ Icc 0 T := ⟨c.start,c.span.le.trans u.valid⟩

/-- In a passage the covector has length one at the start time: `m.length c.t = 1`. -/
lemma gain_start : m.length c.t = 1 := by
  have x : m.X c.t = 1 := congrArg Prod.fst u.start
  have y : m.Y c.t = 0 := congrArg Prod.snd u.start
  norm_num [Return.Motion.length,Return.Motion.mass,x,y]

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

namespace Passage
variable (u : Passage c σ m)

/-- The return in physical time. For a passage `u : Passage c σ m` and every prescribed next speed
scale `g > 0` there are a next cycle `j` with `j.g = g` and an amplitude `e` such that
`Reentry c j σ m e` holds: the start `j.t` of `j` is a zero of `m.A` strictly between the early time
of `c` and its clock time `21/10`, the new direction `(j.δ, j.L)` is minus the unit covector there,
and `e` is `j.G` divided by the gain `|k| B` at `j.t`. It is obtained from `Return.ShearWindow.next`
for `u.window` by undoing the time dilation (companion, "An incident oscillation" and "The new
inclination and normalization"). -/
theorem next (u : Passage c σ m) (g : ℝ) (p : 0<g) :
    ∃ j e, j.g=g ∧ Reentry c j σ m e := by
  obtain ⟨x,h,k,l,z,a,b⟩ := u.window.next
  rw [←c.scale x,←c.scale_early] at k
  have i := lt_of_mul_lt_mul_right k c.speed.le
  have w := c.strict h.time.2
  have s := c.start.trans (c.start_lt.le.trans i.le)
  have t : c.clock x ∈ Icc 0 T :=
    ⟨s,(c.into (show x ∈ Icc 0 3 from
      ⟨by linarith [h.time.1],by linarith [h.time.2]⟩)).2.trans u.valid⟩
  have y := h.upward
  rw [u.vertical] at y
  obtain ⟨r,r'⟩ := h.inclination
  rw [u.horizontal,u.radius] at r r'
  have j' := h.size
  rw [u.radius] at j'
  obtain ⟨j,o,g',f₁,f₂⟩ := direction_cycle (m.pos _ t) (m.sq _) y r r' s p
  have turn : m.A (c.clock x) = 0 := by
    change m.A (Return.clock c.s c.δ c.ρ x/c.g)*c.g = 0 at z
    rw [← c.scale,mul_div_cancel_right₀ _ c.speed.ne'] at z
    exact (mul_eq_zero.mp z).resolve_right c.speed.ne'
  let e := j.G / m.gain (c.clock x)
  have m' : 0 < m.gain (c.clock x) := mul_pos (m.pos _ t) (m.positive _ t)
  have d : 0<e := div_pos j.magnitude m'
  have norm : e*m.gain (c.clock x) = j.G := div_mul_cancel₀ _ m'.ne'
  rw [←c.scale x,dilated_gain] at a b
  refine ⟨j,e,g',d,o.symm ▸ i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,u.from_sign h.sign⟩
  · rw [o];exact w
  · rw [f₁];exact r
  · rw [f₁];exact r'
  · rw [o];exact turn
  · rw [o];exact norm
  · rw [o,f₁,neg_div,neg_neg]
  · rw [o,f₂,neg_div,neg_neg]
  · rw [o];exact j'
  · intro v hv
    have e' : v*c.g ∈ Icc 0 (c.s+1) :=
      ⟨mul_nonneg hv.1 c.speed.le,
        (mul_le_mul_of_nonneg_right hv.2 c.speed.le).trans c.scale_early.le⟩
    have q := a _ e'
    rw [dilated_gain] at q
    rw [←norm,Cycle.factor]
    linarith only [mul_le_mul_of_nonneg_left q d.le]
  intro v hv
  have e' : v*c.g ∈ Icc 0 (c.s+3/(c.δ*c.ρ)) :=
    ⟨mul_nonneg hv.1 c.speed.le,(mul_le_mul_of_nonneg_right hv.2 c.speed.le).trans c.scale_stop.le⟩
  have q := b _ e'
  rw [dilated_gain] at q
  rw [←norm]
  linarith only [mul_le_mul_of_nonneg_left q d.le]

end Passage

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

omit [NormedSpace ℝ P] in
/-- For `t ∈ [0, T]` the squared covector length of `d.path` is that of the central ray:
`d.path.mass t = (d.ray 0).mass t`. -/
lemma Beam.path_mass (d : Beam ht M H l β) (t : Time T) : d.path.mass t = (d.ray 0).mass t := by
  rw [Return.Motion.mass,d.path_x,d.path_y,Ray.mass_sq]

namespace Resonance

/-- If the beam `d` is in resonance with the material solution `(θ, X)` (tensor `frames ι X`,
temperature gradient `grad ι θ`) in the direction `n`, and `Material ι Γ ht i' r A θ X` holds, then
the central trajectory `d.path` is transported by the central scene `track ht ι θ X` on `[0, T]`
(`AlongFlow`). -/
lemma along (i : Resonance d (frames ι X) (grad ι θ) n)
    (a : Material ι Γ ht i' r A θ X) : AlongFlow d.path (track ht ι θ X) := by
  constructor
  · intro t u
    let x : Time T := ⟨t,u⟩
    change (d.path.V x,d.path.W x) =
      -times (turn (track ht ι θ X x).M) (d.path.X x,d.path.Y x)
    rw [d.path_v,d.path_w,d.path_k,track_eq]
    exact i.velocity a.sheet a.sym 0 x
  intro t u
  let x : Time T := ⟨t,u⟩
  change _ = -pair (track ht ι θ X x).g (perp (d.path.X x,d.path.Y x))
  rw [d.path_k,track_eq]
  have h : d.vector 0 x = (atPath ι θ X 0 x).k n :=
    (i.covec_eq (D ι (net θ X)) 0 x).symm
  rw [h]
  exact (i.beta_eq (D ι (net θ X)) 0 x).symm.trans ((a.trueAt 0 x).bias n)

/-- Passage for a resonant beam. Assume the beam `d` is in resonance with the material solution
`(θ, X)` in the direction `n`, `Material ι Γ ht i' r A θ X` holds, the cycle ends by `T`, the
central scene `track ht ι θ X` is `Shearing c`, `M + H T ≤ δ g`, and `n = Fᵀ e₁` where
`F = (track ht ι θ X c.t).F` is the deformation matrix of the central scene at the start time. Then
`Passage c (track ht ι θ X) d.path` holds; the last hypothesis makes the transported covector equal
to `e₁` at `c.t`. -/
lemma passage (i : Resonance d (frames ι X) (grad ι θ) n)
    (a : Material ι Γ ht i' r A θ X) (k : c.stop ≤ T)
    (h : Shearing c (track ht ι θ X)) (b : M+H*T ≤ c.δ*c.g)
    (j : n = times (turn (track ht ι θ X c.t).F) (1,0)) :
    Passage c (track ht ι θ X) d.path := by
  refine ⟨k,i.along a,?_,h,b⟩
  let s : Time T := ⟨c.t,c.start,c.span.le.trans k⟩
  have y : n = times (turn (atPath ι θ X 0 s).F) (1,0) := by rw [←track_eq ht];exact j
  change (d.path.X s,d.path.Y s) = _
  rw [d.path_k]
  have v : (atPath ι θ X 0 s).k n = d.vector 0 s := i.covec_eq (D ι (net θ X)) 0 s
  rw [←v,y,(a.trueAt 0 s).return]

/-- If the beam `d` is in resonance with the material solution `(θ, X)` in the direction `n` and
`Material ι Γ ht i' r A θ X` holds, then for every real `e` and `t ∈ [0, T]` the torque of the beam
at the central parameter is
`d.torque (frames ι X) n e 0 t = e · coefficient (track ht ι θ X) d.path t`. -/
lemma torque_eq (i : Resonance d (frames ι X) (grad ι θ) n)
    (a : Material ι Γ ht i' r A θ X) (t : Time T) (e : ℝ) :
    d.torque (frames ι X) n e 0 t = e*coefficient (track ht ι θ X) d.path t := by
  rw [i.raw (a.trueAt 0 t),coefficient,work,track_eq,d.path_k,d.path_a,d.path_b,d.path_y,
    d.path_mass]
  have j : (scene (frames ι X) (D ι (net θ X)) (grad ι θ) 0 t).k n = d.vector 0 t :=
    i.covec_eq (D ι (net θ X)) 0 t
  rw [Scene.rotation,Scene.w,j]
  unfold atPath
  change _ = e*(_ - 2*d.seed 0 t*pair (d.vector 0 t)
    (times (scene (frames ι X) (D ι (net θ X)) (grad ι θ) 0 t).M (perp (d.vector 0 t)))/_)
  ring

end Resonance

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The model shear matrix is bounded on the clock interval: `‖c.target x‖ ≤ 4` for `x ∈ [0, 3]`
(maximum of the absolute entries). -/
lemma Cycle.target_le (c : Cycle) (x : ℝ) (i : x∈Icc 0 3) : ‖c.target x‖ ≤ 4 := by
  have p : |x/c.ρ| ≤ 4 := by
    rw [abs_div,abs_of_nonneg i.1,abs_of_pos c.rt,div_le_iff₀ c.rt]
    linarith [c.rt_low,i.2]
  have m (a b : ℝ) (u : 0≤a) (q : a≤1) (v : 0≤b) (h : b≤1) :
      |x/c.ρ*a*b| ≤ 4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg u,abs_of_nonneg v]
    exact (mul_le_of_le_one_right (by positivity) h).trans ((mul_le_of_le_one_right
      (abs_nonneg _) q).trans p)
  have l := c.low.le
  have a := c.pos.le
  simp only [target, Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_neg]
  exact ⟨⟨m _ _ l c.high a c.le,m _ _ l c.high l c.high⟩,
    m _ _ a c.le a c.le,m _ _ a c.le l c.high⟩

/-- Dominance of the model shear on the cycle `c` for the scene `σ` (the dominance condition of the
companion, "From one return to infinitely many"): for all clock times `x ∈ [0, 3]` the velocity
gradient `M = (σ ·).M` is
within `δ¹⁰ g` of `g S(x)` and the temperature gradient `b = (σ ·).g` is within `δ¹⁰ G` of `-G ν`,
where `S = c.target` and `ν = (δ, L)`. In applications `σ` is the central scene of a material
solution (`Active.drive`) and this is the inductive hypothesis, which `Fitted.dominant` passes to
the next cycle. -/
structure Dominant (c : Cycle) (σ : ℝ → Scene) : Prop where
  /-- For `x ∈ [0, 3]`: `‖M(c.clock x) - g S(x)‖ ≤ δ¹⁰ g` (maximum of the absolute entries). -/
  vel : ∀ x ∈ Icc (0:ℝ) 3, ‖(σ (c.clock x)).M - c.g • c.target x‖ ≤ c.δ^10*c.g
  /-- For `x ∈ [0, 3]`: `‖b(c.clock x) + G ν‖ ≤ δ¹⁰ G` (maximum of the absolute components). -/
  heat : ∀ x ∈ Icc (0:ℝ) 3, ‖(σ (c.clock x)).g + c.G • c.ν‖ ≤ c.δ^10*c.G

namespace Dominant
variable (a : Dominant c σ)
include a
/-- Dominance implies the hypotheses `Shearing c σ` of the return analysis: the velocity bound is
the same and the temperature bound at clock time `0` gives `|-b₂(τ)/G - L| ≤ δ¹⁰`. -/
lemma shear : Shearing c σ := by
  have b := a.heat 0 ⟨le_rfl,by norm_num⟩
  rw [c.zero] at b
  have l : |(σ c.t).g.2+c.G*c.L| ≤ c.δ^10*c.G := (abs_snd _).trans b
  refine ⟨a.vel,?_⟩
  rw [show -(σ c.t).g.2/c.G-c.L = -((σ c.t).g.2+c.G*c.L)/c.G from by
    have q := c.magnitude
    field_simp
    ring,abs_div,abs_neg,abs_of_pos c.magnitude,div_le_iff₀ c.magnitude]
  exact l

/-- Under `Dominant c σ` the velocity gradient satisfies `‖M(t)‖ ≤ 5 g` for every time `t` in
`c.band`. -/
lemma speed (i : t ∈ c.band) : ‖(σ t).M‖ ≤ 5*c.g := by
  obtain ⟨x,h,rfl⟩ := c.onto i
  have b := (norm_sub_norm_le _ _).trans (a.vel x h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos c.speed] at b
  linarith only [b,mul_le_mul_of_nonneg_left (c.target_le x h) c.speed.le,
    mul_le_mul_of_nonneg_right (pow_le_one₀ c.pos.le c.le (n:=10)) c.speed.le]

/-- Under `Dominant c σ` the temperature gradient satisfies `‖b(t)‖ ≤ 2 G` for every time `t` in
`c.band`. -/
lemma temp (i : t ∈ c.band) : ‖(σ t).g‖ ≤ 2*c.G := by
  obtain ⟨x,h,rfl⟩ := c.onto i
  have b := a.heat x h
  rw [←sub_neg_eq_add] at b
  have d := (norm_sub_norm_le _ _).trans b
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos c.magnitude] at d
  have k : ‖c.ν‖ ≤ 1 :=
    (sqrt_sq_lower _).trans (by rw [c.unit,Real.sqrt_one])
  linarith only [d,mul_le_mul_of_nonneg_left k c.magnitude.le,
    mul_le_mul_of_nonneg_right (pow_le_one₀ c.pos.le c.le (n:=10)) c.magnitude.le]

end Dominant

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The state at the start of a cycle `c` as seen by a wave that has just returned (companion, "How
the returned wave becomes the next shear"); in applications `c` is the next cycle of a `Reentry`
(`Passage.after`). The trajectory `m` with amplitude `e > 0` is transported by the scene `σ`; at the
start time `τ = c.t` its first amplitude vanishes, `e |k| B = G` and the unit covector is `-(δ, L)`;
and the gradients of `σ` are negligible on the new scale: `2 ‖M‖ ≤ δ¹⁶ g` on `c.band` and
`2 ‖b(τ)‖ ≤ δ¹⁶ G`. -/
structure After (c : Cycle) (σ : ℝ → Scene) (m : Return.Motion T M H β) (e : ℝ) : Prop where
  /-- The cycle ends within the lifetime of the trajectory: `c.stop ≤ T`. -/
  valid : c.stop ≤ T
  /-- The trajectory is transported by the scene on `[0, T]` (`AlongFlow`). -/
  follows : AlongFlow m σ
  /-- The amplitude is positive: `0 < e`. -/
  pos : 0<e
  /-- The first amplitude vanishes at the start time: `m.A c.t = 0`. -/
  turn : m.A c.t = 0
  /-- Normalization: `e` times the gain `|k| B` at the start time is `G = g²`. -/
  norm : e*m.gain c.t = c.G
  /-- First component of the unit covector at the start time: `X/|k| = -δ`. -/
  first : m.X c.t/m.length c.t = -c.δ
  /-- Second component of the unit covector at the start time: `Y/|k| = -L`. -/
  second : m.Y c.t/m.length c.t = -c.L
  /-- The velocity gradient of the scene is small on the cycle: `2 ‖M(t)‖ ≤ δ¹⁶ g` for
  `t ∈ c.band`. -/
  speed : ∀ t ∈ c.band, 2*‖(σ t).M‖ ≤ c.δ^16*c.g
  /-- The temperature gradient of the scene is small at the start time: `2 ‖b(c.t)‖ ≤ δ¹⁶ G`. -/
  heat : 2*‖(σ c.t).g‖ ≤ c.δ^16*c.G

namespace After
variable (a : After c σ m e)

include a
/-- Under `After c σ m e` the start time `c.t` lies in `[0, T]`. -/
lemma now : c.t ∈ Icc 0 T := ⟨c.start,c.span.le.trans a.valid⟩
/-- Under `After c σ m e` the covector length at the start time is positive: `0 < |k(c.t)|`. -/
lemma length : 0 < m.length c.t := m.pos c.t a.now
/-- Under `After c σ m e` the amplitude `B` is positive at the start time: `0 < m.B c.t`. -/
lemma active : 0 < m.B c.t := m.positive c.t a.now

/-- Under `After c σ m e` the rescaled buoyancy coefficient is tiny: `|β/(G |k(c.t)|)| ≤ δ¹⁶`. -/
lemma flux : |β/(c.G*m.length c.t)| ≤ c.δ^16 := by
  have h : ‖(m.X c.t,m.Y c.t)‖ ≤ m.length c.t := by
    have k := sqrt_sq_lower (m.X c.t,m.Y c.t)
    simpa only [Return.Motion.length,Return.Motion.mass,sq,pair,pow_two] using k
  rw [abs_div,abs_of_pos (mul_pos c.magnitude a.length),
    div_le_iff₀ (mul_pos c.magnitude a.length)]
  rw [congrArg abs (a.follows.right _ a.now),abs_neg]
  apply (pair_le _ _).trans
  rw [perp_norm,←mul_assoc]
  exact mul_le_mul a.heat h (norm_nonneg _) (by have p := c.magnitude;positivity)

/-- Under `After c σ m e`, for every time `t` in `c.band` the velocity gradient satisfies
`‖M(t)‖ ≤ δ¹⁵ · δ ρ g` (the factor `δ ρ g` is the frequency of the cycle). -/
lemma small_speed (h : t ∈ c.band) : ‖(σ t).M‖ ≤ c.δ^15*c.frequency := by
  have b := a.speed t h
  have l := c.rt_low
  have d := c.speed
  have r := c.pos
  rw [Cycle.frequency,←mul_assoc,←mul_assoc,←pow_succ,show (15+1:ℕ)=16 from rfl]
  nlinarith only [b,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ c.δ^16),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (by positivity : 0 ≤ c.δ^16)) d.le, show 0 ≤ c.δ^16*c.g by positivity]

/-- Under `After c σ m e`, for every time `t` in `c.band` both components of the covector velocity
satisfy `|V t|, |W t| ≤ δ¹⁵ (|X t| + |Y t|) · δ ρ g`. -/
lemma components (h : t ∈ c.band) :
    |m.V t| ≤ c.δ^15*(|m.X t| + |m.Y t|)*c.frequency ∧
    |m.W t| ≤ c.δ^15*(|m.X t| + |m.Y t|)*c.frequency := by
  have i := a.follows.velocity t (c.time a.valid h)
  have k (z : Plane) (q : ‖z‖ ≤ ‖(σ t).M‖) :
      |pair z (m.X t,m.Y t)| ≤ c.δ^15*(|m.X t| + |m.Y t|)*c.frequency := by
    rw [pair, mul_right_comm, mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have r := q.trans (a.small_speed h)
    exact add_le_add (mul_le_mul_of_nonneg_right ((abs_fst _).trans r) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right ((abs_snd _).trans r) (abs_nonneg _))
  have x := congrArg Prod.fst i
  have y := congrArg Prod.snd i
  simp only [times,Prod.fst_neg,Prod.snd_neg] at x y
  rw [x,y,abs_neg,abs_neg]
  exact ⟨k _ ((le_max_left _ _).trans (turn_norm _).le),
    k _ ((le_max_right _ _).trans (turn_norm _).le)⟩

end After

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

namespace After
variable (a : After c σ m e)

/-- Chain rule for the clock of a cycle: if `f` has derivative `y` at `c.clock x`, then
`z ↦ f (c.clock z)` has derivative `y/(δ ρ g)` at `x`. -/
lemma adjust {c : Cycle} {x y : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f y (c.clock x)) :
    HasDerivAt (fun z => f (c.clock z)) (y/c.frequency) x :=
  Return.ShearWindow.time_change h

/-- The rescaled returned wave of the companion ("How the returned wave becomes the next shear") as
a `Return.Returned c.δ c.L c.ρ`. In the clock variable `x` of `c`, with `K₀ = |k(c.t)|` and
everything evaluated at the physical time `c.clock x`: the covector is `k/K₀`, its clock derivative
is `k'/(δ ρ g K₀)`, the pair is `A₁ = e A/g`, `B₁ = B/B(c.t)`, and the rescaled buoyancy coefficient
is `flux = β/(G K₀)`. -/
def returned (a : After c σ m e) : Return.Returned c.δ c.L c.ρ where
  X x := m.X (c.clock x) / m.length c.t
  Y x := m.Y (c.clock x) / m.length c.t
  V x := m.V (c.clock x) / c.frequency / m.length c.t
  W x := m.W (c.clock x) / c.frequency / m.length c.t
  A x := e * m.A (c.clock x) / c.g
  B x := m.B (c.clock x) / m.B c.t
  flux := β / (c.G*m.length c.t)
  pos := c.pos
  small := c.tiny
  up := c.up
  circle := c.circle
  root := c.root
  rt := c.rt
  start := by rw [c.zero];exact a.first
  second := by rw [c.zero];exact a.second
  turn := by rw [c.zero,a.turn,mul_zero,zero_div]
  amp := by rw [c.zero,div_self a.active.ne']
  err := a.flux
  dx x h := (adjust (m.dx _ (c.time a.valid (c.into h)))).div_const _
  dy x h := (adjust (m.dy _ (c.time a.valid (c.into h)))).div_const _
  v x h := by
    rw [abs_div,abs_div,abs_div,abs_div,abs_of_pos a.length,abs_of_pos c.freq_pos,←add_div,
      ←mul_div_assoc,div_le_div_iff_of_pos_right a.length,div_le_iff₀ c.freq_pos]
    exact (a.components (c.into h)).1
  w x h := by
    rw [abs_div,abs_div,abs_div,abs_div,abs_of_pos a.length,abs_of_pos c.freq_pos,←add_div,
      ←mul_div_assoc,div_le_div_iff_of_pos_right a.length,div_le_iff₀ c.freq_pos]
    exact (a.components (c.into h)).2
  da x h := by
    apply (((adjust (m.da _ (c.time a.valid (c.into h)))).const_mul e).div_const _).congr_deriv
    have i := a.length
    have k := c.speed
    have b := a.active
    have d := c.pos
    have r := c.rt
    have l := m.nz _ (c.time a.valid (c.into h))
    have eq : e*(m.length c.t*m.B c.t) = c.g^2 := a.norm
    rw [Cycle.frequency]
    field_simp
    linear_combination m.X (c.clock x)*m.B (c.clock x)*eq
  db x h := by
    apply ((adjust (m.db _ (c.time a.valid (c.into h)))).div_const _).congr_deriv
    have i := a.length
    have k := c.speed
    have b := a.active
    have d := c.pos
    have r := c.rt
    have l := m.nz _ (c.time a.valid (c.into h))
    have eq : e*(m.length c.t*m.B c.t) = c.g^2 := a.norm
    rw [Cycle.frequency,Cycle.G,div_pow,div_pow,←add_div]
    field_simp
    linear_combination -β*m.A (c.clock x)*eq

end After

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- The principal change of the velocity gradient made by the wave of amplitude `e` carried by `m`,
at time `t`: `shear k (e A) = (e A/|k|²) k^⊥ ⊗ k`, with `k = (X t, Y t)`, `A = m.A t` and
`k^⊥ = (-k₂, k₁)`. -/
def gust (m : Return.Motion T M H β) (e t : ℝ) :=
  shear (m.X t,m.Y t) (e*m.A t)
/-- The principal change of the temperature gradient made by the wave of amplitude `e` carried by
`m`, at time `t`: the vector `e B(t) k(t)` with `k = (X t, Y t)`. -/
def liftHeat (m : Return.Motion T M H β) (e t : ℝ) :=
  byScalar (e*m.B t) (m.X t,m.Y t)

/-- Scaling of the shear matrix `shear k a = (a/|k|²) k^⊥ ⊗ k`: it is invariant under `k ↦ k/p` for
`p > 0` and linear in the amplitude, so `shear (x/p, y/p) (a/g) = g⁻¹ • shear (x, y) a` for all real
`a, x, y, g`. -/
lemma shear_scale {p : ℝ} (h : 0<p) (a x y g : ℝ) :
    shear (x/p,y/p) (a/g) = g⁻¹ • shear (x,y) a := by
  have k : sq (x/p,y/p) = sq (x,y) / p^2 := by
    simp only [sq,pair,div_mul_div_comm,←add_div,pow_two]
  rw [shear,k,div_div_eq_mul_div,shear]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [outer,byScalar,perp,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp

namespace After
variable (a : After c σ m e)

/-- Under `After c σ m e`, for every real `x` the principal velocity change at the physical time
`c.clock x` is `g` times the shear matrix of the rescaled wave `a.returned`:
`gust m e (c.clock x) = g • shear (X₁ x, Y₁ x) (A₁ x)`. -/
lemma gust_eq (x : ℝ) : gust m e (c.clock x) = c.g •
    shear (a.returned.X x,a.returned.Y x) (a.returned.A x) := by
  dsimp only [returned]
  rw [shear_scale a.length,smul_inv_smul₀ c.speed.ne']
  rfl

/-- Under `After c σ m e`, for every real `x` the principal temperature change at the physical time
`c.clock x` is `G` times that of the rescaled wave `a.returned`:
`liftHeat m e (c.clock x) = G • (B₁ x) (X₁ x, Y₁ x)`. -/
lemma temp_eq (x : ℝ) : liftHeat m e (c.clock x) =
    c.G • byScalar (a.returned.B x) (a.returned.X x,a.returned.Y x) := by
  dsimp only [returned,liftHeat,byScalar]
  have p := a.length
  have i := a.active
  rw [←a.norm,Return.Motion.gain]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp

end After

/-- The entries of the shear matrix: `shear (x, y) a` has rows `-(a y/(x² + y²)) (x, y)` and
`(a x/(x² + y²)) (x, y)`. -/
lemma shear_entries (x y a : ℝ) :
    shear (x,y) a = ((-(a*y*x/(x^2+y^2)),-(a*y*y/(x^2+y^2))),
       (a*x*x/(x^2+y^2),a*x*y/(x^2+y^2))) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [shear,byScalar,sq,pair,perp,outer,pow_two,div_eq_mul_inv] <;> ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

namespace After
variable (a : After c σ m e)

include a
/-- Under `After c σ m e` the principal velocity change follows the model shear of the cycle:
`‖gust m e (c.clock x) - g S(x)‖ ≤ δ¹¹ g` for `x ∈ [0, 3]`, with `S = c.target` (companion, "Closing
the central estimates and starting from rest"). -/
lemma gust_near (x : ℝ) (i : x∈Icc 0 3) :
    ‖gust m e (c.clock x) - c.g • c.target x‖ ≤ c.δ^11*c.g := by
  rw [a.gust_eq,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos c.speed,mul_comm c.g]
  apply mul_le_mul_of_nonneg_right _ c.speed.le
  let w := a.returned
  have h := w.pair_change x i
  have r := w.entry i h.2 h.1 w.lp.le w.lu w.pos.le w.du
  have t := w.entry i h.2 h.2 w.lp.le w.lu w.lp.le w.lu
  have v := w.entry i h.1 h.1 w.pos.le w.du w.pos.le w.du
  have d := w.entry i h.1 h.2 w.pos.le w.du w.lp.le w.lu
  rw [shear_entries]
  simp only [Cycle.target,Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,max_le_iff,
    sub_neg_eq_add,neg_sub_left,abs_neg]
  rw [add_comm] at r t
  exact ⟨⟨r,t⟩,v,d⟩

/-- Under `After c σ m e` the principal temperature change is close to `-G ν`:
`‖liftHeat m e (c.clock x) + G ν‖ ≤ δ¹¹ G` for `x ∈ [0, 3]`, with `ν = (δ, L)`. -/
lemma temp_near (x : ℝ) (i : x∈Icc 0 3) :
    ‖liftHeat m e (c.clock x) + c.G • c.ν‖ ≤ c.δ^11*c.G := by
  rw [a.temp_eq,←smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos c.magnitude,mul_comm c.G]
  apply mul_le_mul_of_nonneg_right _ c.magnitude.le
  let w := a.returned
  have h := w.pair_change x i
  exact max_le (w.heat i h.1 w.pos.le w.du) (w.heat i h.2 w.lp.le w.lu)

end After

/-- The hypotheses under which dominance on the cycle `c` passes from the old scene `σ` to a new
scene `τ` obtained by adding the wave carried by `m` with amplitude `e`, up to an error `γ`:
`After c σ m e` holds; on `c.band` the gradients of `τ` differ from those of `σ` plus the principal
changes `gust`, `liftHeat` by at most `γ`; and the old gradients plus `γ` are at most `δ¹¹ g`,
respectively `δ¹¹ G`. -/
structure Fitted (c : Cycle) (σ τ : ℝ → Scene) (m : Return.Motion T M H β)
    (e γ : ℝ) : Prop where
  /-- The old scene and the wave satisfy `After c σ m e`. -/
  back : After c σ m e
  /-- Velocity gradient of the new scene: `‖M_τ(t) - (M_σ(t) + gust m e t)‖ ≤ γ` for
  `t ∈ c.band`. -/
  errorM : ∀ t ∈ c.band, ‖(τ t).M-((σ t).M+gust m e t)‖ ≤ γ
  /-- Temperature gradient of the new scene: `‖b_τ(t) - (b_σ(t) + liftHeat m e t)‖ ≤ γ` for
  `t ∈ c.band`. -/
  errorG : ∀ t ∈ c.band, ‖(τ t).g-((σ t).g+liftHeat m e t)‖ ≤ γ
  /-- The old velocity gradient and the error are small on the new scale: `‖M_σ(t)‖ + γ ≤ δ¹¹ g` for
  `t ∈ c.band`. -/
  vel : ∀ t ∈ c.band, ‖(σ t).M‖ + γ ≤ c.δ^11*c.g
  /-- The old temperature gradient and the error are small on the new scale: `‖b_σ(t)‖ + γ ≤ δ¹¹ G`
  for `t ∈ c.band`. -/
  heat : ∀ t ∈ c.band, ‖(σ t).g‖ + γ ≤ c.δ^11*c.G

/-- Triangle inequality with three terms in a normed group: if `‖u - (v + w)‖ ≤ ε`, `‖v‖ + ε ≤ ℓ`
and `‖w - x‖ ≤ ℓ`, then `‖u - x‖ ≤ 2ℓ`. -/
lemma fit_triple {E : Type*} [NormedAddCommGroup E] {u v w x : E} {ε ℓ : ℝ}
    (i : ‖u-(v+w)‖ ≤ ε) (j : ‖v‖+ε ≤ ℓ) (k : ‖w-x‖ ≤ ℓ) : ‖u-x‖ ≤ 2*ℓ := by
  rw [show u-x = (u-(v+w)) + (v+(w-x)) from by abel]
  linarith only [i,j,k,norm_add_le (u-(v+w)) (v+(w-x)),norm_add_le v (w-x)]

/-- For a cycle and `u ≥ 0`, `2 δ¹¹ u ≤ δ¹⁰ u` (because `δ ≤ 1/1000`). -/
lemma Cycle.perturb (c : Cycle) (u : ℝ) (a : 0 ≤ u) : 2*(c.δ^11*u) ≤ c.δ^10*u := by
  have h := c.pos
  rw [←mul_assoc,pow_succ]
  have l : 0 ≤ c.δ^10 := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right c.tiny l,l]) a

/-- Closing the central estimates: if `Fitted c σ τ m e γ` holds, then the new scene `τ` satisfies
`Dominant c τ`. The two errors of size `δ¹¹` (old gradients plus `γ`, and the distance of the
principal changes from their targets) add up to at most `δ¹⁰`. -/
lemma Fitted.dominant {τ : ℝ → Scene} {γ : ℝ} (a : Fitted c σ τ m e γ) :
    Dominant c τ := by
  constructor
  · intro x i
    exact (fit_triple (a.errorM _ (c.into i)) (a.vel _ (c.into i))
      (a.back.gust_near x i)).trans (c.perturb _ c.speed.le)
  intro x i
  have k := a.back.temp_near x i
  rw [←sub_neg_eq_add] at k ⊢
  exact (fit_triple (a.errorG _ (c.into i)) (a.heat _ (c.into i)) k).trans
    (c.perturb _ c.magnitude.le)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- Separation of two consecutive cycles, the old one `c` and the new one `j` (companion, "How the
returned wave becomes the next shear"): `c.g ≥ 1`, the new inclination is between `2/5` and `3/5` of
the old, `j` starts strictly between the early time of `c` and its clock time `21/10`, and the speed
scales are separated by `100 c.g ≤ j.δ¹⁶ j.g`. -/
structure Spaced (c j : Cycle) : Prop where
  /-- The old speed scale is at least one: `1 ≤ c.g`. -/
  one : 1 ≤ c.g
  /-- Lower bound for the new inclination: `2/5 · c.δ ≤ j.δ`. -/
  lo : 2/5*c.δ ≤ j.δ
  /-- Upper bound for the new inclination: `j.δ ≤ 3/5 · c.δ`. -/
  hi : j.δ ≤ 3/5*c.δ
  /-- The new cycle starts after the early time of the old one: `c.early < j.t`. -/
  early : c.early < j.t
  /-- The new cycle starts before the old clock reaches `21/10`. -/
  late : j.t < c.clock (21/10)
  /-- Separation of the speed scales: `100 c.g ≤ j.δ¹⁶ j.g`. -/
  gap : 100*c.g ≤ j.δ^16*j.g

namespace Spaced
variable (s : Spaced c j)
include s

/-- For separated cycles, `100 c.g ≤ j.g`. -/
lemma stride : 100*c.g ≤ j.g := s.gap.trans
  (mul_le_of_le_one_left j.speed.le (pow_le_one₀ j.pos.le j.le))

/-- For separated cycles the speed scale increases: `c.g < j.g`. -/
lemma level : c.g < j.g := by linarith [s.stride,c.speed]
/-- For separated cycles the new speed scale is at least one: `1 ≤ j.g`. -/
lemma unit : 1 ≤ j.g := s.one.trans s.level.le
/-- For separated cycles the new cycle starts after the old one: `c.t < j.t`. -/
lemma start : c.t < j.t := c.start_lt.trans s.early

/-- For separated cycles the new frequency is at least four times the old:
`4 c.δ c.ρ c.g ≤ j.δ j.ρ j.g`. -/
lemma frequency : 4*c.frequency ≤ j.frequency := by
  have a : c.frequency ≤ c.δ*c.g := by
    unfold Cycle.frequency
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right c.pos.le c.rt_high) c.speed.le
  have x := mul_le_mul s.lo j.rt_low (by norm_num) j.pos.le
  have l := mul_le_mul x s.stride (mul_nonneg (by norm_num) c.speed.le) j.ap.le
  apply le_trans (mul_le_mul_of_nonneg_left a (by norm_num))
  apply le_trans _ l
  linarith only [mul_pos c.pos c.speed]

/-- For separated cycles the new cycle ends before the old one: `j.stop < c.stop`. -/
lemma finish : j.stop < c.stop := by
  have a : 3/j.frequency ≤ (9/10)/c.frequency := by
    rw [div_le_div_iff₀ j.freq_pos c.freq_pos]
    linarith [s.frequency,c.freq_pos]
  have b : c.clock (21/10)+(9/10)/c.frequency = c.stop := by
    rw [Cycle.stop,Cycle.clock,Cycle.clock,add_assoc,←add_div]
    norm_num
  rw [←b]
  exact add_lt_add_of_lt_of_le s.late a

/-- For separated cycles the time interval of the new cycle is contained in that of the old:
`j.band ⊆ c.band`. -/
lemma sub : j.band ⊆ c.band :=
  Icc_subset_Icc s.start.le s.finish.le

/-- For separated cycles the temperature scales are separated: `100 c.G ≤ j.δ¹⁶ j.G`. -/
lemma square : 100*c.G ≤ j.δ^16*j.G := by
  have i := mul_le_mul s.gap s.level.le c.speed.le
    (mul_nonneg (pow_nonneg j.pos.le _) j.speed.le)
  unfold Cycle.G
  linarith only [i]

/-- For separated cycles and `γ ≤ 1`: `5 c.g + γ ≤ j.δ¹¹ j.g`, so the old velocity gradient (at most
`5 c.g`) and the error `γ` are small on the new scale. -/
lemma speed {γ : ℝ} (h : γ≤1) : 5*c.g+γ ≤ j.δ^11*j.g := by
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one j.pos.le j.le (show 11≤(16:ℕ) by decide)) j.speed.le
  linarith only [h,s.one,s.gap,u]

/-- For separated cycles and `γ ≤ 1`: `2 c.G + γ ≤ j.δ¹¹ j.G`, so the old temperature gradient (at
most `2 c.G`) and the error `γ` are small on the new scale. -/
lemma heat {γ : ℝ} (h : γ≤1) : 2*c.G+γ ≤ j.δ^11*j.G := by
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one j.pos.le j.le (show 11≤(16:ℕ) by decide)) j.magnitude.le
  have y : 1 ≤ c.G := one_le_pow₀ s.one
  linarith only [h,y,s.square,u]

end Spaced

/-- A return gives separated cycles: if `Reentry c j σ m e` holds, `1 ≤ c.g` and the next speed
scale satisfies `100 c.g ≤ (2/5 · c.δ)¹⁶ j.g`, then `Spaced c j`. -/
lemma Reentry.spaced (v : Reentry c j σ m e) (y : 1≤c.g)
    (g : 100*c.g ≤ (2/5*c.δ)^16*j.g) : Spaced c j :=
  ⟨y,v.lo,v.hi,v.early,v.late,g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) c.pos.le) v.lo _) j.speed.le)⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T M H β g e t δ L ρ : ℝ}

variable {c j : Cycle} {m : Return.Motion T M H β} {σ : ℝ → Scene}

/-- After a return the old scene is negligible on the new scale: if `Passage c σ m`, `Dominant c σ`,
`Reentry c j σ m e` and `Spaced c j` hold, then `After j σ m e` holds for the next cycle `j`. -/
lemma Passage.after (u : Passage c σ m) (a : Dominant c σ) (v : Reentry c j σ m e)
    (s : Spaced c j) : After j σ m e := by
  refine ⟨s.finish.le.trans u.valid,u.follows,v.pos,v.turn,v.norm,v.first,v.second,?_,?_⟩
  · intro t i
    linarith only [a.speed (s.sub i),s.gap,c.speed]
  have k := s.sub (show j.t ∈ j.band from ⟨le_rfl,j.span.le⟩)
  linarith only [a.temp k,s.square,c.magnitude]

/-- If `Passage c σ m`, `Dominant c σ`, `Reentry c j σ m e` and `Spaced c j` hold, `γ ≤ 1`, and on
`j.band` a scene `τ` satisfies `‖M_τ - (M_σ + gust m e)‖ ≤ γ` and
`‖b_τ - (b_σ + liftHeat m e)‖ ≤ γ`, then `Fitted j σ τ m e γ` holds. -/
lemma Passage.fitted (u : Passage c σ m) (a : Dominant c σ) (v : Reentry c j σ m e)
    (s : Spaced c j) {γ : ℝ} (b : γ ≤ 1) {τ : ℝ → Scene}
    (k : ∀ t ∈ j.band, ‖(τ t).M-((σ t).M+gust m e t)‖ ≤ γ ∧
      ‖(τ t).g-((σ t).g+liftHeat m e t)‖ ≤ γ) :
    Fitted j σ τ m e γ :=
  ⟨u.after a v s,fun t i => (k t i).1,fun t i => (k t i).2,
    fun _ i => (add_le_add_left (a.speed (s.sub i)) _).trans (s.speed b),
    fun _ i => (add_le_add_left (a.temp (s.sub i)) _).trans (s.heat b)⟩

/-- If `Reentry c j σ m e` holds and the lifetime of the trajectory ends with the old cycle
(`T = c.stop`), then `e · m.gain t ≤ 12 j.G` for all `t ∈ [0, T]`. -/
lemma Reentry.absolute (v : Reentry c j σ m e) (k : T = c.stop) (t : ℝ)
    (h : t ∈ Icc 0 T) : e*m.gain t ≤ 12*j.G :=
  v.bound t (by rwa [←k])

/-- If `Reentry c j σ m e` holds, the initial gain is small: `c.factor · (e · m.gain 0) ≤ 2 j.G`. -/
lemma Reentry.initial (v : Reentry c j σ m e) : c.factor*(e*m.gain 0) ≤ 2*j.G :=
  v.boost _ ⟨le_rfl,c.start.trans c.start_lt.le⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

omit [NormedSpace ℝ P] in
/-- For `t ∈ [0, T]` the principal velocity change of the central trajectory `d.path` is the shear
matrix of the beam: `gust d.path e t = d.shear e t`. -/
lemma Beam.gust (d : Beam ht M H l β) (e : ℝ) (t : Time T) :
    Fiber.gust d.path e t = d.shear e t := by
  rw [Fiber.gust,d.path_k,d.path_a]
  rfl

omit [NormedSpace ℝ P] in
/-- For `t ∈ [0, T]` the principal temperature change of the central trajectory `d.path` is the
gradient vector of the beam: `liftHeat d.path e t = d.gradient e t`. -/
lemma Beam.heat_eq (d : Beam ht M H l β) (e : ℝ) (t : Time T) :
    liftHeat d.path e t = d.gradient e t := by
  rw [liftHeat,d.path_b,d.path_k]
  rfl

omit [NormedSpace ℝ P] in
/-- For `0 < e` the amplitude is controlled by the initial gain of the beam at the central
parameter: `e ≤ l · d.gain e 0 t₀` at the initial time `t₀ = 0`. -/
lemma Beam.init_le (d : Beam ht M H l β) (u : 0<e) :
    e ≤ l*d.gain e 0 (start ht) := by
  have j := d.gauge_le u 0 (start ht)
  rwa [d.gauge_eq,d.amp_init,mul_one] at j


end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
variable {G' W' H' D' ε : ℝ}

open Signal
variable {E' γ : ℝ}

namespace StepMade
variable {sh} (go : sh.StepMade B R K δ E' ε γ Q)

variable {c j' : Cycle}

include go

/-- Central effect of an insertion step. Let `go` be a completed step `Sprout.StepMade` for the beam
`d` on the solution `(θ, X)`, producing the new solution with embedding `tower ι n δ`, temperature
`temp d ι θ X n u' f u v δ` and body `Q` over `P × ℝ`. Then for every `t ∈ [0, T]` the central scene
`τ` of the new solution and the central scene `v` of the old one satisfy
`‖M_τ - (M_v + gust d.path e t)‖ ≤ γ` and `‖b_τ - (b_v + liftHeat d.path e t)‖ ≤ γ`. -/
lemma coast (t : ℝ) (h : t ∈ Icc 0 T) :
    let τ := track ht (tower ι n δ) (temp d ι θ X n u' f u v δ) Q
    let v := track ht ι θ X
    ‖(τ t).M-((v t).M+gust d.path e t)‖ ≤ γ ∧
      ‖(τ t).g-((v t).g+liftHeat d.path e t)‖ ≤ γ := by
  let t' : Time T := ⟨t,h⟩
  change ‖(track ht _ _ _ t').M-((track ht _ _ _ t').M+gust d.path e t')‖ ≤ γ ∧
    ‖(track ht _ _ _ t').g-((track ht _ _ _ t').g+liftHeat d.path e t')‖ ≤ γ
  rw [track_eq,track_eq,d.gust,d.heat_eq]
  exact go.central t'

/-- Dominance for the next exact solution (companion, "Closing the central estimates and starting
from rest"). Let `go` be a completed insertion step with tolerance `γ ≤ 1`, and assume for the old
central scene `track ht ι θ X` and the central trajectory `d.path` that `Passage c`, `Dominant c`,
`Reentry c j'` (with the amplitude `e` of the step) and `Spaced c j'` hold. Then the central scene
of the new solution satisfies `Dominant j'`. -/
lemma dominant (b : γ≤1) (k : Passage c (track ht ι θ X) d.path)
    (h : Dominant c (track ht ι θ X)) (j : Reentry c j' (track ht ι θ X) d.path e)
    (s : Spaced c j') :
    Dominant j' (track ht (tower ι n δ) (temp d ι θ X n u' f u v δ) Q) :=
  (k.fitted h j s b (fun t l => go.coast t (c.time k.valid (s.sub l)))).dominant

end StepMade
end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {R : ℝ} {σ' : ℝ} {σ₁ : ℝ → Scene}

namespace Reentry
omit [NormedSpace ℝ P]
variable (v' : Reentry c j' σ₁ d.path e)
include v'

/-- If `Reentry c j' σ₁ d.path e` holds for the central trajectory of the beam and `T = c.stop`,
then the beam gain at the central parameter satisfies `d.gain e 0 t ≤ 12 j'.G` for all
`t ∈ [0, T]`. -/
lemma gain (k : T=c.stop) (t : Time T) : d.gain e 0 t ≤ 12*j'.G := by
  rw [←d.path_gain]
  exact v'.absolute k _ t.property

/-- If `Reentry c j' σ₁ d.path e` holds, then up to the early time of `c` the beam gain is small:
`d.gain e 0 t ≤ 2 j'.G / c.factor` for `t ∈ [0, T]` with `t ≤ c.early`. -/
lemma small (t : Time T) (h : t.val ≤ c.early) : d.gain e 0 t ≤ 2*j'.G/c.factor := by
  rw [←d.path_gain,le_div_iff₀ (show 0 < c.factor from Real.exp_pos _),mul_comm]
  exact v'.boost _ ⟨t.property.1,h⟩

/-- If `Reentry c j' σ₁ d.path e` holds, the amplitude satisfies `e ≤ l · (2 j'.G / c.factor)`,
where `l` is the size constant of the beam. -/
lemma amplitude : e ≤ l*(2*j'.G/c.factor) :=
  (d.init_le v'.pos).trans (mul_le_mul_of_nonneg_left
    (v'.small (start ht) (c.start.trans c.start_lt.le)) (d.data 0).lp.le)

/-- If `Reentry c j' σ₁ d.path e` holds and `T = c.stop`, the weight `w` of the gauge
`gauges (d.first _) 0` at the central parameter has sup norm at most `l · 12 j'.G`. -/
lemma gauge (k : T=c.stop) :
    ‖(gauges (d.first v'.pos) 0).w‖ ≤ l*(12*j'.G) :=
  d.gauge_norm v'.pos 0 (v'.gain k)

/-- If `Reentry c j' σ₁ d.path e` holds, then for `t ∈ [0, T]` with `t ≤ c.early` the weight `w` of
the gauge `gauges (d.first _) 0` at the central parameter satisfies
`w t ≤ l · (2 j'.G / c.factor)`. -/
lemma early_clock (t : Time T) (h : t.val ≤ c.early) :
    (gauges (d.first v'.pos) 0).w t ≤ l*(2*j'.G/c.factor) :=
  (d.gauge_le v'.pos 0 t).trans (mul_le_mul_of_nonneg_left (v'.small t h) (d.data 0).lp.le)

end Reentry

/-- One-sided bound for the torque at the central parameter. Assume
`Reentry c j' (track ht ι θ X) d.path e` with `T = c.stop`, the beam `d` in resonance with the
material solution `(θ, X)` in the direction `n`, `Material ι Γ ht i' r A θ X`, the bound `‖M‖ ≤ R`
for the velocity gradient of the central scene at all times in `[0, T]`, `0 ≤ σ'` and
`(1 + 16 T R) (2 j'.G / c.factor) ≤ σ'`. Then `d.torque (frames ι X) n e 0 t ≤ σ'` for all
`t ∈ [0, T]`: before the early time of `c` the torque is small because the gain is, and afterwards
it is nonpositive by `Reentry.sign`. -/
lemma Reentry.pressure (v' : Reentry c j' (track ht ι θ X) d.path e) (k : T = c.stop)
    (i : Resonance d (frames ι X) (grad ι θ) n) (a : Material ι Γ ht i' r A θ X)
    (b : ∀ t, ‖(atPath ι θ X 0 t).M‖ ≤ R) (o : 0≤σ')
    (h : (1+16*T*R)*(2*j'.G/c.factor) ≤ σ') (t : Time T) :
    d.torque (frames ι X) n e 0 t ≤ σ' := by
  rcases le_total t.val c.early with j|j
  · have m := (norm_nonneg _).trans (b t)
    exact (le_abs_self _).trans ((i.torque_le (a.trueAt 0 t) v'.pos (b t)).trans
      ((mul_le_mul_of_nonneg_left (v'.small t j) (by positivity)).trans h))
  rw [i.torque_eq a]
  exact (mul_nonpos_of_nonneg_of_nonpos v'.pos.le
    (v'.sign t ⟨j,t.property.2.trans k.le⟩)).trans o

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

namespace Cycle

/-- The label covector for the cycle `c` and the scene `σ`: `n = Fᵀ e₁`, the first row of the
deformation matrix `F = (σ c.t).F` at the start time. The covector transported from the label `n`
equals `e₁ = (1, 0)` at the start time when `det F = 1`. -/
def direction (c : Cycle) (σ : ℝ → Scene) := times (turn (σ c.t).F) (1,0)

/-- The label covector is bounded by the deformation matrix: `‖c.direction σ‖ ≤ ‖(σ c.t).F‖`. -/
lemma direction_norm (c : Cycle) (σ : ℝ → Scene) :
    ‖c.direction σ‖ ≤ ‖(σ c.t).F‖ := by
  have e (F : Quad ℝ) : times (turn F) (1,0) = F.1 := by simp [times,pair,turn]
  rw [direction,e]
  exact le_max_left _ _

/-- If the scene at the start time satisfies `TrueAt` (in particular `det F = 1`), the label
covector `c.direction σ` is nonzero. -/
lemma direction_ne (c : Cycle) (σ : ℝ → Scene) (q : (σ c.t).TrueAt) :
    c.direction σ ≠ 0 := by
  intro h
  have b : (σ c.t).k (c.direction σ) = (1,0) := q.return (1,0)
  rw [h,Scene.k,covec,times_zero] at b
  exact zero_ne_one (congrArg Prod.fst b : (0:ℝ)=1)

/-- If the scene at the start time satisfies `TrueAt`, the label covector `n = c.direction σ`
satisfies `|(n · n)⁻¹| ≤ 8 ‖F‖²` with `F = (σ c.t).F`. -/
lemma direction_lower (c : Cycle) (σ : ℝ → Scene) (q : (σ c.t).TrueAt) :
    |(pair (c.direction σ) (c.direction σ))⁻¹| ≤ 8*‖(σ c.t).F‖^2 := by
  have h := pair_pos (c.direction_ne σ q)
  rw [abs_of_pos (inv_pos.mpr h),inv_le_iff_one_le_mul₀ h]
  have z := sq_lift (turn_norm (σ c.t).F).le
    ((det_turn _).trans q.det) (1,0)
  rwa [show sq ((1,0):Plane) = 1 from by simp [sq,pair]] at z

end Cycle

/-- The standing hypotheses on a material solution `(θ, X)` over `[0, T]` during the cycle `c`: it
is a `Material` solution, it satisfies the admission conditions with constants `M`, `H` for its
tensor `frames ι X`, matrix `D ι (net θ X)` and temperature gradient `grad ι θ`, its lifetime ends
with the cycle (`T = c.stop`), its central scene is `Dominant c`, and `M + H T ≤ δ g`. From these
`Active.launch` produces the beam, its return and the next cycle. -/
structure Active (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (i : ℕ)
    (r A : ℝ) (θ : Field P T) (X : Body P T) (c : Cycle) (M H : ℝ) : Prop where
  /-- `(θ, X)` is a material solution: `Material ι Γ ht i r A θ X`. -/
  material : Material ι Γ ht i r A θ X
  /-- The admission conditions `Admission` with constants `M`, `H` hold for the tensor, matrix and
  temperature gradient of the solution. -/
  admission : Admission Γ ht (frames ι X) (D ι (net θ X)) (grad ι θ) M H
  /-- The lifetime of the solution ends with the cycle: `T = c.stop`. -/
  stop : T = c.stop
  /-- The central scene `track ht ι θ X` is dominated by the model shear of the cycle. -/
  drive : Dominant c (track ht ι θ X)
  /-- The budget `M + H T ≤ δ g`. -/
  budget : M+H*T ≤ c.δ*c.g

namespace Active
variable (a' : Active ι Γ ht i' r A θ X c M H)
include a'

/-- Under `Active`, the central scene at the start time `c.t` satisfies `Scene.TrueAt`. -/
lemma atStart : (track ht ι θ X c.t).TrueAt :=
  a'.material.trueAt 0 (clampTime ht c.t)

/-- Under `Active`, every beam `d` (with constants `M`, `H`) in resonance with the solution in the
direction `c.direction (track ht ι θ X)` gives a passage: `Passage c (track ht ι θ X) d.path`. -/
lemma passage (d : Beam ht M H l β)
    (h : Resonance d (frames ι X) (grad ι θ) (c.direction (track ht ι θ X))) :
    Passage c (track ht ι θ X) d.path :=
  h.passage a'.material a'.stop.ge a'.drive.shear a'.budget rfl

/-- Under `Active`, the label covector `n = c.direction (track ht ι θ X)` satisfies `‖n‖ ≤ A`. -/
lemma size : ‖c.direction (track ht ι θ X)‖ ≤ A :=
  (c.direction_norm _).trans (a'.material.stored.flow.a.entries 0 (clampTime ht c.t))

/-- Under `Active`, the label covector `n = c.direction (track ht ι θ X)` satisfies
`|(n · n)⁻¹| ≤ 8 A²`. -/
lemma lower : |(pair (c.direction (track ht ι θ X)) (c.direction (track ht ι θ X)))⁻¹| ≤ 8*A^2 :=
  (c.direction_lower _ a'.atStart).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (a'.material.stored.flow.a.entries 0 (clampTime ht c.t)) _)
    (by norm_num))

end Active

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

namespace Active
open Transverse.Positive

variable {R g : ℝ}
/-- Launch of the next wave. Assume `Active ι Γ ht i' r A θ X c M H`, constants with `A ≤ R`,
`8 A² ≤ R` and `0 < s ≤ r`, the smallness condition
`3 · Transverse.price T (constant (rayPrice T R)) · (3 (s/r · arc R)) ≤ 1/2`, `1 ≤ c.g`, and a next
speed scale `g` with `100 c.g ≤ (2/5 · c.δ)¹⁶ g`. Then, for the label covector
`n = c.direction (track ht ι θ X)`, there are a beam `d` with constants `M`, `H`, `rayPrice T R` and
buoyancy coefficients `inclination ht (grad ι θ) n`, a next cycle `j'` with `j'.g = g` and an
amplitude `e` such that `d` is in resonance with the solution in the direction `n`,
`d.Control s (arc R) (s/r · arc R)` holds, and the central trajectory `d.path` satisfies
`Passage c`, `Reentry c j'` (with amplitude `e`) and `Spaced c j'` for the central scene. -/
theorem launch (a' : Active ι Γ ht i' r A θ X c M H) (z : A≤R) (j : 8*A^2 ≤ R)
    (p : 0<s) (q : s≤r)
    (k : 3*Transverse.price T (constant (rayPrice T R))*(3*(s/r*arc R)) ≤ 1/2)
    (b : 1≤c.g) (m : 100*c.g ≤ (2/5*c.δ)^16*g) :
    let n := c.direction (track ht ι θ X)
    ∃ (d : Beam ht M H (rayPrice T R) (inclination ht (grad ι θ) n)), ∃ j' e,
      Resonance d (frames ι X) (grad ι θ) n ∧ d.Control s (arc R) (s/r*arc R) ∧
      Passage c (track ht ι θ X) d.path ∧ Reentry c j' (track ht ι θ X) d.path e ∧
      Spaced c j' ∧ j'.g=g := by
  have y := a'.material.stored.mono z
  obtain ⟨d,res,h⟩ := a'.admission.prepare (c.direction_ne _ a'.atStart) y
    (a'.size.trans z) (a'.lower.trans j) p q k
  have l := a'.passage d res
  have gn : 0<g := pos_of_mul_pos_right
    ((by linarith : 0<100*c.g).trans_le m) (by have i := c.pos; positivity)
  obtain ⟨v,w,i,r⟩ := l.next _ gn
  exact ⟨d,v,w,res,h,l,r,r.spaced b (i.symm ▸ m),i⟩

end Active

/-- The gain factor `exp (1/(32 √δ))` of a cycle is positive. -/
lemma Cycle.factor_pos (c : Cycle) : 0 < c.factor := Real.exp_pos _

end
end BoussinesqWholePlane.Fiber
