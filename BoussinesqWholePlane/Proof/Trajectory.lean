/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Compare

/-!
# Curvature comparison directly from the moving covector

Along one material trajectory the transported covector `k = (X, Y)` and the homogeneous scalar
pair `(A, B)` with `A' = X B`, `B' = β A / |k|²` are packaged as a `Return.Motion`. The module
computes the first two time derivatives of the gradient amplitude `d = |k| B`:

* `d' = ((k · k') B + β A) / |k|`,
* `d'' = ((|k'|² + k · k'' + β X) |k|² - (k · k')²) B / |k|³`,

which are the two displayed formulas in the proof of the one-sided comparison lemma of the
companion (section "The one-sided comparison", PDF page 26). The module only differentiates;
the resulting inequality `d'' ≥ -H d` and the comparison itself are drawn in
`BoussinesqWholePlane.Proof.TrajectoryBound` from `Return.Comparison` in
`BoussinesqWholePlane.Proof.Compare`.

## Main definitions

* `Return.Motion`: the covector path, its derivatives, the pair `(A, B)` and the one-sided
  hypotheses on `[0, T]`.
* `Return.Motion.gain`, `Return.Motion.rate`, `Return.Motion.acceleration`: the amplitude
  `d = |k| B` and the closed forms of `d'` and `d''`.

## Main results

* `Return.Motion.gain_d`: `gain` has derivative `rate` on `[0, T]`.
* `Return.Motion.rate_d`: `rate` has derivative `acceleration` on `[0, T]`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section
variable {T M H β : ℝ}

/-- Data of the one-sided comparison along one material trajectory, on the time interval `[0, T]`
with real parameters `T`, `M`, `H`, `β`. `X, Y` are the two components of the moving covector
`k`, `V, W` its first derivatives and `R, S` its second derivatives; `β` is a real constant
(in the companion the buoyancy coefficient `β = -∇_yΘ · ℓ`, constant in material time);
`(A, B)` is the homogeneous scalar pair solving `A' = X B`, `B' = β A / |k|²` with `A 0 = 0`
and `0 < B 0`. `M ≥ 0` is the initial-rate constant, `k · k' ≥ -M |k|²` at time `0` (so the
logarithmic derivative of `|k|` is at least `-M` there), and `H ≥ 0` is the one-sided
curvature constant, `k · k'' + β k₁ ≥ -H |k|²` on `[0, T]`, subject to the smallness budget
`M T + H T² ≤ 1/2`. In the companion, `k · k'' + β k₁ = w · Q w` for `w = k^⊥`, so the
field `curvature` is the form taken by the lower bound `Q ≥ -H` on the matrix `Q` there. All
functions are defined on `ℝ`, but hypotheses are imposed only at `0` or on `[0, T]`. -/
structure Motion (T M H β : ℝ) where
  /-- First component `k₁` of the covector as a function of time. -/
  X : ℝ → ℝ
  /-- Second component `k₂` of the covector as a function of time. -/
  Y : ℝ → ℝ
  /-- Time derivative of `X` (see `dx`). -/
  V : ℝ → ℝ
  /-- Time derivative of `Y` (see `dy`). -/
  W : ℝ → ℝ
  /-- Second time derivative of `X`, i.e. derivative of `V` (see `dv`). -/
  R : ℝ → ℝ
  /-- Second time derivative of `Y`, i.e. derivative of `W` (see `dw`). -/
  S : ℝ → ℝ
  /-- First member of the scalar pair, with `A' = X B` (see `da`) and `A 0 = 0`. -/
  A : ℝ → ℝ
  /-- Second member of the scalar pair, the homogeneous amplitude, with
  `B' = β A / (X² + Y²)` (see `db`) and `0 < B 0`. -/
  B : ℝ → ℝ
  /-- The time horizon is nonnegative: `0 ≤ T`. -/
  time : 0 ≤ T
  /-- The initial-rate constant is nonnegative: `0 ≤ M`. -/
  start : 0 ≤ M
  /-- The one-sided curvature constant is nonnegative: `0 ≤ H`. -/
  load : 0 ≤ H
  /-- Smallness of the horizon: `M T + H T² ≤ 1/2`, which keeps the quadratic comparison function
  `1 - M t - H t²/2` in `[1/2, 1]` on `[0, T]`. -/
  budget : M*T + H*T^2 ≤ 1/2
  /-- The amplitude is positive initially: `0 < B 0`. -/
  incident : 0 < B 0
  /-- The first member of the pair vanishes initially: `A 0 = 0`. -/
  initial : A 0=0
  /-- Initial one-sided rate bound `k · k' ≥ -M |k|²` at time `0`. -/
  resting : -M*(X 0^2+Y 0^2) ≤ X 0*V 0+Y 0*W 0
  /-- The covector does not vanish on `[0, T]`: `0 < X² + Y²`. -/
  nz : ∀ t ∈ Icc 0 T, 0 < X t^2+Y t^2
  /-- At every `t ∈ [0, T]`, `X` has derivative `V t`. -/
  dx : ∀ t ∈ Icc 0 T, HasDerivAt X (V t) t
  /-- At every `t ∈ [0, T]`, `Y` has derivative `W t`. -/
  dy : ∀ t ∈ Icc 0 T, HasDerivAt Y (W t) t
  /-- At every `t ∈ [0, T]`, `V` has derivative `R t`. -/
  dv : ∀ t ∈ Icc 0 T, HasDerivAt V (R t) t
  /-- At every `t ∈ [0, T]`, `W` has derivative `S t`. -/
  dw : ∀ t ∈ Icc 0 T, HasDerivAt W (S t) t
  /-- At every `t ∈ [0, T]`, `A` has derivative `X t * B t`. -/
  da : ∀ t ∈ Icc 0 T, HasDerivAt A (X t*B t) t
  /-- At every `t ∈ [0, T]`, `B` has derivative `β A t / (X t² + Y t²)`. -/
  db : ∀ t ∈ Icc 0 T, HasDerivAt B (β*A t/(X t^2+Y t^2)) t
  /-- One-sided curvature bound on `[0, T]`: `k · k'' + β k₁ ≥ -H |k|²`, i.e.
  `X R + Y S + β X ≥ -H (X² + Y²)`. -/
  curvature : ∀ t ∈ Icc 0 T, -H*(X t^2+Y t^2) ≤ X t*R t+Y t*S t+β*X t

namespace Motion
variable (m : Motion T M H β)

/-- Squared Euclidean length of the covector at time `t`: `|k|² = X t² + Y t²`. -/
def mass (t : ℝ) := m.X t^2+m.Y t^2
/-- Euclidean length of the covector at time `t`: `|k| = √(X t² + Y t²)`. -/
def length (t : ℝ) := Real.sqrt (m.mass t)
/-- The inner product `k · k' = X V + Y W` at time `t`; on `[0, T]` it is half the derivative of
`mass`. -/
def dot (t : ℝ) := m.X t*m.V t+m.Y t*m.W t
/-- The quantity `|k'|² + k · k'' = V² + W² + (X R + Y S)` at time `t`, the derivative of `dot`
on `[0, T]` (see `dot_d`). -/
def slope (t : ℝ) := m.V t^2+m.W t^2+(m.X t*m.R t+m.Y t*m.S t)
/-- The gradient amplitude `d = |k| B` at time `t`, the function to which the one-sided comparison
is applied. -/
def gain (t : ℝ) := m.length t * m.B t
/-- Closed form of the derivative of `gain` on `[0, T]`: `d' = ((k · k') B + β A) / |k|`
(see `gain_d`). -/
def rate (t : ℝ) := (m.dot t * m.B t + β*m.A t)/m.length t
/-- Closed form of the second derivative of `gain` on `[0, T]`:
`d'' = ((|k'|² + k · k'' + β X) |k|² - (k · k')²) B / |k|³` (see `rate_d`). -/
def acceleration (t : ℝ) :=
  ((m.slope t + β*m.X t)*m.mass t-m.dot t^2)*m.B t/(m.length t)^3

/-- For `t ∈ [0, T]` the covector length `|k|(t)` is strictly positive, by the field `nz`. -/
lemma pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < m.length t :=
  Real.sqrt_pos.mpr (m.nz _ ht)

/-- For every real `t`, `length t ^ 2 = mass t`, i.e. `|k|² = X² + Y²` (no hypothesis on `t`). -/
lemma sq (t : ℝ) : m.length t^2 = m.mass t :=
  Real.sq_sqrt (by unfold mass; positivity)

/-- For `t ∈ [0, T]`, the length `|k|` has derivative `(k · k') / |k|` at `t`. This is
`HasDerivAt.sqrt` applied to `mass = X² + Y²`, which is nonzero on `[0, T]` by `nz`. -/
lemma length_d (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt m.length (m.dot t / m.length t) t := by
  have p := m.pos t ht
  have d : HasDerivAt m.mass (2*m.dot t) t := by
    apply (((m.dx _ ht).fun_pow 2).fun_add ((m.dy _ ht).fun_pow 2)).congr_deriv
    unfold dot
    norm_num
    ring
  apply (d.sqrt (m.nz _ ht).ne').congr_deriv
  change 2*m.dot t/(2*m.length t) = _
  field_simp

/-- For `t ∈ [0, T]`, the function `k · k'` has derivative `slope t = |k'|² + k · k''` at `t`. -/
lemma dot_d (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt m.dot (m.slope t) t := by
  apply (((m.dx _ ht).fun_mul (m.dv _ ht)).fun_add
    ((m.dy _ ht).fun_mul (m.dw _ ht))).congr_deriv
  unfold slope
  ring

/-- First derivative of the amplitude: for `t ∈ [0, T]`, `d = |k| B` has derivative
`rate t = ((k · k') B + β A) / |k|` at `t`, using `B' = β A / |k|²`. -/
lemma gain_d (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt m.gain (m.rate t) t := by
  have p := m.pos t ht
  apply ((m.length_d _ ht).fun_mul (m.db _ ht)).congr_deriv
  change (m.dot t/m.length t) * m.B t + m.length t*(β*m.A t/m.mass t) = _
  rw [rate,←m.sq]
  field_simp

/-- Second derivative of the amplitude: for `t ∈ [0, T]`, `rate` has derivative
`acceleration t = ((|k'|² + k · k'' + β X) |k|² - (k · k')²) B / |k|³` at `t`; the terms in `A`
cancel by `A' = X B` and `B' = β A / |k|²`. This is the formula for `d''` from which
`Motion.compare` in `TrajectoryBound` derives `d'' ≥ -H d` where `d > 0`. -/
lemma rate_d (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt m.rate (m.acceleration t) t := by
  have p := m.pos t ht
  apply ((((m.dot_d _ ht).fun_mul (m.db _ ht)).fun_add ((m.da _ ht).const_mul β)).div
    (m.length_d _ ht) p.ne').congr_deriv
  change ((m.slope t*m.B t + m.dot t*(β*m.A t/m.mass t)+β*(m.X t*m.B t))*m.length t -
    (m.dot t*m.B t+β*m.A t)*(m.dot t/m.length t)) / m.length t^2 = _
  rw [acceleration,←m.sq]
  field_simp
  ring
end Motion

end
end BoussinesqWholePlane.Return
