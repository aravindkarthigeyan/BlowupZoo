/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Trajectory

/-!
# The one-sided comparison along a covector trajectory

A `Motion T M H β` (see `Proof/Trajectory.lean`) records, on the time interval `[0, T]`, a
planar covector `k = (X, Y)` with first derivative `(V, W)` and second derivative `(R, S)`,
and two amplitudes `A`, `B` with `A' = X B`, `B' = β A / |k|²`, `A 0 = 0`, `B 0 > 0`, subject to
`k ≠ 0` on `[0, T]`, the curvature bound `X R + Y S + β X ≥ -H |k|²` on `[0, T]`, the initial
bound `k·k' ≥ -M |k|²` at time `0`, and the constants `T, M, H ≥ 0` with the budget
`M T + H T² ≤ 1/2`. The gradient amplitude is `d = |k| B` (`Motion.gain`), with
`d' = (k·k' B + β A) / |k|` (`Motion.rate`) and second derivative `Motion.acceleration`.

This module shows that `d` satisfies the hypotheses of the abstract second-order comparison
`Comparison` of `Proof/Compare.lean` (namely `d 0 > 0`, `d' 0 ≥ -M d 0`, and `d'' ≥ -H d`
wherever `d > 0`) and reads off its conclusions for the trajectory. This is the lemma of the
companion subsection "The one-sided comparison" (`scalar.tex`, PDF page 26): for
`0 ≤ s ≤ t ≤ T`, `B t > 0`, `d s ≤ 2 d t` and `d' t ≥ -2 (M + H t) d t`. The third conclusion
is recorded here only in the specialised form `Motion.incoming`.

## Main results

* `Motion.rate_lower`: the bracket in `d''` is at least `-H |k|⁴`, by the curvature bound and
  the Cauchy-Schwarz inequality.
* `Motion.compare`: `(gain, rate, acceleration)` is a `Comparison T M H`.
* `Motion.positive`: `B t > 0` on `[0, T]`.
* `Motion.growth`: `d s ≤ 2 d t` for `0 ≤ s ≤ t ≤ T`.
* `Motion.incoming`: the derivative bound at a time where `k = e₁`, in the form
  `β A + V B ≥ -2 δ B` whenever `M + H T ≤ δ`; it supplies the incoming-data inequality of
  `ShearWindow.incident` in `Proof/Window.lean`.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section
variable {T M H β : ℝ}
namespace Motion
variable (m : Motion T M H β)

/-- Lower bound for the numerator of the second derivative of the gradient amplitude: for a
`Motion T M H β` and `t ∈ [0, T]`, with `k = (X, Y)`, `k' = (V, W)`, `k'' = (R, S)`,
`(|k'|² + k·k'' + β X) |k|² - (k·k')² ≥ -H |k|⁴`. It combines the curvature hypothesis
`k·k'' + β X ≥ -H |k|²` with the Cauchy-Schwarz inequality `(k·k')² ≤ |k|² |k'|²`, the latter
in the form `(X W - Y V)² ≥ 0`. -/
lemma rate_lower (t : ℝ) (ht : t ∈ Icc 0 T) :
    -H*m.mass t^2 ≤ (m.slope t+β*m.X t)*m.mass t-m.dot t^2 := by
  have f := mul_le_mul_of_nonneg_right (m.curvature _ ht) (m.nz _ ht).le
  unfold slope mass dot
  linarith only [f,sq_nonneg (m.X t*m.W t-m.Y t*m.V t)]

/-- For a `Motion T M H β`, the gradient amplitude `d = |k| B` (`gain`), its derivative
`(k·k' B + β A) / |k|` (`rate`) and its second derivative (`acceleration`) form a
`Comparison T M H`: `0 ≤ T`, `0 ≤ M`, `0 ≤ H`, `M T + H T² ≤ 1/2`, `d 0 > 0`,
`rate 0 ≥ -M d 0` (from the initial bound `k·k' ≥ -M |k|²` and `A 0 = 0`), `gain` has
derivative `rate` and `rate` has derivative `acceleration` at every `t ∈ [0, T]`, and
`acceleration t ≥ -H d t` at every `t ∈ [0, T]` with `d t > 0` (from `rate_lower`). This feeds
the trajectory into the abstract one-sided comparison of `Proof/Compare.lean`. -/
lemma compare : Comparison T M H m.gain m.rate m.acceleration := by
  have z : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,m.time⟩
  have p := m.pos _ z
  refine ⟨m.time,m.start,m.load,m.budget,mul_pos p m.incident,?_,m.gain_d,m.rate_d,?_⟩
  · rw [gain,rate,m.initial,mul_zero,add_zero,le_div_iff₀ p]
    have r : -M*m.mass 0 ≤ m.dot 0 := m.resting
    rw [←m.sq] at r
    linarith only [mul_le_mul_of_nonneg_right r m.incident.le]
  intro t ht g
  have q := m.pos _ ht
  have b : 0 < m.B t := pos_of_mul_pos_right g q.le
  rw [acceleration,gain,le_div_iff₀ (by positivity)]
  have y := m.rate_lower t ht
  rw [←m.sq] at y ⊢
  linarith only [mul_le_mul_of_nonneg_right y b.le]

/-- For a `Motion T M H β`, the amplitude `B` is strictly positive at every `t ∈ [0, T]`: the
comparison keeps `|k| B` positive and `|k| > 0`. -/
theorem positive (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < m.B t :=
  pos_of_mul_pos_right (m.compare.positive _ ht) (m.pos _ ht).le

/-- For a `Motion T M H β` and `0 ≤ s ≤ t ≤ T`, the gradient amplitude `d = |k| B` satisfies
`d s ≤ 2 d t`: a past value is at most twice the present one. -/
lemma growth (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (st : s ≤ t) :
    m.gain s ≤ 2*m.gain t := (m.compare.compare hs ht st).1

/-- One-sided bound on the incident data at a time where the covector is `e₁`: for a
`Motion T M H β`, if `t ∈ [0, T]`, `X t = 1`, `Y t = 0` and `M + H T ≤ δ`, then
`β A t + V t B t ≥ -2 δ B t`. This is the derivative bound `d' t ≥ -2 (M + H t) d t` of the
comparison, evaluated where `|k| = 1` (so `d = B` and `d' = V B + β A`), weakened by
`M + H t ≤ M + H T ≤ δ` and `B t > 0`. It is used in `ShearWindow.incident`
(`Proof/Window.lean`) for the incoming-data inequality of the incident profile. -/
lemma incoming {δ t : ℝ} (ht : t ∈ Icc 0 T)
    (x : m.X t=1) (y : m.Y t=0) (b : M+H*T ≤ δ) :
    -2*δ*m.B t ≤ β*m.A t+m.V t*m.B t := by
  have l : m.length t=1 := by simp [length,mass,x,y]
  have h := (m.compare.compare ht ht le_rfl).2
  rw [rate,gain,dot,x,y,l,one_mul,one_mul,zero_mul,add_zero,div_one] at h
  have p : M+H*t ≤ δ := by linarith [mul_le_mul_of_nonneg_left ht.2 m.load]
  linarith only [h,mul_le_mul_of_nonneg_right p (m.positive _ ht).le]

end Motion

end
end BoussinesqWholePlane.Return
