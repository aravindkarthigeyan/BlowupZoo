/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarUnique
import BoussinesqWholePlane.Proof.ScalarVelocity

/-! # Weighted two-endpoint and zero-initial-data estimates

For a scalar mode `m : Mode T` (coefficients `p > 0`, `q` and a positive homogeneous solution `b`
on `[0, T]`) this module solves the forced first-order system
`y' = z / p`, `z' = q y + f` on `[0, T]`, i.e. `(p y')' = q y + f`, in a weighted sup norm: if
`|f| ≤ A w` on `[0, T]` for a weight `w` comparable with the mode (`Weight m K w`), then the
solution, its velocity `z / p = y'` and its acceleration `(z / p)' = y''` are bounded by explicit
multiples of `w`, pointwise on `[0, T]`. Two boundary conditions are treated, each with
existence, the weighted bounds and uniqueness on `[0, T]`: the two-endpoint problem
`y 0 = y T = 0` and the initial-value problem `y 0 = z 0 = 0`. The bounds hold at each time `t`
with the value `w t` of the weight at that same time and with constants depending only on `T`,
`K` and `A`, so the solution is small wherever the weight is small.

## Main definitions

* `Coefficients`: the bounds `|q| ≤ K` and `|p'| ≤ K` on `[0, T]` needed for the acceleration.
* `Bounds`: the three weighted estimates for position, velocity and acceleration.

## Main results

* `Weight.bounds`: the explicit solution `(m.value f c, m.flux f c)` satisfies `Bounds` whenever
  the constant `c` is `acceptable` and `anchored`.
* `Weight.endpoints`: the problem `y 0 = y T = 0` is uniquely solvable with `Bounds`.
* `Weight.initial_value`: the problem `y 0 = z 0 = 0` is uniquely solvable with `Bounds`.

The two theorems are combined in `Proof/ScalarWitness.lean`. Companion: the lemma "Weighted
scalar inverse" of the subsection "An inverse that retains small early values" (page 27 of the
proof companion), where `T` is `S`, `b` is `B`, `w` is `λ` and `A` is `A₀`; the three constants
of `Bounds` play the role of the polynomial `P(S, Λ) A₀` there.
-/
namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}

/-- Bounds on the coefficients of the mode `m` on `[0, T]` by the constant `K`, beyond those in
`Weight`: the potential `q` is bounded by `K`, and `p` is differentiable with derivative bounded
by `K`. They are what is needed to bound the acceleration `(z / p)'` of a solution of
`y' = z / p`, `z' = q y + f`. -/
structure Coefficients (m : Mode T) (K : ℝ) : Prop where
  /-- The potential satisfies `|q t| ≤ K` for every `t ∈ [0, T]`. -/
  pq : ∀ t ∈ Icc 0 T, |m.q t| ≤ K
  /-- At every `t ∈ [0, T]` the coefficient `p` has a derivative of absolute value at most `K`. -/
  pd : ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt m.p v t ∧ |v| ≤ K

/-- The weighted estimates for a pair `(y, z)` (position and flux `z = p y'`) on `[0, T]`, for
forcing of size `A` relative to the weight `w`: position, velocity `z / p` and acceleration
`(z / p)'` are bounded pointwise by `T K charge T K A`, `velCost T K A` and `accCost T K A` times
`w`. Here `charge T K A = (1 + penalty T K) * budget T K A` with `budget T K A = T K³ A` and
`penalty T K = 1 + K (1 + T K)`, so all three constants are explicit and linear in `A`. -/
structure Bounds (m : Mode T) (K A : ℝ) (w y z : ℝ → ℝ) : Prop where
  /-- Position: `|y t| ≤ T K charge T K A * w t` for every `t ∈ [0, T]`. -/
  pos : ∀ t ∈ Icc 0 T, |y t| ≤ T*K*charge T K A * w t
  /-- Velocity: `|z t / p t| ≤ velCost T K A * w t` for every `t ∈ [0, T]`. -/
  vel : ∀ t ∈ Icc 0 T, |z t/m.p t| ≤ velCost T K A * w t
  /-- Acceleration: at every `t ∈ [0, T]` the function `z / p` has a derivative of absolute value
  at most `accCost T K A * w t`. -/
  acc : ∀ t ∈ Icc 0 T, ∃ x, HasDerivAt (z/m.p) x t ∧ |x| ≤ accCost T K A * w t

namespace Weight
variable (e : Weight m K w)
include e

/-- Weighted bounds for the explicit solution with integration constant `c`. Let `w` be a weight
for the mode `m` with constant `K` (`Weight m K w`), let the coefficients satisfy
`Coefficients m K`, and let `f` be continuous with `|f| ≤ A w` on `[0, T]`, `A ≥ 0`. If `c` is
`acceptable` (`b j |c| ≤ penalty T K * budget T K A * w` on `[0, T]`) and `anchored` (every
`t ∈ [0, T]` is joined to a zero `u ∈ [0, T]` of `m.reduced f c` by an interval on which
`b t * w s ≤ K * b s * w t`), then the pair `(m.value f c, m.flux f c)` satisfies the position,
velocity and acceleration estimates `Bounds m K A w`. -/
lemma bounds (l : Coefficients m K) (a : 0 ≤ A) (cf : Continuous f)
    (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s) (c : ℝ)
    (hc : acceptable m K w A c) (u : anchored m K w f c) :
    Bounds m K A w (m.value f c) (m.flux f c) := by
  have y := e.position a cf hf hc u
  have v := e.velocity a cf hf hc u
  refine ⟨y,v,?_⟩
  intro t ht
  obtain ⟨r,d,p⟩ := l.pd t ht
  exact e.acceleration (m.equation cf c) _ ht r d p (l.pq t ht) (hf t ht) (y t ht) (v t ht)

/-- Two-endpoint problem. Let `w` be a weight for the mode `m` with constant `K`
(`Weight m K w`), let `Coefficients m K` hold, let `m` be `regular` with constant `K` (there is a
continuous `J` with `j' = J` and `|J| ≤ K j` at every point of `[0, T]`, where `j = 1 / (p b²)`
is the weight of the mode), and let `f` be continuous with
`|f| ≤ A w` on `[0, T]`, `A ≥ 0`. Then there is a solution `(y, z)` of `y' = z / p`,
`z' = q y + f` on `[0, T]` with `y 0 = 0` and `y T = 0` that satisfies the weighted estimates
`Bounds m K A w`, and every solution `(Y, Z)` with `Y 0 = 0`, `Y T = 0` agrees with it on
`[0, T]` in both components.

Work backwards from the right endpoint and absorb the cost of an
unknown initial flux. The comparison factor is the logarithmic slope of
j, independent of the ratio b(T)/b(0). (The solution is `m.value f c`, `m.flux f c` with
`c = m.offset f`; its reduced form vanishes at `T`, and the `ratio` field of `Weight` supplies
the comparison on `[t, T]`.) -/
theorem endpoints (l : Coefficients m K) (r : regular m K)
    (a : 0 ≤ A) (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s) :
    ∃ y z, m.Equation f y z ∧ y 0=0 ∧ y T=0 ∧ Bounds m K A w y z ∧
      ∀ Y Z, m.Equation f Y Z → Y 0=0 → Y T=0 →
        EqOn Y y (Icc 0 T) ∧ EqOn Z z (Icc 0 T) := by
  refine ⟨_,_,m.equation cf (m.offset f),m.left _ _,m.right f,
    e.bounds l a cf hf _ (e.offset_bound r a cf hf) ?_,?_⟩
  · intro t ht
    refine ⟨T,⟨m.time.le,le_rfl⟩,m.terminal f,?_⟩
    rw [uIcc_of_le ht.2]
    exact fun s h => e.ratio _ ⟨ht.1.trans h.1,h.2⟩ _ ht h.1
  · intro Y Z q s t
    have k := m.unique_endpoints cf q s t
    exact ⟨fun i h => (k i h).1,fun i h => (k i h).2⟩

/-- Initial-value problem. Let `w` be a weight for the mode `m` with constant `K`
(`Weight m K w`), let `Coefficients m K` hold, assume the forward ratio condition
`b t * w s ≤ K * (b s * w t)` for all `s ≤ t` in `[0, T]`, and let `f` be continuous with
`|f| ≤ A w` on `[0, T]`, `A ≥ 0`. Then there is a solution `(y, z)` of `y' = z / p`,
`z' = q y + f` on `[0, T]` with `y 0 = 0` and `z 0 = 0` that satisfies the weighted estimates
`Bounds m K A w`, and every solution `(Y, Z)` with `Y 0 = 0`, `Z 0 = 0` agrees with it on
`[0, T]` in both components.

Work forwards from zero with no offset. The additional ratio
condition holds with equality at K=1 when w is proportional to b. (The solution is
`m.value f 0`, `m.flux f 0`.) -/
theorem initial_value (l : Coefficients m K)
    (forward : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → m.b t*w s ≤ K*(m.b s*w t))
    (a : 0 ≤ A) (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s) :
    ∃ y z, m.Equation f y z ∧ y 0=0 ∧ z 0=0 ∧ Bounds m K A w y z ∧
      ∀ Y Z, m.Equation f Y Z → Y 0=0 → Z 0=0 →
        EqOn Y y (Icc 0 T) ∧ EqOn Z z (Icc 0 T) := by
  refine ⟨_,_,m.equation cf 0,m.left _ _,m.initial f,e.bounds l a cf hf _ ?_ ?_,?_⟩
  · intro t ht
    have := e.nonneg t ht
    have := e.pos
    have := m.time
    rw [abs_zero,mul_zero]
    unfold penalty budget
    positivity
  · intro t ht
    refine ⟨0,⟨le_rfl,m.time.le⟩,m.zero f _,?_⟩
    rw [uIcc_of_ge ht.1]
    exact fun s h => forward _ ⟨h.1,h.2.trans ht.2⟩ _ ht h.2
  · intro Y Z q s t
    have k := m.unique_initial cf q s t
    exact ⟨fun i h => (k i h).1,fun i h => (k i h).2⟩

end Weight

end
end BoussinesqWholePlane.Transverse
