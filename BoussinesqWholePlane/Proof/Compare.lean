/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-! # The one-sided curvature comparison

A scalar ODE comparison lemma, stated without reference to the fluid equations. Let `d` be twice
differentiable on `[0, T]` with `d' = v`, `v' = a`, and suppose `d 0 > 0`, `v 0 ≥ -M * d 0`, and
`a t ≥ -L * d t` at every time where `d t > 0` (a one-sided lower bound on the second derivative,
required only while `d` is positive), with `M, L ≥ 0` and `M * T + L * T ^ 2 ≤ 1 / 2`. Then `d`
stays positive on `[0, T]`, past values are controlled by present ones, `d s ≤ 2 * d t` for
`s ≤ t`, and `v t ≥ -2 * (M + L * t) * d t`.

The proof compares `d` with the quadratic `floorPath M L t = 1 - M * t - L * t ^ 2 / 2`, which
takes values in `[1/2, 1]` on `[0, T]`: the Wronskian-type quantity `d' * λ - d * λ'` (`wr`, with
`λ = floorPath M L`) is nondecreasing while `d > 0` and is initially nonnegative, so `d / λ` is
nondecreasing up to any first zero of `d`, and continuity excludes such a zero.

This formalizes the scalar part of the proof of the lemma in the subsection "The one-sided
comparison" of the companion (`scalar.tex`, page 26 of the PDF), where `d = |k| B` is the gradient
amplitude along a covector trajectory, `M` and `L` are the constants `m` and `h_p` there, and
`T` is the horizon `S`. The structure is instantiated in `Proof/TrajectoryBound.lean`
(`Motion.compare`), which derives the hypotheses from the trajectory equations.

## Main definitions

* `floorPath`: the comparison quadratic `1 - M * t - L * t ^ 2 / 2`.
* `Comparison`: the hypotheses of the comparison lemma.
* `Comparison.wr`: the quantity `v * λ + d * (M + L * t) = d' * λ - d * λ'`.

## Main results

* `Comparison.positive`: `d > 0` on `[0, T]` (the first-zero argument).
* `Comparison.compare`: `d s ≤ 2 * d t` for `0 ≤ s ≤ t ≤ T`, and `v t ≥ -2 * (M + L * t) * d t`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- The comparison quadratic `λ(t) = 1 - M * t - L * t ^ 2 / 2`: the solution of `λ'' = -L` with
`λ(0) = 1` and `λ'(0) = -M`, used as a lower solution for `d'' ≥ -L * d`. -/
def floorPath (M L t : ℝ) := 1 - M*t - L*t^2/2

/-- Hypotheses of the one-sided comparison lemma on the time interval `[0, T]`, for a function
`d : ℝ → ℝ` with first derivative `v` and second derivative `a`, an initial-slope constant `M`
and a curvature constant `L`: `d` starts positive with `v 0 ≥ -M * d 0`, and `a ≥ -L * d`
wherever `d > 0`, under the smallness condition `M * T + L * T ^ 2 ≤ 1 / 2`. -/
structure Comparison (T M L : ℝ) (d v a : ℝ → ℝ) : Prop where
  /-- The time horizon is nonnegative: `0 ≤ T`. -/
  time : 0 ≤ T
  /-- The initial-slope constant is nonnegative: `0 ≤ M`. -/
  start : 0 ≤ M
  /-- The curvature constant is nonnegative: `0 ≤ L`. -/
  load : 0 ≤ L
  /-- Smallness of the horizon: `M * T + L * T ^ 2 ≤ 1 / 2`, which keeps `floorPath M L` at or
  above `1 / 2` on `[0, T]`. -/
  budget : M*T + L*T^2 ≤ 1/2
  /-- `d` is positive at the initial time: `0 < d 0`. -/
  pos : 0 < d 0
  /-- One-sided bound on the initial derivative: `v 0 ≥ -M * d 0`. -/
  resting : -M*d 0 ≤ v 0
  /-- `d` is differentiable at every `t ∈ [0, T]` (two-sided derivative) with derivative `v t`. -/
  fst : ∀ t ∈ Icc 0 T, HasDerivAt d (v t) t
  /-- `v` is differentiable at every `t ∈ [0, T]` (two-sided derivative) with derivative `a t`. -/
  snd : ∀ t ∈ Icc 0 T, HasDerivAt v (a t) t
  /-- One-sided curvature bound: at every `t ∈ [0, T]` with `d t > 0`, `a t ≥ -L * d t`. Nothing
  is assumed at times where `d t ≤ 0`. -/
  force : ∀ t ∈ Icc 0 T, 0 < d t → -L*d t ≤ a t

namespace Comparison
variable {T M L : ℝ} {d v a : ℝ → ℝ} (w : Comparison T M L d v a)

/-- For all real `M`, `L` and `t`, the quadratic `floorPath M L` has derivative `-(M + L * t)`
at `t`. -/
theorem floor_deriv (t : ℝ) : HasDerivAt (floorPath M L) (-(M+L*t)) t := by
  apply ((((hasDerivAt_id' t).const_mul M).const_sub 1).fun_sub
    ((((hasDerivAt_id' t).fun_pow 2).const_mul L).div_const 2)).congr_deriv
  norm_num
  ring

include w

/-- Under a `Comparison T M L d v a`, the quadratic `floorPath M L` satisfies
`1 / 2 ≤ floorPath M L x ≤ 1` for every `x ∈ [0, T]`. -/
theorem floor_bounds {x : ℝ} (hx : x ∈ Icc 0 T) :
    1/2 ≤ floorPath M L x ∧ floorPath M L x ≤ 1 := by
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) w.load
  have b := mul_le_mul_of_nonneg_left hx.2 w.start
  have p := mul_nonneg w.load (sq_nonneg x)
  unfold floorPath
  constructor <;> linarith [w.budget,mul_nonneg w.start hx.1]

/-- The Wronskian-type quantity `v t * λ(t) + d t * (M + L * t)` with `λ = floorPath M L`.
Since `λ'(t) = -(M + L * t)`, when `v = d'` this is `d' * λ - d * λ'`, the numerator of the
derivative of `d / λ`. The definition is a plain function of `(M, L, d, v, t)` and carries no
`Comparison` hypothesis. -/
def wr (M L : ℝ) (d v : ℝ → ℝ) (t : ℝ) := v t * floorPath M L t + d t * (M+L*t)

/-- Under a `Comparison T M L d v a`, at every `x ∈ [0, T]` the function `wr M L d v` has
derivative `a x * floorPath M L x + L * d x`: with `λ = floorPath M L`, the product rule gives
`a * λ + v * λ' + v * (M + L * x) + d * L`, and the two middle terms cancel. -/
theorem wr_deriv (x : ℝ) (hx : x ∈ Icc 0 T) :
    HasDerivAt (wr M L d v) (a x * floorPath M L x + L*d x) x := by
  apply (((w.snd x hx).fun_mul (floor_deriv x)).fun_add
    ((w.fst x hx).fun_mul (((hasDerivAt_id' x).const_mul L).const_add M))).congr_deriv
  ring

/-- Under a `Comparison T M L d v a`, let `t ∈ [0, T]` be such that `d > 0` on the open interval
`(0, t)`. Then `wr M L d v ≥ 0` on `[0, t]` and the quotient `d / floorPath M L` is nondecreasing
on `[0, t]`. This is the monotonicity step valid up to a possible first zero of `d`. -/
theorem positive_interval (t : ℝ) (ht : t ∈ Icc 0 T) (pd : ∀ x ∈ Ioo 0 t, 0 < d x) :
    (∀ x ∈ Icc 0 t, 0 ≤ wr M L d v x) ∧ MonotoneOn (d / floorPath M L) (Icc 0 t) := by
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right ht.2
  have u : MonotoneOn (wr M L d v) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (w.wr_deriv x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx =>
        (w.wr_deriv x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
      ?_
    intro x hx
    have h := sub (interior_subset hx)
    rw [(w.wr_deriv x h).deriv]
    rw [interior_Icc] at hx
    have b := w.floor_bounds h
    have k := mul_le_mul_of_nonneg_right (w.force x h (pd x hx))
      (show 0 ≤ floorPath M L x by linarith)
    linarith [mul_le_mul_of_nonneg_left b.2 (mul_nonneg w.load (pd x hx).le)]
  have pw (x : ℝ) (hx : x ∈ Icc 0 t) : 0 ≤ wr M L d v x := by
    apply le_trans _ (u (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1⟩) hx hx.1)
    unfold wr floorPath
    linarith [w.resting]
  have e (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt (d / floorPath M L) (wr M L d v x / floorPath M L x^2) x := by
    have p : 0 < floorPath M L x := by linarith [(w.floor_bounds (sub hx)).1]
    apply ((w.fst x (sub hx)).div (floor_deriv x) p.ne').congr_deriv
    unfold wr
    ring
  refine ⟨pw,monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (e x hx).continuousAt.continuousWithinAt)
    (fun x hx => (e x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_⟩
  intro x hx
  rw [(e x (interior_subset hx)).deriv]
  exact div_nonneg (pw x (interior_subset hx)) (sq_nonneg _)

/-- Under a `Comparison T M L d v a`, `d x > 0` for every `x ∈ [0, T]`. First-zero argument:
at the least `t ∈ [0, T]` with `d t ≤ 0`, monotonicity of `d / floorPath M L` on `[0, t]` would
give `d t ≥ d 0 * floorPath M L t > 0`. -/
theorem positive (x : ℝ) (hx : x ∈ Icc 0 T) : 0 < d x := by
  by_contra! neg
  have c : ContinuousOn d (Icc 0 T) := fun y hy => (w.fst y hy).continuousAt.continuousWithinAt
  have h : IsCompact (Icc (0:ℝ) T ∩ d ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t,ht⟩ := h.exists_isLeast ⟨x,hx,neg⟩
  have ht' : t ∈ Icc 0 T := ht.1.1
  have pd (y : ℝ) (hy : y ∈ Ioo 0 t) : 0 < d y := by
    by_contra! a
    exact hy.2.not_ge (ht.2 ⟨⟨hy.1.le,hy.2.le.trans ht'.2⟩,a⟩)
  have b := (w.positive_interval t ht' pd).2 (left_mem_Icc.mpr ht'.1)
    (right_mem_Icc.mpr ht'.1) ht'.1
  simp only [Pi.div_apply,show floorPath M L 0 = 1 by simp [floorPath],div_one] at b
  have p : 0 < floorPath M L t := by linarith [(w.floor_bounds ht').1]
  exact (not_le.mpr (mul_pos w.pos p)) (((le_div_iff₀ p).mp b).trans (show d t ≤ 0 from ht.1.2))

/-- The one-sided comparison estimate. Under a `Comparison T M L d v a`, for `0 ≤ s ≤ t ≤ T`:
`d s ≤ 2 * d t` (past values are at most twice the present value), and the derivative satisfies
`v t ≥ -2 * (M + L * t) * d t`. Only `t ∈ [0, T]` is used for the second bound. -/
theorem compare {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ord : s ≤ t) :
    d s ≤ 2*d t ∧ -2*(M+L*t)*d t ≤ v t := by
  have e := w.positive_interval T (right_mem_Icc.mpr w.time) (fun x h => w.positive x
    ⟨h.1.le,h.2.le⟩)
  have p := w.positive s hs
  have q := w.positive t ht
  have ps := w.floor_bounds hs
  have pt := w.floor_bounds ht
  have lo : 0 < floorPath M L s := by linarith
  have hi : 0 < floorPath M L t := by linarith
  have u := (div_le_div_iff₀ lo hi).mp (e.2 hs ht ord)
  constructor
  · linarith [mul_le_mul_of_nonneg_left pt.1 p.le,mul_le_mul_of_nonneg_left ps.2 q.le]
  · have a := e.1 t ht
    unfold wr at a
    have k := mul_nonneg (add_nonneg w.start (mul_nonneg w.load ht.1)) q.le
    apply le_of_mul_le_mul_right _ hi
    linarith [mul_le_mul_of_nonneg_right pt.1 k]

end Comparison
end
end BoussinesqWholePlane.Return
