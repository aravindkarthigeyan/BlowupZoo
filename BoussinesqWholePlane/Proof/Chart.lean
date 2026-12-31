/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Root

/-! # Inverting the shear chart and differentiating its inverse

For a profile `g : ℝ → ℝ` and an amplitude `a`, the scalar shear chart is
`chart g a w = w - a * g w` and `root g a` is its inverse (both defined in `Proof.Root`).
This module packages the hypotheses on `g` under which the chart is globally invertible,
namely a derivative `dg` everywhere, a sup bound `|g| ≤ K` and a slope bound `|dg| ≤ k`,
and shows that for `|a| * k < 1` the root `w` of `w - a * g w = y` depends continuously and
differentiably on parameters entering through `a` and `y`.
The derivative is the one predicted by implicit differentiation,
`w' = (y' + a' * g w) / (1 - a * dg w)`.

A seed (`Proof.Seed`) carries two instances of `ChartData`: `prof` for its profile `f` and
`cut` for its cut-off `g`. The three results below are applied to the cut-off instance, with
amplitude `a = b * f s`: `bij` in `Proof.Seed` (`Seed.root_ok`), and `deriv_root`,
`continuous_root` in `Proof.Jacobian` (`Seed.derivW`, `Seed.continuousW`).

## Main definitions

* `ChartData g dg k K`: `g` has derivative `dg` everywhere, `|g| ≤ K` and `|dg| ≤ k`.

## Main results

* `ChartData.bij`: `chart g a` is a bijection of `ℝ` when `|a| * k < 1`.
* `ChartData.continuous_root`: continuity of `t ↦ root g (a t) (y t)`.
* `ChartData.deriv_root`: the derivative of `t ↦ root g (a t) (y t)`.
-/

namespace BoussinesqWholePlane

open Filter Topology
noncomputable section

/-- Hypotheses on a profile `g : ℝ → ℝ` that make the shear chart `w ↦ w - a * g w` globally
invertible for small `a`: `g` is differentiable on all of `ℝ` with derivative `dg`, bounded by `K`
in absolute value, and `dg` is bounded by `k` in absolute value (so `g` is `k`-Lipschitz). No sign
condition on `k` or `K` is assumed. -/
structure ChartData (g dg : ℝ → ℝ) (k K : ℝ) : Prop where
  /-- `g` is differentiable at every real `w`, with derivative `dg w`. -/
  deriv : ∀ w, HasDerivAt g (dg w) w
  /-- Uniform bound `|g w| ≤ K` for all real `w`. -/
  bound : ∀ w, |g w| ≤ K
  /-- Uniform slope bound `|dg w| ≤ k` for all real `w`. -/
  slope : ∀ w, |dg w| ≤ k

namespace ChartData

variable {g dg : ℝ → ℝ} {k K : ℝ} (q : ChartData g dg k K)
include q

/-- If `g` satisfies `ChartData g dg k K` and `|a| * k < 1`, then the shear chart
`w ↦ w - a * g w` is a bijection of `ℝ`; in particular `root g a` is its two-sided inverse. -/
theorem bij {a : ℝ} (h : |a| * k < 1) : Function.Bijective (chart g a) :=
  chart_bij (continuous_iff_continuousAt.mpr fun w => (q.deriv w).continuousAt)
    q.bound (lip q.deriv q.slope) h

/-- Continuity of the root in parameters. Let `g` satisfy `ChartData g dg k K` and let
`a, y : Z → ℝ` be functions on a topological space `Z`, both continuous at `x`, with
`|a x| * k < 1`. Then `t ↦ root g (a t) (y t)`, the solution `w` of `w - a t * g w = y t`, is
continuous at `x`. The proof gives the local bound
`|w t - w x| ≤ (|y t - y x| + |a t - a x| * K) / (1 - |a x| * k)` for `t` near `x`. -/
theorem continuous_root {Z : Type*} [TopologicalSpace Z] {a y : Z → ℝ} {x : Z}
    (ha : ContinuousAt a x) (hy : ContinuousAt y x) (h : |a x| * k < 1) :
    ContinuousAt (fun t => root g (a t) (y t)) x := by
  let w (t) := root g (a t) (y t)
  let r := 1 - |a x| * k
  have rp : 0 < r := sub_pos.mpr h
  have ht : Tendsto (fun t => (|y t - y x| + |a t - a x| * K)/r) (𝓝 x) (𝓝 0) := by
    have v : ContinuousAt (fun t => (|y t - y x| + |a t - a x| * K)/r) x :=
      ((hy.sub continuousAt_const).abs.add ((ha.sub continuousAt_const).abs.mul
        continuousAt_const)).div_const _
    simpa using v.tendsto
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [(ha.abs.mul (continuousAt_const (y:=k))).eventually_lt
    continuousAt_const h] with t ht
  change ‖w t - w x‖ ≤ _
  rw [Real.norm_eq_abs,le_div_iff₀ rp, mul_comm]
  have e : chart g (a x) (w t) - chart g (a x) (w x) =
      (y t - y x) + (a t - a x) * g (w t) := by
    have jt : chart g (a t) (w t) = y t := root_eq (q.bij ht) _
    have jx : chart g (a x) (w x) = y x := root_eq (q.bij h) _
    unfold chart at *
    linarith
  refine (chart_dist (a:=a x) (lip q.deriv q.slope) _ _).trans ?_
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  gcongr
  exact q.bound _

/-- Implicit differentiation of the root. Let `g` satisfy `ChartData g dg k K` and let
`a, y : ℝ → ℝ` have derivatives `da`, `dy` at `x`, with `|a x| * k < 1`. Then the solution
`w t = root g (a t) (y t)` of `w - a t * g w = y t` is differentiable at `x`, with derivative
`(dy + da * g (w x)) / (1 - a x * dg (w x))`; the denominator is positive because
`|a x * dg (w x)| ≤ |a x| * k < 1`. -/
theorem deriv_root {a y : ℝ → ℝ} {x da dy : ℝ} (ha : HasDerivAt a da x)
    (hy : HasDerivAt y dy x) (h : |a x| * k < 1) :
    HasDerivAt (fun t => root g (a t) (y t))
      ((dy + da * g (root g (a x) (y x))) / (1 - a x * dg (root g (a x) (y x)))) x := by
  let w (t) := root g (a t) (y t)
  have hw : ContinuousAt w x := q.continuous_root ha.continuousAt hy.continuousAt h
  have hf : HasDerivAt (chart g (a x)) (1-a x*dg (w x)) (w x) :=
    (hasDerivAt_id' _).sub ((q.deriv _).const_mul _)
  have hn : 1-a x*dg (w x) ≠ 0 := by
    have t : |a x * dg (w x)| ≤ |a x| * k := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (q.slope _) (abs_nonneg _)
    exact (sub_pos.mpr ((le_abs_self _).trans_lt (t.trans_lt h))).ne'
  have hv : ContinuousAt (fun t => g (w t)) x := (q.deriv _).continuousAt.comp hw
  apply HasDerivAt.of_comp_left hw hf (hy.add (vanish_mul ha hv)) hn
  filter_upwards [(ha.continuousAt.abs.mul
    (continuousAt_const (y:=k))).eventually_lt continuousAt_const h] with t ht
  change chart g (a x) (w t) = y t + (a t - a x) * g (w t)
  have jt : chart g (a t) (w t) = y t := root_eq (q.bij ht) _
  unfold chart at *
  linarith

end ChartData
end
end BoussinesqWholePlane
