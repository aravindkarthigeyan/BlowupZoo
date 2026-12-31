/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib
import PDE.Analysis.Calculus.Deriv.ProductRules

/-! # A global scalar chart for compact shear maps

For a profile `g : ℝ → ℝ` and an amplitude `a : ℝ`, the shear chart is the map
`w ↦ w − a g(w)` of the real line. If `g` is continuous, bounded and `k`-Lipschitz and
`|a| k < 1`, the chart is a bijection of `ℝ`: the equation `w − a g(w) = y` has exactly one
root `w` for every `y`. This module defines the chart and its root map and proves these
purely one-dimensional facts; no object of the Boussinesq system appears here.

The root is differentiated along time-dependent parameters `a(t)`, `y(t)` in
`BoussinesqWholePlane.Proof.Chart`, using the product rule `vanish_mul` proved here; the
charts and roots are instantiated with the concrete profiles in
`BoussinesqWholePlane.Proof.Seed`.

## Main definitions

* `chart g a` : the map `w ↦ w − a g(w)`.
* `root g a` : the function `Function.invFun (chart g a)`; it is the two-sided inverse of
  `chart g a` whenever the chart is bijective, and carries no information otherwise.

## Main results

* `lip` : a globally bounded derivative gives a global Lipschitz bound.
* `chart_dist` : the chart expands distances by at least the factor `1 − |a| k`.
* `chart_bij` : the chart is bijective when `g` is continuous, bounded, `k`-Lipschitz
  and `|a| k < 1`.
* `root_eq`, `root_unique` : the root solves `w − a g(w) = y` and is the only solution.
* `vanish_mul` : `t ↦ (u t − u x) v t` has derivative `u'(x) v(x)` at `x` when `v` is
  merely continuous at `x`.
-/
namespace BoussinesqWholePlane
open Set Filter Topology
noncomputable section

/-- Mean value inequality on the whole line: if `f : ℝ → ℝ` has derivative `df x` at every
point `x` and `|df x| ≤ K` for all `x`, then `|f x − f y| ≤ K |x − y|` for all real `x`, `y`.
This is `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` specialized to `Set.univ` in `ℝ`. -/
theorem lip {f df : ℝ → ℝ} {K : ℝ} (h : ∀ x, HasDerivAt f (df x) x)
    (b : ∀ x, |df x| ≤ K) (x y : ℝ) : |f x - f y| ≤ K * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := df) (C := K) (fun t _ => (h t).hasDerivWithinAt)
      (fun t _ => by simpa using b t) (mem_univ y) (mem_univ x)

/-- The shear chart with profile `g` and amplitude `a`: the map `w ↦ w − a g(w)` on `ℝ`. -/
def chart (g : ℝ → ℝ) (a w : ℝ) := w - a * g w

/-- Lower Lipschitz bound for the shear chart: if `|g x − g y| ≤ k |x − y|` for all `x`, `y`,
then `(1 − |a| k) |x − y| ≤ |chart g a x − chart g a y|` for all `x`, `y`. No sign condition
on `1 − |a| k` is assumed; the bound is informative when `|a| k < 1`. -/
theorem chart_dist {g : ℝ → ℝ} {a k : ℝ} (l : ∀ x y, |g x - g y| ≤ k * |x-y|)
    (x y : ℝ) : (1 - |a| * k) * |x-y| ≤ |chart g a x - chart g a y| := by
  have b := mul_le_mul_of_nonneg_left (l x y) (abs_nonneg a)
  have t := abs_add_le (chart g a x - chart g a y) (a * (g x - g y))
  rw [show chart g a x - chart g a y + a * (g x - g y) = x-y by unfold chart; ring,abs_mul] at t
  linarith

/-- If `g` is continuous, bounded by `K` in absolute value and `k`-Lipschitz
(`|g x − g y| ≤ k |x − y|`), and `|a| k < 1`, then the shear chart `w ↦ w − a g(w)` is a
bijection of `ℝ`. Injectivity comes from `chart_dist`; surjectivity from the intermediate
value theorem on `[y − |a| K, y + |a| K]`. -/
theorem chart_bij {g : ℝ → ℝ} {a k K : ℝ} (hc : Continuous g) (b : ∀ x, |g x| ≤ K)
    (l : ∀ x y, |g x - g y| ≤ k * |x-y|) (h : |a| * k < 1) :
    Function.Bijective (chart g a) := by
  constructor
  · intro x y e
    have hb := chart_dist (a:=a) l x y
    rw [e,sub_self, abs_zero] at hb
    by_contra ne
    exact (not_lt.mpr hb) (mul_pos (sub_pos.mpr h) (abs_pos.mpr (sub_ne_zero.mpr ne)))
  · intro y
    let L := |a| * K
    have hn : 0 ≤ L := mul_nonneg (abs_nonneg a) ((abs_nonneg _).trans (b 0))
    have h' (x : ℝ) : -L ≤ a * g x ∧ a * g x ≤ L := by
      rw [← abs_le,abs_mul]
      exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg a)
    have c : Continuous (chart g a) := continuous_id.sub (continuous_const.mul hc)
    have e : y ∈ Icc (chart g a (y-L)) (chart g a (y+L)) := by
      unfold chart
      exact ⟨by linarith [(h' (y-L)).1],by linarith [(h' (y+L)).2]⟩
    obtain ⟨w,_,hw⟩ := intermediate_value_Icc (a:=y-L) (b:=y+L) (by linarith) c.continuousOn e
    exact ⟨w,hw⟩

/-- The root map of the shear chart: `root g a y` is a solution `w` of `w − a g(w) = y`,
chosen by `Function.invFun` (so it is an unspecified real number if no solution exists).
When `chart g a` is bijective this is its inverse, see `root_eq` and `root_unique`. -/
def root (g : ℝ → ℝ) (a : ℝ) : ℝ → ℝ := Function.invFun (chart g a)

/-- If the shear chart `chart g a` is bijective, then `root g a y` solves the chart equation:
`root g a y − a g(root g a y) = y` for every real `y`. -/
theorem root_eq {g : ℝ → ℝ} {a : ℝ} (h : Function.Bijective (chart g a)) (y : ℝ) :
    chart g a (root g a y) = y := Function.rightInverse_invFun h.2 y

/-- If the shear chart `chart g a` is bijective, any `w` with `w − a g(w) = y` equals
`root g a y`. -/
theorem root_unique {g : ℝ → ℝ} {a : ℝ} (h : Function.Bijective (chart g a)) (y w : ℝ)
    (e : chart g a w = y) : root g a y = w := h.1 ((root_eq h y).trans e.symm)

/-- Product rule at a zero of the first factor, with the second factor only continuous: if
`u` has derivative `d` at `x` and `v` is continuous at `x`, then `t ↦ (u t − u x) v t` has
derivative `d · v x` at `x`. -/
theorem vanish_mul {u v : ℝ → ℝ} {x d : ℝ} (hu : HasDerivAt u d x)
    (hv : ContinuousAt v x) : HasDerivAt (fun t => (u t - u x) * v t) (d * v x) x := by
  simpa only [sub_self] using
    PDE.Analysis.hasDerivAt_mul_of_zero_of_continuousAt (hu.sub_const (u x)) hv (sub_self _)

end
end BoussinesqWholePlane
