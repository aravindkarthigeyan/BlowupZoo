/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Energy

/-!
# The one-dimensional smooth cutoff `chi` and its first three derivatives

This module fixes an even, smooth cutoff `chi : ℝ → ℝ` with values in `[0,1]`,
equal to `1` on `|x| ≤ 5/8` and to `0` on `|x| ≥ 7/8` (Mathlib's `ContDiffBump` centred at `0`
with radii `5/8` and `7/8`), names its derivatives `dchi`, `ddchi`, `dddchi`, and records
basic facts about them: smoothness, the range `[0,1]`, evenness, flatness of the 3-jet on
`|x| ≤ 1/2` and on `|x| ≥ 1`, and a common uniform bound `M ≥ 1` for the three derivatives.
The cutoff truncates the layer primitive `anti G r x = -(G r) · rad r x · chi x` of
`Proof/Profile.lean`; bounds on `dchi` and `ddchi` are hypotheses of the slope estimate
`curvature` in `Proof/Layer.lean`, and `chi_bounds` supplies them in `profile_exists`
(`Proof/Scale.lean`).

## Main definitions

* `bump`: the Mathlib bump datum centred at `0` with inner radius `5/8` and outer radius `7/8`.
* `chi`, `dchi`, `ddchi`, `dddchi`: the cutoff and its first, second and third derivatives.

## Main results

* `smooth_deriv`, `smooth_jet`, `flat_jet`: general facts about `C^∞` and locally constant
  functions on `ℝ`.
* `chi_rng`, `chi_even`: `0 ≤ chi ≤ 1` and `chi (-x) = chi x`.
* `chi_in`, `chi_out`: the 3-jet of `chi` is `(1,0,0,0)` on `|x| ≤ 1/2` and `(0,0,0,0)` on
  `|x| ≥ 1`.
* `chi_bounds`: one constant `M ≥ 1` bounds `|dchi|`, `|ddchi|`, `|dddchi|` on all of `ℝ`.
-/

namespace BoussinesqWholePlane
open Set Filter Topology ContDiff
noncomputable section

/-- The derivative of a `C^∞` function `f : ℝ → ℝ` is again `C^∞`. This is Mathlib's
`ContDiff.deriv'` specialized to smoothness order `∞` (using `∞ + 1 = ∞`). -/
theorem smooth_deriv {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (n:=∞) (by simpa using h)

/-- A `C^∞` function `f : ℝ → ℝ` has derivative `deriv f x` at every point `x`, i.e. the
`deriv` of a smooth function is its genuine derivative. -/
theorem smooth_jet {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (h.differentiable (by simp) x).hasDerivAt

/-- If `f : ℝ → ℝ` coincides with the constant `c` on a neighbourhood of `x`, then `f x = c`
and the first, second and third derivatives of `f` vanish at `x`. No regularity of `f` away
from `x` is assumed. -/
theorem flat_jet {f : ℝ → ℝ} {x c : ℝ} (h : f =ᶠ[𝓝 x] (fun _ => c)) :
    f x=c ∧ deriv f x=0 ∧ deriv (deriv f) x=0 ∧ deriv (deriv (deriv f)) x=0 :=
  ⟨h.eq_of_nhds, by rw [h.deriv_eq]; simp,
    by rw [h.deriv.deriv_eq]; simp, by rw [h.deriv.deriv.deriv_eq]; simp⟩

/-- The Mathlib bump datum on `ℝ` centred at `0` with inner radius `5/8` and outer radius
`7/8`: the associated function is `C^∞`, takes values in `[0,1]`, equals `1` on `|x| ≤ 5/8`
and has support `|x| < 7/8`. -/
def bump : ContDiffBump (0:ℝ) := ⟨5/8,7/8,by norm_num,by norm_num⟩
/-- The cutoff `chi : ℝ → ℝ`: the function of the bump datum `bump`, a `C^∞` even function
with values in `[0,1]`, equal to `1` for `|x| ≤ 5/8` and to `0` for `|x| ≥ 7/8`. -/
def chi : ℝ → ℝ := bump
/-- The first derivative of the cutoff `chi`. -/
def dchi := deriv chi
/-- The second derivative of the cutoff `chi`, defined as the derivative of `dchi`. -/
def ddchi := deriv dchi
/-- The third derivative of the cutoff `chi`, defined as the derivative of `ddchi`. -/
def dddchi := deriv ddchi

/-- The cutoff `chi` is `C^∞` on `ℝ`. -/
theorem smooth_chi : ContDiff ℝ ∞ chi := bump.contDiff
/-- The first derivative `dchi` of the cutoff is `C^∞` on `ℝ`. -/
theorem smooth_dchi : ContDiff ℝ ∞ dchi := smooth_deriv smooth_chi
/-- The second derivative `ddchi` of the cutoff is `C^∞` on `ℝ`. -/
theorem smooth_ddchi : ContDiff ℝ ∞ ddchi := smooth_deriv smooth_dchi
/-- The third derivative `dddchi` of the cutoff is `C^∞` on `ℝ`. -/
theorem smooth_dddchi : ContDiff ℝ ∞ dddchi := smooth_deriv smooth_ddchi
/-- The cutoff takes values in the unit interval: `0 ≤ chi x ≤ 1` for every real `x`. -/
theorem chi_rng (x : ℝ) : 0 ≤ chi x ∧ chi x ≤ 1 := ⟨bump.nonneg,bump.le_one⟩
/-- The cutoff is even: `chi (-x) = chi x` for every real `x`. -/
theorem chi_even (x : ℝ) : chi (-x) = chi x := bump.neg x

/-- On the inner region `|x| ≤ 1/2` the cutoff is flat at height one: `chi x = 1` and
`dchi x = ddchi x = dddchi x = 0`. (The region lies in the interior of the plateau
`|x| ≤ 5/8`, so `chi` is constant near `x`.) -/
theorem chi_in {x : ℝ} (h : |x| ≤ 1/2) :
    chi x = 1 ∧ dchi x = 0 ∧ ddchi x = 0 ∧ dddchi x = 0 := by
  apply flat_jet
  have t : |x| < 5/8 := by linarith
  filter_upwards [(continuousAt_id.abs.eventually_lt continuousAt_const t)] with y hy
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  exact le_of_lt hy

/-- On the outer region `1 ≤ |x|` the cutoff vanishes to third order: `chi x = 0` and
`dchi x = ddchi x = dddchi x = 0`. (The region lies strictly outside the support
`|x| < 7/8`, so `chi` is zero near `x`.) -/
theorem chi_out {x : ℝ} (h : 1 ≤ |x|) :
    chi x = 0 ∧ dchi x = 0 ∧ ddchi x = 0 ∧ dddchi x = 0 := by
  apply flat_jet
  have t : 7/8 < |x| := by linarith
  filter_upwards [(continuousAt_const.eventually_lt continuousAt_id.abs t)] with y hy
  apply bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero]
  exact le_of_lt hy

/-- There is a single constant `M ≥ 1` with `|dchi x| ≤ M`, `|ddchi x| ≤ M` and
`|dddchi x| ≤ M` for every real `x`; it exists because the three derivatives are continuous
with compact support. Nothing more is asserted about the size of `M`. It is the constant `M`
from which `profile_exists` chooses the layer width `r = min 1 (η / (4 G M))`. -/
theorem chi_bounds : ∃ M : ℝ, 1 ≤ M ∧
    (∀ x, |dchi x| ≤ M) ∧ (∀ x, |ddchi x| ≤ M) ∧ (∀ x, |dddchi x| ≤ M) := by
  have hc : HasCompactSupport chi := bump.hasCompactSupport
  obtain ⟨a,ha⟩ := hc.deriv.exists_bound_of_continuous smooth_dchi.continuous
  obtain ⟨b,hb⟩ := hc.deriv.deriv.exists_bound_of_continuous smooth_ddchi.continuous
  obtain ⟨c,hc⟩ := hc.deriv.deriv.deriv.exists_bound_of_continuous smooth_dddchi.continuous
  simp only [Real.norm_eq_abs] at ha hb hc
  refine ⟨max 1 (max a (max b c)), le_max_left _ _,fun x => (ha x).trans ?_,
    fun x => (hb x).trans ?_, fun x => (hc x).trans ?_⟩ <;> simp

end
end BoussinesqWholePlane
