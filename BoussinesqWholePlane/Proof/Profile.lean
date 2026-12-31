/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Bump

/-! # The compact layer profile and its odd symmetry

For a radius `r > 0` and an amplitude `G` this module defines the one-variable profile that
`Profile.scale` in `Proof/Scale.lean` takes as the normal profile `f` (with primitive `F` and
derivative `df`) of the compact shear data `Seed`. With `rad r x = √(x² + r²)` and the fixed even
cutoff `chi` of `Proof/Bump.lean` (equal to `1` on `|x| ≤ 1/2`, to `0` on `|x| ≥ 1`), the
primitive is `anti G r x = -(G r) · rad r x · chi x`, the profile is its derivative `layer G r`
and the slope is the second derivative `slopeLayer G r`. The module computes both derivatives in
closed form and records the properties used later: smoothness, the central values
`layer G r 0 = 0`, `slopeLayer G r 0 = -G`, vanishing on `|x| ≥ 1`, and oddness of the profile.
The quantitative bounds on the profile and its slope are proved in `Proof/Layer.lean` from
`layer_eval`, `slope_eval` and `layer_out`; `Profile.scale` uses `smooth_anti` and `layer_out`;
and `long_strip` in `Proof/Localization.lean` uses `centre`, `smooth_anti` and `layer_odd` for
the profile of its seed.

## Main definitions

* `rad`: the smoothed absolute value `√(x² + r²)`.
* `anti`, `layer`, `slopeLayer`: the compactly supported primitive, its first and its second
  derivative.

## Main results

* `layer_eval`, `slope_eval`: closed formulas for `layer` and `slopeLayer`.
* `centre`: `layer G r 0 = 0` and `slopeLayer G r 0 = -G`.
* `layer_out`: all three functions vanish on `|x| ≥ 1`.
* `layer_odd`: `layer G r` is an odd function.
-/

namespace BoussinesqWholePlane
open Set Filter Topology ContDiff
noncomputable section

/-- The smoothed absolute value `rad r x = √(x² + r²)`; for `r > 0` it is smooth in `x`,
positive, and equal to `r` at `x = 0`. -/
def rad (r x : ℝ) := Real.sqrt (x^2+r^2)
/-- The compactly supported primitive of the layer profile:
`anti G r x = -(G r) · √(x² + r²) · chi x`, with `chi` the fixed cutoff of `Proof/Bump.lean`
(`chi = 1` on `|x| ≤ 1/2`, `chi = 0` on `|x| ≥ 1`). Here `G` is the amplitude, which becomes
minus the slope of the profile at the origin, and `r` is the smoothing radius. -/
def anti (G r x : ℝ) := -(G*r) * (rad r x * chi x)
/-- The layer profile `layer G r = (anti G r)'`, the derivative in `x` of the primitive
`-(G r) · √(x² + r²) · chi x`. -/
def layer (G r : ℝ) := deriv (anti G r)
/-- The slope of the layer profile: `slopeLayer G r = (layer G r)' = (anti G r)''`. -/
def slopeLayer (G r : ℝ) := deriv (layer G r)

variable {r : ℝ} (hr : 0 < r)
include hr

/-- For `r > 0` and every real `x`, `rad r x = √(x² + r²)` is strictly positive. -/
theorem rad_p (x : ℝ) : 0 < rad r x := by unfold rad; positivity

/-- For `r > 0`, the function `x ↦ √(x² + r²)` is differentiable at every real `x`, with
derivative `x / √(x² + r²)`. -/
theorem rad_jet (x : ℝ) : HasDerivAt (rad r) (x / rad r x) x := by
  have f := (((hasDerivAt_id' x).pow 2).add_const (r^2)).sqrt (by change x^2 + r^2 ≠ 0; positivity)
  convert f using 1
  · rfl
  simp only [rad,Pi.pow_apply,Nat.cast_ofNat]
  ring

/-- For `r > 0`, the function `z ↦ z / √(z² + r²)` is differentiable at every real `x`, with
derivative `r² / (x² + r²)^(3/2)`, written as `r² / (rad r x)³`. -/
theorem slope_jet (x : ℝ) : HasDerivAt (fun z => z / rad r z) (r^2/(rad r x)^3) x := by
  have h := (hasDerivAt_id' x).div (rad_jet hr x) (rad_p hr x).ne'
  convert h using 1
  have hp := rad_p hr x
  have hq : rad r x ^ 2 = x^2 + r^2 := Real.sq_sqrt (by positivity)
  field_simp
  linarith

/-- For `r > 0` and every real `G`, the primitive `anti G r` is a `C^∞` function on `ℝ`
(hence so are `layer G r` and `slopeLayer G r`, by `smooth_deriv`). -/
theorem smooth_anti (G : ℝ) : ContDiff ℝ ∞ (anti G r) := by
  have c : ContDiff ℝ ∞ (rad r) := ContDiff.sqrt
    (f:=fun x : ℝ => x^2+r^2) (by fun_prop) (by intro; positivity)
  exact contDiff_const.mul (c.mul smooth_chi)

/-- Closed formula for the layer profile: for `r > 0` and all real `G`, `x`,
`layer G r x = -(G r) · ((x / ρ) · chi x + ρ · chi' x)` with `ρ = rad r x = √(x² + r²)` and
`chi' = dchi`. -/
theorem layer_eval (G x : ℝ) : layer G r x =
    -(G*r) * (x/rad r x*chi x + rad r x*dchi x) :=
  (((rad_jet hr x).mul (smooth_jet smooth_chi x)).const_mul (-(G*r))).deriv

/-- Closed formula for the slope of the layer profile: for `r > 0` and all real `G`, `x`,
`slopeLayer G r x = -(G r) · ((r² / ρ³) · chi x + 2 (x / ρ) · chi' x + ρ · chi'' x)` with
`ρ = rad r x = √(x² + r²)`, `chi' = dchi` and `chi'' = ddchi`. -/
theorem slope_eval (G x : ℝ) : slopeLayer G r x =
    -(G*r) * (r^2/(rad r x)^3 * chi x + 2 * (x/rad r x)*dchi x + rad r x * ddchi x) := by
  have h := (((slope_jet hr x).mul (smooth_jet smooth_chi x)).add
    ((rad_jet hr x).mul (smooth_jet smooth_dchi x))).const_mul (-(G*r))
  have e : layer G r = fun x => -(G*r) * (x/rad r x*chi x + rad r x*dchi x) :=
    funext (layer_eval hr G)
  unfold slopeLayer
  rw [e]
  convert h.deriv using 1
  change _ = -(G*r) * (r^2/(rad r x)^3 * chi x + x/rad r x*dchi x +
    (x/rad r x*dchi x + rad r x*ddchi x))
  ring

/-- Values at the origin: for `r > 0` and every real `G`, the layer profile vanishes at `0` and
its slope there is `slopeLayer G r 0 = -G` (because `chi = 1` near `0` and `rad r 0 = r`). These
give the clauses `p.f 0 = 0`, `p.df 0 = -G` of `Localized` for the seed built in `long_strip`. -/
theorem centre (G : ℝ) : layer G r 0 = 0 ∧ slopeLayer G r 0 = -G := by
  obtain ⟨c,d,e,_⟩ := chi_in (x:=0) (by norm_num)
  have t : rad r 0 = r := by simp [rad,Real.sqrt_sq hr.le]
  rw [layer_eval hr, slope_eval hr,c,d,e,t]
  constructor
  · ring
  · field_simp
    ring

/-- Compact support: for `r > 0`, every real `G` and every `x` with `|x| ≥ 1`, the primitive
`anti G r`, the profile `layer G r` and the slope `slopeLayer G r` all vanish at `x` (the cutoff
`chi` and its first two derivatives vanish there). -/
theorem layer_out (G : ℝ) {x : ℝ} (h : 1 ≤ |x|) :
    anti G r x = 0 ∧ layer G r x = 0 ∧ slopeLayer G r x = 0 := by
  obtain ⟨a,b,c,_⟩ := chi_out h
  simp [anti,layer_eval hr,slope_eval hr,a,b,c]

/-- Odd symmetry: for `r > 0` and all real `G`, `x`, `layer G r (-x) = -layer G r x`. This
follows from the closed formula `layer_eval`, since `chi` is even and hence `chi'` is odd. -/
theorem layer_odd (G x : ℝ) : layer G r (-x) = -layer G r x := by
  have h := (smooth_jet smooth_chi (-x)).comp x ((hasDerivAt_id' x).neg)
  have h' : HasDerivAt chi (dchi (-x) * -1) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t => (chi_even t).symm)
  have e : dchi (-x) = -dchi x := by
    change _ = -deriv chi x
    rw [h'.deriv]
    ring
  rw [layer_eval hr,layer_eval hr,e,chi_even]
  simp only [rad,neg_sq]
  ring

end
end BoussinesqWholePlane
