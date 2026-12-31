/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarData
import BoussinesqWholePlane.Proof.ScalarGevrey

/-! # Admissible weights and the initial-value datum of the transverse equation

`ScalarData` turns elementary scalar data `d : Positive T L` for the transverse equation
`(p y')' - q y = f` on `[0,T]` (positive homogeneous solution `b`, one comparison constant
`L ≥ 1`) and an admissible weight `w` (`Positive.Admissible`: continuous, positive on `[0,T]`,
`w` almost increasing and `w / b` almost decreasing up to the factor `L`) into the datum
`Positive.two_ends` of the two-point problem `y 0 = y T = 0`. This module supplies two families
of admissible weights and the datum of the initial-value problem `y 0 = y' 0 = 0` for the same
equation, with the same constant `Positive.constant L = 3 L⁴` as `Positive.two_ends`.

## Main definitions

* `Positive.initial`: the initial-value datum `Datum T (constant L) false` whose weight is the
  multiple `A * b` of the homogeneous solution, `A > 0`. It is the datum `Beam.first` of
  `Footprint`.

## Main results

* `Positive.proportional`: `t ↦ A * b t` is an admissible weight for every `A > 0`. The weights
  with a floor `t ↦ N + e * b t` of `Extent` (`floor_ok`) and `Footprint` (`Beam.withFloor`)
  are derived from it.
* `Positive.clip`: `t ↦ A + min 1 (z t)` is an admissible weight when `A > 0` and `z` is
  continuous, nonnegative on `[0,T]` and satisfies the two comparison inequalities of
  admissibility on `[0,T]`. It is not used elsewhere in the library.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff
variable {L : ℝ}
namespace Positive
variable (d : Positive T L)

/-- For `d : Positive T L` and `A > 0`, the multiple `t ↦ A * b t` of the positive homogeneous
solution `b` is an admissible weight (`Positive.Admissible`): it is continuous and positive,
satisfies `w s ≤ L * w t` for `0 ≤ s ≤ t ≤ T` by the comparison `b s ≤ L * b t`, and
`b t * w s ≤ L * (b s * w t)` for `0 ≤ t ≤ s ≤ T` because both sides are multiples of
`b s * b t` and `1 ≤ L`. It is the weight of `Positive.initial`. -/
theorem proportional (a : 0 < A) : d.Admissible (fun t => A*d.b t) := by
  refine ⟨continuous_const.mul d.cb,fun t _ => mul_pos a (d.hb _),?_,?_⟩
  · intro s hs t ht st
    linarith only [mul_le_mul_of_nonneg_left (d.compare _ hs _ ht st) a.le]
  intro s _ t _ _
  linarith only [mul_le_mul_of_nonneg_right d.one
    (mul_nonneg (d.hb s).le (mul_nonneg a.le (d.hb t).le))]

/-- The datum of the initial-value problem (`bc = false`: zero value and zero derivative at
`t = 0`) for the equation `(p y')' - q y = f` on `[0,T]`, built from `d : Positive T L` and a
number `A > 0`, with constant `constant L = 3 L⁴`. Its mode is `d.data`, its coefficient jet is
`d.coeff = (-q, p', p)` and its weight is `w = A * b`, admissible by `proportional`. The extra
condition of an initial-value datum, `b t * w s ≤ 3 L⁴ * (b s * w t)` for `0 ≤ s ≤ t ≤ T`,
holds because `b t * w s = b s * w t` for this weight and `1 ≤ 3 L⁴`. In `Footprint` it is
applied at each label (`Beam.first`), and `Ray.Pulse.solve` computes the solution of its
initial-value problem for one right-hand side. -/
def initial (a : 0 < A) : Datum T (constant L) false where
  m := d.data
  a := d.coeff
  gauge := (d.proportional a).gauge
  low _ := rfl
  high _ := rfl
  dp s := d.deriv _ s.property
  coef := d.coef
  weight := (d.proportional a).weight
  extra := by
    change ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      d.b t * Endpoint.extend d.time (d.proportional a).gauge.w s ≤
      constant L * (d.b s * Endpoint.extend d.time (d.proportional a).gauge.w t)
    intro s hs t ht _
    rw [Endpoint.extend_eq d.time _ _ hs,Endpoint.extend_eq d.time _ _ ht]
    change d.b t*(A*d.b s) ≤ constant L*(d.b s*(A*d.b t))
    linarith only [mul_le_mul_of_nonneg_right (d.one.trans d.large)
      (mul_nonneg (d.hb s).le (mul_nonneg a.le (d.hb t).le))]

/-- A clipped comparison weight with a positive floor: for `d : Positive T L`, `A > 0` and a
continuous `z : ℝ → ℝ` that on `[0,T]` is nonnegative and satisfies `z s ≤ L * z t` for
`s ≤ t` and `b t * z s ≤ L * (b s * z t)` for `t ≤ s`, the function `t ↦ A + min 1 (z t)` is
an admissible weight (`Positive.Admissible`). Thus `z` need only be nonnegative, not positive:
the floor `A` gives positivity, and the cap at `1` is compatible with both comparisons since
`1 ≤ L` and `b s ≤ L * b t` for `s ≤ t`. No other module of the library uses this theorem. -/
theorem clip {z : ℝ → ℝ} (a : 0 < A) (cz : Continuous z)
    (n : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (g : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → z s ≤ L*z t)
    (r : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, t ≤ s → d.b t*z s ≤ L*(d.b s*z t)) :
    d.Admissible (fun t => A+min 1 (z t)) := by
  refine ⟨(continuous_const (y:=A)).add ((continuous_const (y:=(1:ℝ))).min cz),
    fun t h => add_pos_of_pos_of_nonneg a (le_min zero_le_one (n t h)),?_,?_⟩
  · intro s hs t ht st
    rw [mul_add]
    apply add_le_add (le_mul_of_one_le_left a.le d.one)
    rw [mul_min_of_nonneg _ _ d.lp.le]
    exact le_min ((min_le_left _ _).trans (by simpa using d.one))
      ((min_le_right _ _).trans (g _ hs _ ht st))
  intro s hs t ht st
  rw [mul_add,mul_add (d.b s),mul_add]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right (d.compare _ ht _ hs st) a.le]
  rw [mul_min_of_nonneg _ _ (d.hb _).le,mul_min_of_nonneg _ _ (d.hb _).le,
    mul_min_of_nonneg _ _ d.lp.le,mul_one,mul_one]
  exact le_min ((min_le_left _ _).trans (d.compare _ ht _ hs st))
    ((min_le_right _ _).trans (r _ hs _ ht st))

end Positive

end
end BoussinesqWholePlane.Transverse
