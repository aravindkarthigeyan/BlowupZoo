/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# The Riccati equation for the return ratio and its cubic model

Explicit barriers for the perturbed-return problem. The logarithmic
flux r = P B'/B solves r' = Q - r²/P. The limiting logarithmic flux is
a cubic. No compactness argument at the singular endpoint is needed.

In the rescaled variable `x` of a single return, the ratio `R` solves the Riccati equation
`R' = Q - R²/P` on a window `[a, 3]`, where the coefficients are close to their limits
`P ≈ x⁴/4` and `Q ≈ 1 - x²/2`. The limiting equation `r' = 1 - x²/2 - 4r²/x⁴` has the explicit
cubic solution `model x = x²(2 - x)/4`. This module sets up the comparison of `R` with the cubic:
the difference `D = R - model` solves the linear equation `D' = defect - loss · D`, and the
forcing term `defect` is bounded by `2` on `[a, 3]` and by the small scale `t` on `[t, 3]`.
The barrier arguments that turn these bounds into `|R - model| ≤ 100 t x¹⁰` on `[1, 3]` and a unique
zero of `R` are in `Proof/Barriers.lean` and `Proof/Return.lean`.

## Main definitions

* `model`, `slope`: the cubic `x²(2 - x)/4` and its derivative `x - 3x²/4`.
* `defect`, `loss`: the forcing term and the damping coefficient of the equation for
  `R - model`.
* `Window`: the hypotheses on the scales `a ≤ t` and on the coefficients `P`, `Q` and the
  solution `R` on `[a, 3]`.

## Main results

* `Window.residual`: `(R - model)' = defect - loss · (R - model)` on `[a, 3]`.
* `Window.identity`: `defect = (Q - (1 - x²/2)) + (2 - x)²/4 · (P - x⁴/4)/P`.
* `Window.global`, `Window.away`: `|defect| ≤ 2` on `[a, 3]` and `|defect| ≤ t` on `[t, 3]`.

This formalizes the first half of the companion subsection "The ratio follows a cubic until
the return" (page 39), where `t` is written `λ₀`, `Q` is `Q₀`, `model` is `R₀` and `defect`
is `𝓔`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- The cubic model `x²(2 - x)/4` of the return ratio. It is the explicit solution of the
limiting Riccati equation `r' = (1 - x²/2) - r²/(x⁴/4)` for `x ≠ 0`; it is positive on
`(0, 2)`, zero at `x = 2` and negative for `x > 2`. -/
def model (x : ℝ) := x^2 * (2-x) / 4
/-- The polynomial `x - 3x²/4`, which is the derivative of the cubic `model`
(see `model_deriv`). -/
def slope (x : ℝ) := x - 3*x^2/4

/-- The cubic `model x = x²(2 - x)/4` is differentiable at every real `x`, with derivative
`slope x = x - 3x²/4`. -/
theorem model_deriv (x : ℝ) : HasDerivAt model (slope x) x := by
  apply ((((hasDerivAt_id' x).fun_pow 2).mul ((hasDerivAt_id' x).const_sub 2)).div_const
    (4:ℝ)).congr_deriv
  unfold slope
  norm_num
  ring

/-- The residual of the cubic `model` in the Riccati equation with coefficients `P` and `Q`:
`defect P Q x = Q x - (model x)²/P x - slope x`. It is the forcing term in the linear equation
for `R - model` (see `Window.residual`), and it vanishes at every `x ≠ 0` when `P x = x⁴/4`
and `Q x = 1 - x²/2`. Division is Lean's total division, so the value is `Q x - slope x` where
`P x = 0`. -/
def defect (P Q : ℝ → ℝ) (x : ℝ) := Q x - model x ^ 2 / P x - slope x
/-- The damping coefficient `(R x + model x)/P x` in the linear equation
`(R - model)' = defect - loss · (R - model)` satisfied by the difference of a solution `R` of
the Riccati equation and the cubic `model` (see `Window.residual`). -/
def loss (P R : ℝ → ℝ) (x : ℝ) := (R x + model x) / P x

/-- The hypotheses of the perturbed-return problem on the window `[a, 3]`: scales
`0 < a ≤ t ≤ 10⁻⁹`, coefficient functions `P` and `Q` close to their limits `x⁴/4` and
`1 - x²/2`, and a solution `R` of the Riccati equation `R' = Q - R²/P` on `[a, 3]` with
initial value `a/4 ≤ R a ≤ 8a`.

The scale t is the cube root of the inclination. a is the point
corresponding to unit elapsed time in the fast initial layer.
In the companion's notation `t = λ₀ = δ^(1/3)` with `δ` the inclination of the shear, and
`a = δρ`, the value of the rescaled variable at physical time `τ + 1/g`. -/
structure Window (a t : ℝ) (P Q R : ℝ → ℝ) : Prop where
  /-- The left endpoint `a` of the window is positive. -/
  apos : 0 < a
  /-- The left endpoint `a` is at most the small scale `t`. -/
  order : a ≤ t
  /-- The scale `t` is at most `10⁻⁹`. -/
  small : t ≤ 1/1000000000
  /-- Lower bound `a²/2 ≤ P x` on `[a, 3]`; with `apos` it makes `P` positive there. -/
  mass : ∀ x ∈ Icc a 3, a^2/2 ≤ P x
  /-- Lower bound `x⁴/8 ≤ P x` on `[a, 3]`, half of the limiting value `x⁴/4`. -/
  main : ∀ x ∈ Icc a 3, x^4/8 ≤ P x
  /-- `P` is within `16 t⁶` of its limit `x⁴/4` on `[a, 3]`. -/
  perr : ∀ x ∈ Icc a 3, |P x - x^4/4| ≤ 16 * t^6
  /-- `Q` is within `t²` of its limit `1 - x²/2` on `[a, 3]`. -/
  qerr : ∀ x ∈ Icc a 3, |Q x - (1 - x^2/2)| ≤ t^2
  /-- Two-sided bound `a/4 ≤ R a ≤ 8a` on the solution at the left endpoint. -/
  initial : a/4 ≤ R a ∧ R a ≤ 8*a
  /-- `R` solves the Riccati equation `R' = Q - R²/P` at every point of `[a, 3]`. -/
  ode : ∀ x ∈ Icc a 3, HasDerivAt R (Q x - R x^2/P x) x

namespace Window
variable {a t : ℝ} {P Q R : ℝ → ℝ} (w : Window a t P Q R)
include w

/-- In a `Window`, the scale `t` is positive (from `0 < a ≤ t`). -/
theorem tpos : 0 < t := w.apos.trans_le w.order
/-- In a `Window`, the scale satisfies `t ≤ 1` (from `t ≤ 10⁻⁹`). -/
theorem unit : t ≤ 1 := by linarith [w.small]
/-- In a `Window`, `t² ≤ t/10⁹` (from `0 < t ≤ 10⁻⁹`). -/
theorem tet : t^2 ≤ t/1000000000 := by
  linarith [mul_le_mul_of_nonneg_left w.small w.tpos.le]

/-- In a `Window`, the coefficient `P` is strictly positive on `[a, 3]`, by the lower bound
`a²/2 ≤ P x` and `0 < a`. -/
theorem pp (x : ℝ) (hx : x ∈ Icc a 3) : 0 < P x :=
  lt_of_lt_of_le (by have := w.apos; positivity) (w.mass x hx)

/-- In a `Window`, the difference `D = R - model` of the Riccati solution and the cubic
satisfies the linear equation `D' = defect P Q x - loss P R x · D x` at every `x ∈ [a, 3]`.
This is the equation to which the barrier comparisons of `Proof/Barriers.lean` and
`Proof/Return.lean` are applied. -/
theorem residual (x : ℝ) (hx : x ∈ Icc a 3) :
    HasDerivAt (fun u => R u - model u)
      (defect P Q x - loss P R x * (R x - model x)) x := by
  apply ((w.ode x hx).fun_sub (model_deriv x)).congr_deriv
  unfold defect loss
  ring

/-- In a `Window`, for `x ∈ [a, 3]` the forcing term splits into the errors of the two
coefficients:
`defect P Q x = (Q x - (1 - x²/2)) + (2 - x)²/4 · (P x - x⁴/4)/P x`.
Only the positivity of `P` on `[a, 3]` is used. -/
theorem identity (x : ℝ) (hx : x ∈ Icc a 3) :
    defect P Q x = (Q x - (1 - x^2/2)) + (2-x)^2/4 * ((P x-x^4/4)/P x) := by
  unfold defect model slope
  have := w.pp x hx
  field_simp
  ring

/-- In a `Window`, for `x ∈ [a, 3]` the forcing term satisfies
`|defect P Q x| ≤ t² + |(P x - x⁴/4)/P x|`: the `Q`-error is at most `t²` and the factor
`(2 - x)²/4` is at most `1` on `[a, 3] ⊆ [0, 3]`. -/
theorem defect_le (x : ℝ) (hx : x ∈ Icc a 3) :
    |defect P Q x| ≤ t^2 + |(P x-x^4/4)/P x| := by
  have h : |2-x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1,w.apos]⟩
  have s : |(2-x)^2/4| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs (2-x),pow_le_pow_left₀ (abs_nonneg (2-x)) h 2]
  rw [w.identity x hx]
  apply (abs_add_le _ _).trans
  refine add_le_add (w.qerr _ hx) ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) s

/-- In a `Window`, the forcing term satisfies `|defect P Q x| ≤ 2` on the whole window
`[a, 3]`. The relative error `|(P x - x⁴/4)/P x|` is at most `1` because `x⁴/8 ≤ P x`. -/
theorem global (x : ℝ) (hx : x ∈ Icc a 3) : |defect P Q x| ≤ 2 := by
  have q : |(P x - x^4/4)/P x| ≤ 1 := by
    rw [abs_div,abs_of_pos (w.pp x hx),div_le_one (w.pp x hx)]
    exact abs_le.mpr ⟨by linarith [w.main x hx],by linarith [show 0 ≤ x^4 by positivity]⟩
  linarith [w.defect_le x hx,w.tet,w.unit]

/-- In a `Window`, the forcing term is small away from the left endpoint:
`|defect P Q x| ≤ t` for `x ∈ [t, 3]`. There `P x ≥ t⁴/8`, so the relative error of `P` is at
most `16 t⁶/P x ≤ 128 t²`. -/
theorem away (x : ℝ) (hx : x ∈ Icc t 3) : |defect P Q x| ≤ t := by
  have u : x ∈ Icc a 3 := ⟨w.order.trans hx.1,hx.2⟩
  have y : t^4 ≤ 8*P x := by
    linarith [w.main x u,pow_le_pow_left₀ w.tpos.le hx.1 4]
  have q : |(P x - x^4/4)/P x| ≤ 128*t^2 := by
    rw [abs_div,abs_of_pos (w.pp x u),div_le_iff₀ (w.pp x u)]
    linarith [w.perr x u,mul_le_mul_of_nonneg_right y (sq_nonneg t)]
  linarith [w.defect_le x u,w.tet,w.tpos]

end Window
end
end BoussinesqWholePlane.Return
