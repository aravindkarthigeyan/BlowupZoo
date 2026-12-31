/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Straight
import BoussinesqWholePlane.Proof.Gauge

/-!
# The quadratic pressure identity in a straight frame

Pointwise `2 × 2` linear algebra for the trial map of `Proof/Straight.lean`,
`(s, y) ↦ (s, y + b f(s) g(y))`, built from a `Seed` `p` (profile `f` with derivative `df`, cutoff
`g` with derivative `dg`, constants `ε`, `K` with `ε K³ ≤ 1/2`). Matrices are indexed with the
coordinate order `(s, y)`; the Jacobian of the trial map in `y` is
`jacStraight b s y = 1 + b f(s) g'(y)`, which is at least `1/2` when `|b| ≤ K`.

The module defines the Jacobian matrix `A` of the trial map and the matrix `C` whose product
`C * A` is the matrix of partial derivatives in `(s, y)` of the vector field `(l f(s) g(y), 0)`,
and bounds the quadratic form of `C`. These are algebraic statements about real `2 × 2` matrices
(`Mat`) only: no derivative is taken here, the entries are written with the explicit functions
`df`, `dg` of the seed.

This module is supplementary: it is imported only by `Proof/Overview.lean` and is not in the
dependency closure of the main theorem (see the library README).

## Main definitions

* `Seed.straightFrame`: the matrix `[[1, 0], [b f'(s) g(y), 1 + b f(s) g'(y)]]`.
* `Seed.straightCurvature`: the matrix with first row
  `(l f'(s) g(y), l f(s) g'(y)) / (1 + b f(s) g'(y))` and second row zero.

## Main results

* `Seed.straight_curvature_id`: `straightCurvature * straightFrame` has first row
  `(l f'(s) g(y), l f(s) g'(y))` and second row zero, when `|b| ≤ K`.
* `Seed.straight_quadratic`: the quadratic form of `straightCurvature` is at most
  `(2η + ε K²)(x² + z²)` where `f'(s) ≤ η`, `0 ≤ g(y) ≤ 1`, `0 ≤ l ≤ 1` and `|b| ≤ K`.
-/

namespace BoussinesqWholePlane.Seed
open Matrix
noncomputable section
variable (p : Seed)

/-- The real `2 × 2` Jacobian matrix at `(s, y)` of the trial map
`(s, y) ↦ (s, y + b f(s) g(y))` of a seed `p` (second component `p.straight b s y`), with rows
indexed by the components and columns by `∂/∂s`, `∂/∂y`: first row `(1, 0)`,
second row `(b f'(s) g(y), 1 + b f(s) g'(y))`. The entries are
the derivatives certified by `straight_dx` and `straight_dy`; the determinant is
`p.jacStraight b s y`. -/
def straightFrame (b s y : ℝ) : Mat :=
  !![1,0; b*p.df s*p.g y,p.jacStraight b s y]

/-- The `2 × 2` matrix with first row `(l f'(s) g(y) / J, l f(s) g'(y) / J)` and second row
zero, where `J = p.jacStraight b s y = 1 + b f(s) g'(y)`, for a seed `p`, an amplitude `b` and a
real factor `l`. When `J ≠ 0` it is the matrix `C` with `C * p.straightFrame b s y` equal to the
matrix of partial derivatives in `(s, y)` of the vector field `(l f(s) g(y), 0)`; see
`straight_curvature_id`. -/
def straightCurvature (b l s y : ℝ) : Mat :=
  !![l*p.df s*p.g y / p.jacStraight b s y, l*p.f s*p.dg y / p.jacStraight b s y;0,0]

/-- For a seed `p` and an amplitude with `|b| ≤ K`, and all real `l`, `s`, `y`: the product
`p.straightCurvature b l s y * p.straightFrame b s y` is the matrix with first row
`(l f'(s) g(y), l f(s) g'(y))` and second row zero, i.e. the matrix of partial derivatives in
`(s, y)` of the vector field `(l f(s) g(y), 0)`. The hypothesis on `b` is used only to make
`1 + b f(s) g'(y)` positive (`jac_straight_lower`), so that one may divide by it. -/
theorem straight_curvature_id {b : ℝ} (hb : |b| ≤ p.K) (l s y : ℝ) :
    p.straightCurvature b l s y * p.straightFrame b s y =
      !![l*p.df s*p.g y, l*p.f s*p.dg y;0,0] := by
  have u : 0 < p.jacStraight b s y := by linarith [p.jac_straight_lower hb s y]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [straightFrame,straightCurvature,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  unfold jacStraight
  ring

/-- Upper bound for the quadratic form of `straightCurvature`. Let `p` be a seed, `|b| ≤ K`,
`0 ≤ l ≤ 1` and `η ≥ 0`, and let `(s, y)` be a point with `f'(s) ≤ η` (a one-sided bound) and
`0 ≤ g(y) ≤ 1`. Then for all real `x`, `z`,
`(x, z) · p.straightCurvature b l s y (x, z) ≤ (2η + ε K²)(x² + z²)`. In the proof the first
diagonal entry `l f'(s) g(y) / J` is at most `2η` and the upper right entry `l f(s) g'(y) / J` is
at most `2 ε K²` in absolute value, because `J = 1 + b f(s) g'(y) ≥ 1/2`, `|f| ≤ K` and
`|g'| ≤ ε K`; the second row is zero. -/
theorem straight_quadratic {b l η : ℝ} (hb : |b| ≤ p.K) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (he : 0 ≤ η) (s y : ℝ) (up : p.df s ≤ η) (g : 0 ≤ p.g y) (g' : p.g y ≤ 1)
    (x z : ℝ) :
    ![x,z] ⬝ᵥ p.straightCurvature b l s y *ᵥ ![x,z] ≤
        (2*η+p.ε*p.K^2)*(x^2+z^2) := by
  have e := p.jac_straight_lower hb s y
  have j : 0 < p.jacStraight b s y := by linarith
  have p₁ : l*p.df s*p.g y / p.jacStraight b s y ≤ 2*η := by
    rw [div_le_iff₀ j]
    have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up hl) g
    have u := mul_le_mul hl' g' g (by norm_num)
    linarith [mul_le_mul_of_nonneg_right u he,mul_le_mul_of_nonneg_right e he]
  have v := p.kp
  have r := p.eps
  have p₂ : |l*p.f s*p.dg y / p.jacStraight b s y| ≤ 2*(p.ε*p.K^2) := by
    rw [abs_div,abs_of_pos j,div_le_iff₀ j,abs_mul,abs_mul,abs_of_nonneg hl]
    have a := mul_le_mul (mul_le_mul hl' (p.prof.bound s) (abs_nonneg _) (by norm_num))
      (p.cut.slope y) (abs_nonneg _) (by positivity)
    linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ p.ε*p.K^2 by positivity)]
  let k := l*p.f s*p.dg y / p.jacStraight b s y
  have t : k*(x*z) ≤ p.ε*p.K^2*(x^2+z^2) := by
    have a : |x*z| ≤ (x^2+z^2)/2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (x+z)],by linarith [sq_nonneg (x-z)]⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    have b := mul_le_mul p₂ a (abs_nonneg _) (by positivity)
    unfold k
    linarith
  simp [straightCurvature,mulVec,dotProduct,Fin.sum_univ_two]
  unfold k at t
  linarith [mul_le_mul_of_nonneg_right p₁ (sq_nonneg x),mul_nonneg he (sq_nonneg z)]

end
end BoussinesqWholePlane.Seed
