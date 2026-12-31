/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Velocity

/-! # Speed and closeness-to-identity estimates for the compact shear

Throughout, `p : Seed` (see `Proof/Seed.lean`) has constants `p.ε > 0`, `p.K ≥ 1` with
`p.ε * p.K ^ 3 ≤ 1/2`, a profile `p.f` (with primitive `p.F`) of the first label `s` and a cutoff
`p.g` of the second label `y`, where `|f|, |F|, |f'|, |g| ≤ K` and `|g'| ≤ ε K` everywhere. For an
amplitude `b` with `|b| ≤ K` the compact shear is `p.X b (s,y) = (p.S b s y, p.W b s y)`, where
`W = p.W b s y` is the solution of `W = y + b f(s) g(W)` and `p.S b s y = s - b F(s) g'(W)`.

This module proves the zeroth-order estimates for this map, for all real labels `(s,y)` and all
`|b| ≤ K`: the velocity `p.v` of the second component is at most `2 K³` when the amplitude speed
`a` satisfies `|a| ≤ K`; the image `(S, W)` differs from the label `(s, y)` by at most `ε K³` in
the first component and `K³` in the second; and the product `f(S) g(W)` evaluated at the image
differs from `f(s) g(y)` by at most `2 ε K⁵`. The results are used in the acceleration bounds of
`Proof/Acceleration.lean` and in the bounds for the momentum residuals in `Proof/Error.lean`.
Like those modules, this one is supplementary: it is not in the dependency closure of the main
theorem `finite_time_blowup` (see the library README).

## Main results

* `Seed.abs_over` : `|x / y| ≤ 2 M` when `|x| ≤ M` and `y ≥ 1/2` (no seed is involved).
* `Seed.speed` : `|v| ≤ 2 K³` when `|b|, |a| ≤ K`.
* `Seed.W_close`, `Seed.S_close` : `|W - y| ≤ K³` and `|S - s| ≤ ε K³` when `|b| ≤ K`.
* `Seed.g_close` : `|g(W) - g(y)| ≤ ε K⁴` when `|b| ≤ K`.
* `Seed.theta_close` : `|f(S) g(W) - f(s) g(y)| ≤ 2 ε K⁵` when `|b| ≤ K`.
-/

namespace BoussinesqWholePlane.Seed
noncomputable section

variable (p : Seed)

/-- Division by a denominator bounded below by `1/2`: for real `x`, `y`, `M`, if `|x| ≤ M` and
`1/2 ≤ y`, then `|x / y| ≤ 2 * M`. The statement does not involve the seed; it is applied with
`y` the denominator `p.D b s y`, which is at least `1/2` by `Seed.D_lb`. -/
theorem abs_over {x y M : ℝ} (hx : |x| ≤ M) (hy : 1/2 ≤ y) : |x/y| ≤ 2*M := by
  have h : 0 < y := by linarith
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith [abs_nonneg x]

/-- Bound on the velocity `p.v b a s y = a f(s) g(W) / D` of the second component of the compact
shear, where `W = p.W b s y` and `D = p.D b s y = 1 - b f(s) g'(W)`: if `|b| ≤ K` and `|a| ≤ K`
(in `Seed.deriv_v`, `a` is the time derivative of the amplitude `b`), then `|p.v b a s y| ≤ 2 K³`
for all real `s`, `y`. The proof uses `|f|, |g| ≤ K` and `D ≥ 1/2`. -/
theorem speed {b a : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (s y : ℝ) :
    |p.v b a s y| ≤ 2*p.K^3 := by
  apply abs_over _ (p.D_lb hb s y)
  rw [abs_mul,abs_mul,pow_succ,pow_two]
  have h := p.kp
  gcongr
  · exact p.prof.bound _
  · exact p.cut.bound _

/-- The second component of the compact shear stays within `K³` of its label: if `|b| ≤ K`, then
`|p.W b s y - y| ≤ K³` for all real `s`, `y`, because `W - y = b f(s) g(W)` (`Seed.eqW`) and
`|f|, |g| ≤ K`. -/
theorem W_close {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    |p.W b s y-y| ≤ p.K^3 := by
  have h := p.kp
  have e : p.W b s y-y = b*p.f s*p.g (p.W b s y) := sub_eq_iff_eq_add.mpr
    ((p.eqW hb s y).trans (add_comm _ _))
  rw [e,abs_mul,abs_mul,pow_succ,pow_two]
  gcongr
  · exact p.prof.bound _
  · exact p.cut.bound _

/-- The first component of the compact shear is within `ε K³` of its label: if `|b| ≤ K`, then
`|p.S b s y - s| ≤ ε K³` for all real `s`, `y`, because `S - s = -b F(s) g'(W)` with `|F| ≤ K`
and `|g'| ≤ ε K`. -/
theorem S_close {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    |p.S b s y-s| ≤ p.ε*p.K^3 := by
  have h := p.kp
  have e := p.eps
  unfold S
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul]
  calc
    _ ≤ p.K * p.K * (p.ε*p.K) := by
      gcongr
      · exact p.prim_b _
      · exact p.cut.slope _
    _ = _ := by ring

/-- The cutoff changes by at most `ε K⁴` between the label and its image: if `|b| ≤ K`, then
`|g(p.W b s y) - g(y)| ≤ ε K⁴` for all real `s`, `y`. This combines the Lipschitz constant `ε K`
of `g` with `W_close`. It is used in `theta_close` and in `Seed.ry_bound`. -/
theorem g_close {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    |p.g (p.W b s y)-p.g y| ≤ p.ε * p.K ^ 4 := by
  have h := p.kp
  have e := p.eps
  calc
    _ ≤ p.ε*p.K*|p.W b s y-y| := lip p.cut.deriv p.cut.slope _ _
    _ ≤ p.ε*p.K*p.K^3 := by gcongr; exact p.W_close hb s y
    _ = _ := by ring

/-- The product `(s,y) ↦ f(s) g(y)` changes by at most `2 ε K⁵` under the compact shear: if
`|b| ≤ K`, then `|f(S) g(W) - f(s) g(y)| ≤ 2 ε K⁵` for all real `s`, `y`, where `S = p.S b s y` and
`W = p.W b s y`. The proof splits the difference as `(f(S) - f(s)) g(W) + f(s) (g(W) - g(y))` and
uses `S_close`, the Lipschitz constant `K` of `f`, and `g_close`. It is used in
`Seed.rx_bound`. -/
theorem theta_close {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    |p.f (p.S b s y)*p.g (p.W b s y)-p.f s*p.g y| ≤ 2*p.ε*p.K^5 := by
  have h := p.kp
  have e := p.eps
  let w := p.W b s y
  let z := p.S b s y
  have u : |p.f z - p.f s| ≤ p.K * (p.ε * p.K^3) :=
    (lip p.prof.deriv p.prof.slope z s).trans (mul_le_mul_of_nonneg_left (p.S_close hb _ _) h.le)
  calc
    _ = |(p.f z - p.f s)*p.g w + p.f s*(p.g w-p.g y)| := by congr 1; unfold w z; ring
    _ ≤ |p.f z-p.f s| * |p.g w| + |p.f s| * |p.g w-p.g y| := by
      rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
    _ ≤ p.K*(p.ε*p.K^3)*p.K + p.K*(p.ε*p.K^4) := by
      gcongr
      · exact p.cut.bound _
      · exact p.prof.bound _
      · exact p.g_close hb _ _
    _ = _ := by ring

end
end BoussinesqWholePlane.Seed
