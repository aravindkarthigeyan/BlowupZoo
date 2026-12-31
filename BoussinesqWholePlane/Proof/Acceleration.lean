/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Bounds

/-! # Acceleration bounds for the two velocity components

For a `Seed` `p` (profile `f` of the first coordinate with primitive `F`, cutoff `g` of the
second coordinate with derivatives `dg`, `ddg`, `dddg`, reciprocal length `ε > 0` and bound
`K ≥ 1` with `ε K³ ≤ 1/2`; `|F|, |f|, |g| ≤ K` and `|g'|, |g''|, |g'''| ≤ ε K`), the
compact shear of amplitude `b` puts the particle with label `(s, y)` at `(S, W)`, where
`S = s - b F(s) g'(W)` and, for `|b| ≤ K`, `W = p.W b s y` is the solution of
`W = y + b f(s) g(W)`. When `b` moves in time with `b' = a` and `b'' = δ`,
`Proof/Velocity.lean` gives the particle velocity `(p.u, p.v)` and the particle acceleration
`(p.ua, p.va)` at fixed label. This module bounds the two acceleration components uniformly in
the label, for `|b|, |a|, |δ| ≤ K`. The bounds feed the estimates of the momentum residuals
`rx`, `ry` in `Proof/Error.lean`. The module is supplementary: it is not in the dependency
closure of the main theorem (see the library README).

## Main results

* `Seed.va_close`: the acceleration `p.va` of the `W`-coordinate differs from its leading term
  `δ f(s) g(W)` by at most `18 ε K⁹`.
* `Seed.va_bound`: `|p.va| ≤ 19 K⁹`.
* `Seed.ua_bound`: the acceleration `p.ua` of the `S`-coordinate satisfies `|p.ua| ≤ 28 ε K¹²`.
-/

namespace BoussinesqWholePlane.Seed
noncomputable section

variable (p : Seed)

/-- The acceleration of the `W`-coordinate is close to its leading term: if `|b|, |a|, |δ| ≤ K`,
then for all labels `(s, y)`, with `W = p.W b s y`,
`|p.va b a δ s y - δ f(s) g(W)| ≤ 18 ε K⁹`. The difference equals
`(δ b f(s)² g(W) g'(W) + 2 a f(s) g'(W) v + b f(s) g''(W) v²) / D` with `v = p.v b a s y` and
`D = p.D b s y ≥ 1/2`, and every term carries a derivative of the cutoff `g`, of size at most
`ε K`. Used for the residual bound `ry_bound` in `Proof/Error.lean`. -/
theorem va_close {b a δ : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K)
    (s y : ℝ) :
    |p.va b a δ s y - δ * p.f s * p.g (p.W b s y)| ≤ 18*p.ε*p.K^9 := by
  let w := p.W b s y
  let v := p.v b a s y
  have hv := p.speed hb ha s y
  change |v| ≤ 2*p.K^3 at hv
  have h := p.kp
  have e := p.eps
  have d := p.D_lb hb s y
  have dn : p.D b s y ≠ 0 := by linarith
  have t : p.va b a δ s y - δ*p.f s*p.g w =
      (δ*p.f s*p.g w*b*p.f s*p.dg w + 2*a*p.f s*p.dg w*v +
      b*p.f s*p.ddg w*v^2) / p.D b s y := by
    unfold va
    rw [div_sub' dn]
    congr 1
    unfold D v w
    ring
  rw [t]
  rw [show 18*p.ε*p.K^9 = 2*(9*p.ε*p.K^9) by ring]
  apply abs_over _ d
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ p.K*p.K*p.K*p.K*p.K*(p.ε*p.K) + 2*p.K*p.K*(p.ε*p.K)*(2*p.K^3) +
        p.K*p.K*(p.ε*p.K)*(2*p.K^3)^2 := by
        gcongr <;> first | exact p.prof.bound _ | exact p.cut.bound _ |
          exact p.cut.slope _ | exact p.cut2_b _
    _ = 5*p.ε*p.K^6 + 4*p.ε*p.K^9 := by ring
    _ ≤ 5*p.ε*p.K^9 + 4*p.ε*p.K^9 := by
      gcongr
      · exact p.cap
      · norm_num
    _ = _ := by ring

/-- Uniform bound for the acceleration of the `W`-coordinate: if `|b|, |a|, |δ| ≤ K`, then
`|p.va b a δ s y| ≤ 19 K⁹` for all labels `(s, y)`. It follows from `va_close`, the bound
`|δ f(s) g(W)| ≤ K³` and `ε ≤ 1`. -/
theorem va_bound {b a δ : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K)
    (s y : ℝ) : |p.va b a δ s y| ≤ 19*p.K^9 := by
  have h := p.kp
  have x := p.va_close hb ha hd s y
  have z : |δ * p.f s * p.g (p.W b s y)| ≤ p.K^3 := by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    gcongr
    · exact p.prof.bound _
    · exact p.cut.bound _
  have t := abs_sub_abs_le_abs_sub (p.va b a δ s y) (δ*p.f s*p.g (p.W b s y))
  have e := p.ep1
  have d : p.K^3 ≤ p.K^9 := pow_le_pow_right₀ p.cap (by norm_num)
  nlinarith [show 0 ≤ p.K^9 by positivity]

/-- Uniform bound for the acceleration of the `S`-coordinate: if `|b|, |a|, |δ| ≤ K`, then
`|p.ua b a δ s y| ≤ 28 ε K¹²` for all labels `(s, y)`. Here
`p.ua = -(δ F(s) g'(W) + 2 a F(s) g''(W) v + b F(s) (g'''(W) v² + g''(W) p.va))`, in which every
term carries a derivative of the cutoff `g` of size at most `ε K`; the velocity `v` is bounded by
`2 K³` (`speed`) and `p.va` by `19 K⁹` (`va_bound`). Used for the residual bound `rx_bound` in
`Proof/Error.lean`. -/
theorem ua_bound {b a δ : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K)
    (s y : ℝ) : |p.ua b a δ s y| ≤ 28*p.ε*p.K^12 := by
  have h := p.kp
  have e := p.eps
  have v := p.speed hb ha s y
  have va := p.va_bound hb ha hd s y
  unfold ua
  rw [abs_neg]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ p.K*p.K*(p.ε*p.K) + 2*p.K*p.K*(p.ε*p.K)*(2*p.K^3) +
        p.K*p.K*((p.ε*p.K)*(2*p.K^3)^2 + (p.ε*p.K)*(19*p.K^9)) := by
        gcongr <;> try first | exact p.prim_b _ | exact p.cut.slope _ | exact p.cut2_b _
        apply (abs_add_le _ _).trans
        simp only [abs_mul,abs_pow]
        gcongr <;> first | exact p.cut2_b _ | exact p.cut3_b _
    _ = p.ε*p.K^3 + 4*p.ε*p.K^6 + 4*p.ε*p.K^9 + 19*p.ε*p.K^12 := by ring
    _ ≤ p.ε*p.K^12 + 4*p.ε*p.K^12 + 4*p.ε*p.K^12 + 19*p.ε*p.K^12 := by
      gcongr <;> first | exact p.cap | norm_num
    _ = _ := by ring

end
end BoussinesqWholePlane.Seed
