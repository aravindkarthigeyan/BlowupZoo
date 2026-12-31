/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Jacobian

/-! # Normal and tangential velocities in the shear chart

For a seed `p` the shear chart is `p.X b (s, y) = (p.S b s y, p.W b s y)`, where `w = p.W b s y`
is the root of `w - b * f s * g w = y` (unique when `|b| ≤ p.K`) and
`p.S b s y = s - b * F s * g' w` (see `Proof.Seed`; here `F' = f`, and `g'`, `g''`, `g'''` are the
fields `dg`, `ddg`, `dddg`). When the amplitude `b` moves in time with `b' = a` and `a' = δ`, a
particle with fixed label `(s, y)` has position `p.X b (s, y)`. This module writes down the first
and second time derivatives of that position in closed form and proves that they are the
derivatives. Throughout, `u` refers to the first component `S` (the coordinate normal to the
temperature layers, in the convention of `Proof.Seed`) and `v` to the second component `W` (the
tangential coordinate), and `D = 1 - b * f s * g' w` is the denominator `p.D b s y`, which is at
least `1/2` when `|b| ≤ p.K`.

## Main definitions

* `Seed.v`, `Seed.u`: the velocities `∂ₜ W` and `∂ₜ S` at fixed label, as functions of `b` and
  `a = b'`.
* `Seed.va`, `Seed.ua`: the accelerations `∂ₜ v` and `∂ₜ u`, as functions of `b`, `a = b'`,
  `δ = a'`.

## Main results

* `Seed.deriv_v`, `Seed.deriv_u`: at a time `t` where the amplitude `B` is differentiable and
  `|B t| ≤ p.K`, `v` and `u` are the time derivatives of `W` and `S` at fixed label.
* `Seed.deriv_va`, `Seed.deriv_ua`: if moreover `B' t = A t` and `A` is differentiable at `t`,
  then `va` and `ua` are the time derivatives at `t` of `v` and `u` along `(B, A)`.
* `Seed.at_rest`: at `b = 0` the chart is the identity, and at `b = a = 0` both velocities vanish.

The four derivative statements are combined, for the path `b = δ t² / 2`, `a = δ t`, in
`motion` of `Proof.Localization`. Like `Proof.Seed`, this module is supplementary: it is reachable
only through `Proof.Overview` and is not in the dependency closure of the main theorem (see the
library README).
-/

namespace BoussinesqWholePlane.Seed
noncomputable section
variable (p : Seed)

/-- Tangential velocity of a particle at fixed label `(s, y)`: the rate of change of the second
chart component `w = p.W b s y` when the amplitude `b` moves with speed `b' = a`, namely
`v = a * f s * g w / D` with `D = p.D b s y = 1 - b * f s * g' w`. This is a definition for all
real `b a s y`; it is shown to be the derivative in `deriv_v` under `|b| ≤ p.K`. -/
def v (b a s y : ℝ) := a * p.f s * p.g (p.W b s y) / p.D b s y
/-- Normal velocity of a particle at fixed label `(s, y)`: the rate of change of the first chart
component `p.S b s y = s - b * F s * g' w`, `w = p.W b s y`, when the amplitude `b` moves with
speed `b' = a`, namely `u = -a * F s * g' w - b * F s * g'' w * v` with `v = p.v b a s y`. It is
shown to be the derivative in `deriv_u`. -/
def u (b a s y : ℝ) :=
  -a * p.F s * p.dg (p.W b s y) - b*p.F s * p.ddg (p.W b s y) * p.v b a s y

/-- Tangential acceleration at fixed label `(s, y)` for `b' = a`, `b'' = δ`: the time derivative of
`p.v b a s y`, namely
`va = (δ * f s * g w + 2 * a * f s * g' w * v + b * f s * g'' w * v²) / D`,
where `w = p.W b s y`, `v = p.v b a s y` and `D = p.D b s y` (see `deriv_va`). -/
def va (b a δ s y : ℝ) :=
  (δ * p.f s * p.g (p.W b s y) +
    2*a * p.f s * p.dg (p.W b s y) * p.v b a s y +
    b * p.f s * p.ddg (p.W b s y) * p.v b a s y ^ 2) / p.D b s y

/-- Normal acceleration at fixed label `(s, y)` for `b' = a`, `b'' = δ`: the time derivative of
`p.u b a s y`, namely
`ua = -(δ * F s * g' w + 2 * a * F s * g'' w * v + b * F s * (g''' w * v² + g'' w * va))`,
where `w = p.W b s y`, `v = p.v b a s y` and `va = p.va b a δ s y` (see `deriv_ua`). -/
def ua (b a δ s y : ℝ) :=
  -(δ * p.F s * p.dg (p.W b s y) +
    2*a * p.F s * p.ddg (p.W b s y) * p.v b a s y +
    b * p.F s * (p.dddg (p.W b s y) * p.v b a s y ^ 2 +
      p.ddg (p.W b s y) * p.va b a δ s y))

/-- If the amplitude `B : ℝ → ℝ` has derivative `a` at time `t` and `|B t| ≤ p.K`, then for every
fixed label `(s, y)` the second chart component `r ↦ p.W (B r) s y` has derivative
`p.v (B t) a s y` at `t`. -/
theorem deriv_v {B : ℝ → ℝ} {t a : ℝ} (hB : HasDerivAt B a t) (hb : |B t| ≤ p.K)
    (s y : ℝ) : HasDerivAt (fun r => p.W (B r) s y) (p.v (B t) a s y) t := by
  simpa [v] using p.derivW hB (hasDerivAt_const t s) (hasDerivAt_const t y) hb

/-- If the amplitude `B : ℝ → ℝ` has derivative `a` at time `t` and `|B t| ≤ p.K`, then for every
fixed label `(s, y)` the first chart component `r ↦ p.S (B r) s y` has derivative
`p.u (B t) a s y` at `t`. -/
theorem deriv_u {B : ℝ → ℝ} {t a : ℝ} (hB : HasDerivAt B a t) (hb : |B t| ≤ p.K)
    (s y : ℝ) : HasDerivAt (fun r => p.S (B r) s y) (p.u (B t) a s y) t := by
  have h := p.derivS (y:=fun _ => y) hB (hasDerivAt_const t s) (p.deriv_v hB hb s y)
  convert h using 1
  unfold u
  ring

/-- If `B` has derivative `A t` at `t`, `A` has derivative `δ` at `t` and `|B t| ≤ p.K`, then for
every fixed label `(s, y)` the tangential velocity `r ↦ p.v (B r) (A r) s y` has derivative
`p.va (B t) (A t) δ s y` at `t`. The relation `B' = A` is required at the single time `t` only. -/
theorem deriv_va {B A : ℝ → ℝ} {t δ : ℝ} (hB : HasDerivAt B (A t) t)
    (hA : HasDerivAt A δ t) (hb : |B t| ≤ p.K) (s y : ℝ) :
    HasDerivAt (fun r => p.v (B r) (A r) s y) (p.va (B t) (A t) δ s y) t := by
  have hw := p.deriv_v hB hb s y
  have n := (hA.mul_const (p.f s)).mul ((p.cut.deriv _).comp t hw)
  have d := ((hB.mul_const (p.f s)).mul ((p.cut2 _).comp t hw)).const_sub 1
  have nz : p.D (B t) s y ≠ 0 := by linarith [p.D_lb hb s y]
  convert (n.div d nz) using 1
  · rfl
  unfold va v
  simp only [Function.comp_apply, Pi.mul_apply]
  unfold D at *
  generalize 1-B t * p.f s * p.dg (p.W (B t) s y) = D0 at nz ⊢
  field_simp [nz]
  ring

/-- If `B` has derivative `A t` at `t`, `A` has derivative `δ` at `t` and `|B t| ≤ p.K`, then for
every fixed label `(s, y)` the normal velocity `r ↦ p.u (B r) (A r) s y` has derivative
`p.ua (B t) (A t) δ s y` at `t`. -/
theorem deriv_ua {B A : ℝ → ℝ} {t δ : ℝ} (hB : HasDerivAt B (A t) t)
    (hA : HasDerivAt A δ t) (hb : |B t| ≤ p.K) (s y : ℝ) :
    HasDerivAt (fun r => p.u (B r) (A r) s y) (p.ua (B t) (A t) δ s y) t := by
  have hw := p.deriv_v hB hb s y
  have hv := p.deriv_va hB hA hb s y
  have n := (hA.neg.mul_const (p.F s)).mul ((p.cut2 _).comp t hw)
  have d := ((hB.mul_const (p.F s)).mul ((p.cut3 _).comp t hw)).mul hv
  convert n.sub d using 1
  · rfl
  unfold ua
  simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
  ring

/-- The chart at rest: for all real `s`, `y`, the map with zero amplitude is the identity,
`p.X 0 (s, y) = (s, y)`, and with zero amplitude and zero amplitude speed both velocities vanish,
`p.u 0 0 s y = 0` and `p.v 0 0 s y = 0`. -/
theorem at_rest (s y : ℝ) : p.X 0 (s,y) = (s,y) ∧ p.u 0 0 s y = 0 ∧ p.v 0 0 s y = 0 := by
  have t := p.eqW (b:=0) (by simpa using p.kp.le) s y
  simp only [zero_mul,add_zero] at t
  simp [X,S,u,v,t]

end
end BoussinesqWholePlane.Seed
