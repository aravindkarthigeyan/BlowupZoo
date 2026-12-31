/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Pressure

/-! # Momentum errors inside and outside the shear core

For a `Seed` `p` (profile `f` with primitive `F`, both vanishing for `|s| ≥ 1`; cutoff `g`, equal to
`1` for `ε|w| ≤ 1/2` and to `0` for `ε|w| ≥ 1`; constant `K ≥ 1`) the compact shear of amplitude `b`
moves the label `(s, y)` to `(S, W) = (p.S b s y, p.W b s y)`, where `S = s - b F(s) g'(W)` and,
for `|b| ≤ K`, `W` is the unique solution of `W = y + b f(s) g(W)`.
Here `s` is the coordinate normal to the temperature layers and `y` the
tangential one. When the amplitude has velocity `a` and acceleration `δ`, the particle has
acceleration `(p.ua, p.va)`. The trial pressure is `l F(x) g(w)`, with gradient `(p.px, p.pw)`.

This module defines the residuals of the two momentum equations at a fixed label and shows that,
when `|b|, |a|, |δ|, |l| ≤ K`, they are at most `30 ε K ^ 12` and `20 ε K ^ 12` in absolute value at
every label, and that for `|b| ≤ K` they vanish identically both outside the support of the shear
and on the core where the cutoff equals `1`. The bounds and the vanishing outside the support are
integrated in `Proof/Energy.lean`. The module is supplementary: it is not in the dependency closure
of the main theorem.

## Main definitions

* `Seed.rx`, `Seed.ry`: the normal and tangential momentum residuals.

## Main results

* `Seed.rx_bound`, `Seed.ry_bound`: `|rx| ≤ 30 ε K ^ 12` and `|ry| ≤ 20 ε K ^ 12` when the four
  parameters `b, a, δ, l` are at most `K` in absolute value.
* `Seed.compact_error`: for `|b| ≤ K` both residuals vanish where `1 ≤ |s|` or `1 ≤ ε|y|`.
* `Seed.core_error`: for `|b| ≤ K` both residuals vanish where `ε|y + b f(s)| ≤ 1/2` and
  `ε|y| ≤ 1/2`.
-/

namespace BoussinesqWholePlane.Seed
noncomputable section

variable (p : Seed)

/-- Residual of the normal momentum equation at the fixed label `(s, y)`:
`rx = ua + l f(S) g(W) - l f(s) g(y)`, the normal acceleration `p.ua b a δ s y` of the particle,
plus the normal derivative `p.px` of the trial pressure `l F g` at the particle position
`(S, W) = (p.S b s y, p.W b s y)`, minus the term `l f(s) g(y)`, which is the same derivative
`p.px l s y` evaluated at the label itself. The parameters are the amplitude `b` of the shear, its
velocity `a`, its acceleration `δ` and the pressure amplitude `l`; no bound on them is assumed in
the definition. -/
def rx (b a δ l s y : ℝ) :=
  p.ua b a δ s y + p.px l (p.S b s y) (p.W b s y) - l * p.f s * p.g y
/-- Residual of the tangential momentum equation at the fixed label `(s, y)`:
`ry = va + l F(S) g'(W) - δ f(s) g(y)`, the tangential acceleration `p.va b a δ s y` of the
particle, plus the tangential derivative `p.pw` of the trial pressure `l F g` at the particle
position `(S, W) = (p.S b s y, p.W b s y)`, minus the term `δ f(s) g(y)` evaluated at the label.
The parameters `b, a, δ, l` are as in `rx`. -/
def ry (b a δ l s y : ℝ) :=
  p.va b a δ s y + p.pw l (p.S b s y) (p.W b s y) - δ * p.f s * p.g y

/-- If `|b|, |a|, |δ|, |l| ≤ K`, the normal residual satisfies `|rx| ≤ 30 ε K ^ 12` at every label
`(s, y)`. The proof adds the bound `|ua| ≤ 28 ε K ^ 12` to the estimate
`|f(S) g(W) - f(s) g(y)| ≤ 2 ε K ^ 5` multiplied by `|l| ≤ K`. -/
theorem rx_bound {b a δ l : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K)
    (hl : |l| ≤ p.K) (s y : ℝ) :
    |p.rx b a δ l s y| ≤ 30*p.ε*p.K^12 := by
  have h := p.kp
  have e := p.eps
  calc
    _ = |p.ua b a δ s y + l*(p.f (p.S b s y)*p.g (p.W b s y)-p.f s*p.g y)| := by
      congr 1; unfold rx px; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 28*p.ε*p.K^12 + p.K*(2*p.ε*p.K^5) := by
      rw [abs_mul]
      exact add_le_add (p.ua_bound hb ha hd s y)
        (mul_le_mul hl (p.theta_close hb _ _) (abs_nonneg _) h.le)
    _ = 28*p.ε*p.K^12 + 2*p.ε*p.K^6 := by ring
    _ ≤ 28*p.ε*p.K^12 + 2*p.ε*p.K^12 := by
      gcongr
      · exact p.cap
      · norm_num
    _ = _ := by ring

/-- If `|b|, |a|, |δ|, |l| ≤ K`, the tangential residual satisfies `|ry| ≤ 20 ε K ^ 12` at every
label `(s, y)`. The proof splits `ry` into three terms and bounds their absolute values:
`va - δ f(s) g(W)` by `18 ε K ^ 9`, `δ f(s) (g(W) - g(y))` by `ε K ^ 6`, and the pressure term
`l F(S) g'(W)` by `ε K ^ 3`. -/
theorem ry_bound {b a δ l : ℝ} (hb : |b| ≤ p.K) (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K)
    (hl : |l| ≤ p.K) (s y : ℝ) :
    |p.ry b a δ l s y| ≤ 20*p.ε*p.K^12 := by
  have h := p.kp
  have e := p.eps
  let w := p.W b s y
  let z := p.S b s y
  calc
    _ = |(p.va b a δ s y - δ*p.f s*p.g w) + δ*p.f s*(p.g w-p.g y) + l*p.F z*p.dg w| := by
      congr 1; unfold ry pw z w; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 18*p.ε*p.K^9 + p.K*p.K*(p.ε*p.K^4) + p.K*p.K*(p.ε*p.K) := by
      apply add_le_add
      · apply (abs_add_le _ _).trans
        apply add_le_add (p.va_close hb ha hd s y)
        rw [abs_mul,abs_mul]
        gcongr
        · exact p.prof.bound _
        · exact p.g_close hb s y
      · rw [abs_mul,abs_mul]
        gcongr
        · exact p.prim_b _
        · exact p.cut.slope _
    _ = 18*p.ε*p.K^9 + p.ε*p.K^6 + p.ε*p.K^3 := by ring
    _ ≤ 18*p.ε*p.K^12 + p.ε*p.K^12 + p.ε*p.K^12 := by
      gcongr <;> first | exact p.cap | norm_num
    _ = _ := by ring

/-- Outside the support of the shear both residuals vanish: if `|b| ≤ K` and the label satisfies
`1 ≤ |s|` or `1 ≤ ε|y|`, then `rx = 0` and `ry = 0` for all real `a`, `δ`, `l`. There the particle
map fixes the label, and either `F(s) = f(s) = 0` or `g` and its first three derivatives vanish
at `y`. -/
theorem compact_error {b : ℝ} (hb : |b| ≤ p.K) (a δ l : ℝ) {s y : ℝ}
    (h : 1 ≤ |s| ∨ 1 ≤ p.ε * |y|) :
    p.rx b a δ l s y = 0 ∧ p.ry b a δ l s y = 0 := by
  have t := Prod.mk.inj (p.outside hb h)
  change p.S b s y = s ∧ p.W b s y = y at t
  rcases h with h|h
  · obtain ⟨e,f⟩ := p.prof_out s h
    simp [rx,ry,px,pw,ua,va,t,e,f]
  · obtain ⟨e,f,g,k⟩ := p.cut_out y h
    simp [rx,ry,px,pw,ua,va,t,e,f,g,k]

/-- On the core both residuals vanish: if `|b| ≤ K`, `ε|y + b f(s)| ≤ 1/2` and `ε|y| ≤ 1/2`, then
`rx = 0` and `ry = 0` for all real `a`, `δ`, `l`. There the particle map is the exact shear
`(s, y) ↦ (s, y + b f(s))`, the cutoff `g` equals `1` at `y` and at `y + b f(s)`, and its first
three derivatives vanish at `y + b f(s)`. -/
theorem core_error {b : ℝ} (hb : |b| ≤ p.K) (a δ l : ℝ) {s y : ℝ}
    (h : p.ε * |y + b*p.f s| ≤ 1/2) (hy : p.ε * |y| ≤ 1/2) :
    p.rx b a δ l s y = 0 ∧ p.ry b a δ l s y = 0 := by
  have t := Prod.mk.inj (p.on_core hb h)
  change p.S b s y = s ∧ p.W b s y = y + b*p.f s at t
  obtain ⟨e,f,g,k⟩ := p.cut_in _ h
  simp [rx,ry,px,pw,ua,va,D,t,e,f,g,k,(p.cut_in y hy).1]

end
end BoussinesqWholePlane.Seed
