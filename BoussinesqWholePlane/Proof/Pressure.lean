/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Acceleration

/-! # The trial pressure of a compact shear and its Hessian

For a `Seed` `p` (profile `f` with primitive `F` and derivative `f' = p.df` in the coordinate `x`
normal to the temperature layers, cutoff `g` with derivatives `g' = p.dg`, `g'' = p.ddg` in the
tangential coordinate `w`, reciprocal cutoff length `ε > 0` and common bound `K ≥ 1`, so that
`|f|, |F| ≤ K` and `|g'|, |g''| ≤ ε K`), this module introduces the product trial pressure
`l * F x * g w` with amplitude `l`, as a function of the position `(x, w)` (in `Proof/Error.lean`
it is evaluated at the particle position), computes its gradient and its four second partial
derivatives, and bounds its Hessian quadratic form from above, at every point of the plane.

The module is supplementary: it is reachable only through `Proof/Overview.lean` and is not in the
dependency closure of the main theorem (see the library README).

## Main definitions

* `Seed.pressure`: the trial pressure `l * F x * g w`.
* `Seed.px`, `Seed.pw`: its partial derivatives `l * f x * g w` and `l * F x * g' w`.

## Main results

* `Seed.grad`: `px` and `pw` are the partial derivatives of `pressure`.
* `Seed.hessian`: the second partial derivatives `l f' g`, `l f g'` (both mixed ones) and
  `l F g''`.
* `Seed.hessian_top`: if `0 ≤ l ≤ 1`, `f' ≤ m` with `m ≥ 0` and `0 ≤ g ≤ 1`, the Hessian quadratic
  form at `(r, z)` is at most `(m + 2 ε K²) (r² + z²)`; used in the proof of `long_strip` in
  `Proof/Localization.lean` to obtain the Hessian bound `(η + ρ) (r² + z²)` of `Localized`.
-/

namespace BoussinesqWholePlane.Seed
noncomputable section

variable (p : Seed)

/-- The trial pressure of the seed `p` with amplitude `l`, in Eulerian coordinates `(x, w)`
(`x` normal and `w` tangent to the temperature layers): the product `l * F x * g w` of the
amplitude, the primitive `F` of the profile `f` and the cutoff `g`. -/
def pressure (l x w : ℝ) := l * p.F x * p.g w
/-- The `x`-derivative `l * f x * g w` of the trial pressure `p.pressure l` (see `Seed.grad`),
where `f = F'` is the profile of the seed. -/
def px (l x w : ℝ) := l * p.f x * p.g w
/-- The `w`-derivative `l * F x * g' w` of the trial pressure `p.pressure l` (see `Seed.grad`),
where `g' = p.dg` is the derivative of the cutoff. -/
def pw (l x w : ℝ) := l * p.F x * p.dg w

/-- Gradient of the trial pressure: for every seed `p` and all real `l`, `x`, `w`, the function
`p.pressure l` has partial derivative `p.px l x w` in its first variable at `x` (with `w` fixed)
and `p.pw l x w` in its second variable at `w` (with `x` fixed). No smallness is used, only
`F' = f` and `g' = dg` from the seed. -/
theorem grad (l x w : ℝ) :
    HasDerivAt (fun z => p.pressure l z w) (p.px l x w) x ∧
    HasDerivAt (fun z => p.pressure l x z) (p.pw l x w) w :=
  ⟨((p.prim x).const_mul l).mul_const _, (p.cut.deriv w).const_mul _⟩

/-- Second partial derivatives of the trial pressure, for every seed `p` and all real `l`, `x`,
`w`: `∂ₓ px = l * f' x * g w`, `∂_w px = l * f x * g' w`, `∂ₓ pw = l * f x * g' w` and
`∂_w pw = l * F x * g'' w`, where `f' = p.df`, `g' = p.dg`, `g'' = p.ddg`. Each is a derivative
in one variable at the given point with the other variable held fixed. -/
theorem hessian (l x w : ℝ) :
    HasDerivAt (fun z => p.px l z w) (l*p.df x*p.g w) x ∧
    HasDerivAt (fun z => p.px l x z) (l*p.f x*p.dg w) w ∧
    HasDerivAt (fun z => p.pw l z w) (l*p.f x*p.dg w) x ∧
    HasDerivAt (fun z => p.pw l x z) (l*p.F x*p.ddg w) w :=
  ⟨((p.prof.deriv x).const_mul _).mul_const _,(p.cut.deriv w).const_mul _,
    ((p.prim x).const_mul _).mul_const _, (p.cut2 w).const_mul _⟩

/-- Upper bound for the Hessian quadratic form of the trial pressure. Let `p` be a seed, let
`0 ≤ l ≤ 1` and `m ≥ 0`, and assume `f' x ≤ m` for all `x` and `0 ≤ g w ≤ 1` for all `w`. Then
for all real `x`, `w`, `r`, `z`,
`l f'(x) g(w) r² + 2 l f(x) g'(w) r z + l F(x) g''(w) z² ≤ (m + 2 ε K²) (r² + z²)`.
Here `ε = p.ε`, `K = p.K`; the left side is the quadratic form at `(r, z)` of the second
derivatives computed in `Seed.hessian`. The terms containing derivatives of the cutoff are
absorbed using `|f|, |F| ≤ K` and `|g'|, |g''| ≤ ε K`. -/
theorem hessian_top {l m : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m)
    (hp : ∀ x, p.df x ≤ m) (hg : ∀ w, 0 ≤ p.g w ∧ p.g w ≤ 1) (x w r z : ℝ) :
    l*p.df x*p.g w*r^2 + 2*(l*p.f x*p.dg w)*r*z + l*p.F x*p.ddg w*z^2 ≤
    (m+2*p.ε*p.K^2)*(r^2+z^2) := by
  have h := p.kp
  have e := p.eps
  have ha : l*p.df x*p.g w ≤ m := by
    calc
      _ ≤ l*m*p.g w := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp x) hl) (hg w).1
      _ ≤ 1*m*1 := mul_le_mul (by gcongr) (hg w).2 (hg w).1 (by positivity)
      _ = _ := by ring
  have hb : |l*p.f x*p.dg w| ≤ p.ε*p.K^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl]
    calc
      _ ≤ 1*p.K*(p.ε*p.K) := by
        gcongr
        · exact p.prof.bound _
        · exact p.cut.slope _
      _ = _ := by ring
  have hc : l*p.F x*p.ddg w ≤ p.ε*p.K^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hl]
    calc
      _ ≤ 1*p.K*(p.ε*p.K) := by
        gcongr
        · exact p.prim_b _
        · exact p.cut2_b _
      _ = _ := by ring
  have ht : 2*(l*p.f x*p.dg w)*r*z ≤ p.ε*p.K^2*(r^2+z^2) := by
    calc
      _ ≤ |2*(l*p.f x*p.dg w)*r*z| := le_abs_self _
      _ = |l*p.f x*p.dg w| * (2*|r| * |z|) := by
        rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
      _ ≤ p.ε*p.K^2*(r^2+z^2) := by
        apply mul_le_mul hb _ (by positivity) (by positivity)
        nlinarith [sq_nonneg (|r|-|z|),sq_abs r,sq_abs z]
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg r),
    mul_le_mul_of_nonneg_right hc (sq_nonneg z),mul_nonneg hm (sq_nonneg z),
    show 0 ≤ p.ε*p.K^2*r^2 by positivity]

end
end BoussinesqWholePlane.Seed
