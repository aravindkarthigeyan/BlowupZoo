/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Energy

/-! # The straight trial map of a seed

Trial map for the new endpoint scheme, whose terminal Jacobian may
be inexact. The gauge term and the flux share a single localized factor.

For a `Seed` `p` (profile `f` with primitive `F`, cutoff `g` with derivative `dg`, constants
`ε`, `K` with `ε K³ ≤ 1/2`) and an amplitude `b`, the straight map is the explicit shear
`(s, y) ↦ (s, y + b f(s) g(y))` of the plane. Unlike the compact shear `Seed.X` of
`Proof/Seed.lean`, which is defined by inverting two scalar charts and has determinant `1`, this
map is given by a formula, and its Jacobian determinant `J = 1 + b f(s) g'(y)` need not be `1`. The
module records that the defect `1 - J` is the `s`-derivative of `-b B`, and that the covector
`(-l f(s) g(y), 0)` is a gradient up to `(0, l B)`, with the same localized factor
`B(s, y) = F(s) g'(y)` in both; this factor is bounded by `ε K²` and has squared `L²` norm at
most `4 ε K⁴` over the plane.

This module is supplementary: it is not in the dependency closure of the main theorem
`finite_time_blowup` and is reachable only through `Proof/Overview.lean` (see the library README,
which lists it among the earlier or independent studies of the localization). Within the library
only `Proof/StraightPressure.lean` uses it, through `jacStraight` and `jac_straight_lower`.

## Main definitions

* `Seed.straight`: the second component `y + b f(s) g(y)` of the straight map.
* `Seed.jacStraight`: its `y`-derivative `1 + b f(s) g'(y)`, the Jacobian determinant.
* `Seed.boundary`: the localized factor `B(s, y) = F(s) g'(y)`.
* `Seed.trialPotential`: the potential `-l F(s) g(y)`.

## Main results

* `Seed.jac_straight_lower`: `1/2 ≤ 1 + b f(s) g'(y)` when `|b| ≤ K`.
* `Seed.straight_flux`: `∂ₛ(-b B) = 1 - J`.
* `Seed.straight_gauge`: the two partial derivatives of the potential.
* `Seed.straight_bound`, `Seed.straight_energy`: `|B| ≤ ε K²` and `∫ B² ≤ 4 ε K⁴`.
-/
namespace BoussinesqWholePlane.Seed
open Set MeasureTheory Filter
noncomputable section
variable (p : Seed)

/-- The second component of the straight map with amplitude `b` at the point `(s, y)`:
`y + b f(s) g(y)`, where `f` is the profile and `g` the cutoff of the seed `p`. The map itself is
`(s, y) ↦ (s, y + b f(s) g(y))`; the first coordinate is unchanged. -/
def straight (b s y : ℝ) := y + b*p.f s*p.g y
/-- The quantity `1 + b f(s) g'(y)` (with `g'` the field `dg` of the seed): the derivative in `y`
of `straight b s y` (`straight_dy`), hence the Jacobian determinant of the straight map
`(s, y) ↦ (s, y + b f(s) g(y))`. -/
def jacStraight (b s y : ℝ) := 1 + b*p.f s*p.dg y
/-- The localized factor `B(s, y) = F(s) g'(y)`, the primitive of the profile times the derivative
of the cutoff. It vanishes for `|s| ≥ 1` and for `ε|y| ≥ 1`, and it appears both in the determinant
flux (`straight_flux`) and in the gauge term (`straight_gauge`). -/
def boundary (s y : ℝ) := p.F s*p.dg y
/-- The potential `-l F(s) g(y)` with amplitude `l`, whose partial derivatives are computed in
`straight_gauge`. -/
def trialPotential (l s y : ℝ) := -l*p.F s*p.g y

/-- For all real `b`, `s`, `y`, the function `x ↦ y + b f(x) g(y)` of the first variable
is differentiable at `s` with derivative `b f'(s) g(y)`, where `f'` is the field `df`. -/
theorem straight_dx (b s y : ℝ) :
    HasDerivAt (fun x => p.straight b x y) (b*p.df s*p.g y) s :=
  ((((p.prof.deriv s).const_mul b).mul_const (p.g y)).const_add y)

/-- For all real `b`, `s`, `y`, the function `y ↦ y + b f(s) g(y)` is differentiable at `y` with
derivative `jacStraight b s y = 1 + b f(s) g'(y)`. -/
theorem straight_dy (b s y : ℝ) :
    HasDerivAt (p.straight b s) (p.jacStraight b s y) y :=
  (hasDerivAt_id' y).fun_add ((p.cut.deriv y).const_mul (b*p.f s))

/-- If `|b| ≤ K` then `1 + b f(s) g'(y) ≥ 1/2` for all real `s`, `y`: the Jacobian determinant of
the straight map is bounded below, by `|b f(s)| · |g'(y)| ≤ |b f(s)| · ε K ≤ 1/2`
(`Seed.small_b`). In particular it is positive, which `Proof/StraightPressure.lean` uses to divide
by it. -/
theorem jac_straight_lower {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    1/2 ≤ p.jacStraight b s y := by
  have e : |b*p.f s*p.dg y| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (p.cut.slope _) (abs_nonneg _)).trans (p.small_b hb s)
  unfold jacStraight
  linarith [(abs_le.mp e).1]

/-- The determinant flux is `(-b boundary, 0)`: for all real `b`, `s`, `y`, the function
`x ↦ -b F(x) g'(y)` is differentiable at `s` with derivative `1 - jacStraight b s y`
`= -b f(s) g'(y)`. Thus the defect `1 - J` of the Jacobian determinant of the straight map is the
divergence of the vector field `(-b B, 0)` with `B = boundary`. -/
theorem straight_flux (b s y : ℝ) :
    HasDerivAt (fun x => -b*p.boundary x y) (1-p.jacStraight b s y) s := by
  apply (((p.prim s).mul_const (p.dg y)).const_mul (-b)).congr_deriv
  unfold jacStraight
  ring

/-- The covector `(-l f g, 0)` is `D trialPotential + (0, l boundary)`: for all real `l`, `s`, `y`,
the potential `Φ(s, y) = -l F(s) g(y)` has partial derivative `-l f(s) g(y)` in `s` and partial
derivative `-l F(s) g'(y) = -l B(s, y)` in `y`, each as a `HasDerivAt` statement in one variable
with the other fixed. -/
theorem straight_gauge (l s y : ℝ) :
    HasDerivAt (fun x => p.trialPotential l x y) (-l*p.f s*p.g y) s ∧
    HasDerivAt (p.trialPotential l s) (-(l*p.boundary s y)) y := by
  refine ⟨((p.prim s).const_mul (-l)).mul_const _,?_⟩
  apply ((p.cut.deriv y).const_mul (-l*p.F s)).congr_deriv
  unfold boundary
  ring

/-- The localized factor is uniformly small: `|F(s) g'(y)| ≤ ε K²` for all real `s`, `y`, from
`|F| ≤ K` and `|g'| ≤ ε K`. -/
theorem straight_bound (s y : ℝ) : |p.boundary s y| ≤ p.ε*p.K^2 := by
  unfold boundary
  rw [abs_mul]
  have a := mul_le_mul (p.prim_b s) (p.cut.slope y) (abs_nonneg _) p.kp.le
  linarith

/-- `L²` bound for the localized factor: the function `(s, y) ↦ (F(s) g'(y))²` is integrable over
`ℝ × ℝ` for Lebesgue measure and its integral is at most `4 ε K⁴`. This combines the pointwise
bound `B² ≤ ε² K⁴` (`straight_bound`), the vanishing of `B` outside the rectangle
`p.rect = [-1, 1] × [-1/ε, 1/ε]` and the area `4/ε` of that rectangle. -/
theorem straight_energy :
    Integrable (fun z : ℝ × ℝ => p.boundary z.1 z.2 ^ 2) ∧
    (∫ z : ℝ × ℝ, p.boundary z.1 z.2^2) ≤ 4*p.ε*p.K^4 := by
  let C := p.ε^2*p.K^4
  have hC : Integrable (p.rect.indicator (fun _ => C)) := by
    rw [integrable_indicator_iff p.rect_meas]
    exact integrableOn_const ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  have hn : ∀ᵐ z : ℝ × ℝ, 0 ≤ p.boundary z.1 z.2^2 :=
    Eventually.of_forall (fun _ => sq_nonneg _)
  have h : ∀ᵐ z : ℝ × ℝ, p.boundary z.1 z.2^2 ≤ p.rect.indicator (fun _ => C) z := by
    apply Eventually.of_forall
    rintro ⟨s,y⟩
    by_cases t : (s,y) ∈ p.rect
    · rw [indicator_of_mem t]
      have up := pow_le_pow_left₀ (abs_nonneg _) (p.straight_bound s y) 2
      rw [sq_abs] at up
      unfold C; dsimp
      linarith
    · rw [indicator_of_notMem t]
      have out : 1 ≤ |s| ∨ 1 ≤ p.ε * |y| := by
        by_contra! hc
        apply t
        exact ⟨abs_le.mp hc.1.le,abs_le.mp (by
          rw [← one_div,le_div_iff₀ p.eps,mul_comm]
          exact hc.2.le)⟩
      rcases out with u|u
      · simp [boundary,(p.prof_out s u).1]
      · simp [boundary,(p.cut_out y u).2.1]
  have cf := continuous_iff_continuousAt.mpr (fun x => (p.prim x).continuousAt)
  have cg := continuous_iff_continuousAt.mpr (fun x => (p.cut2 x).continuousAt)
  have ct : Continuous (fun z : ℝ × ℝ => p.boundary z.1 z.2 ^ 2) :=
    ((cf.comp continuous_fst).mul (cg.comp continuous_snd)).pow 2
  refine ⟨hC.mono_nonneg ct.aestronglyMeasurable hn h,?_⟩
  apply (integral_mono_of_nonneg hn hC h).trans
  rw [integral_indicator_const C p.rect_meas,p.rect_vol,smul_eq_mul]
  unfold C
  have e := p.eps
  field_simp
  linarith

end
end BoussinesqWholePlane.Seed
