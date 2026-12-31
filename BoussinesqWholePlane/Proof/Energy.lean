/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Error

/-! # Integrating the squared momentum error

For a compact shear `p : Seed` (profile `f` with primitive `F` supported in `|s| ≤ 1`, cutoff `g`
equal to `1` for `ε|w| ≤ 1/2` and to `0` for `ε|w| ≥ 1`, constants `1 ≤ K` and `ε K³ ≤ 1/2`), the
module `Error` defines the residuals `rx`, `ry` of the normal and tangential momentum equations at
the label `(s, y)`. They depend on four real parameters: the amplitude `b` of the shear, the
velocity `a` and the acceleration `δ` of that amplitude, and the amplitude `l` of the trial
pressure; in this module these are arbitrary real numbers, not functions of time. Here the pointwise
bounds of `Error` are integrated over the label plane `ℝ × ℝ` for Lebesgue measure: when
`|b|, |a|, |δ|, |l| ≤ K`, the residuals vanish outside the rectangle `[-1, 1] × [-1/ε, 1/ε]`, whose
area is `4/ε`, and are at most `30 ε K¹²` and `20 ε K¹²` in absolute value, so the integral of the
sum of their squares is at most `5200 ε K²⁴`.

This module is supplementary: it is not in the dependency closure of the main theorem
`finite_time_blowup`. Its bound is used in `Localization` (`long_strip`) to make the integral of the
squared momentum residual of the approximate shear at most a prescribed `ρ > 0` by taking `ε` small
with `K` fixed. The rectangle `Seed.rect` and its area are also used in `Straight`
(`straight_energy`).

## Main definitions

* `Seed.residualSq`: the squared Euclidean norm `rx² + ry²` of the momentum residual at a label.
* `Seed.rect`: the rectangle `[-1, 1] × [-1/ε, 1/ε]` of labels.

## Main results

* `Seed.continuous_sq`: `residualSq` is continuous on `ℝ × ℝ` when `|b| ≤ K` and the third
  derivative of the cutoff is continuous.
* `Seed.rect_vol`: the rectangle has Lebesgue measure `4/ε`.
* `Seed.energy_bound`: under the same hypotheses and `|a|, |δ|, |l| ≤ K`, `residualSq` is integrable
  over `ℝ × ℝ` with integral at most `5200 ε K²⁴`.
-/

namespace BoussinesqWholePlane.Seed
open Set MeasureTheory Filter Topology
noncomputable section

variable (p : Seed)

/-- The squared momentum residual at the label `z = (s, y)`:
`residualSq b a δ l z = (rx b a δ l s y)² + (ry b a δ l s y)²`, where `rx`, `ry` are the residuals
of the normal and tangential momentum equations of the shear `p` (defined in `Error`) for amplitude
`b` of the shear, velocity `a` and acceleration `δ` of the amplitude, and amplitude `l` of the trial
pressure. All four parameters are arbitrary real numbers and `z` ranges over the label plane
`ℝ × ℝ`. -/
def residualSq (b a δ l : ℝ) (z : ℝ × ℝ) :=
  p.rx b a δ l z.1 z.2 ^ 2 + p.ry b a δ l z.1 z.2 ^ 2

/-- If the third derivative `p.dddg` of the cutoff is continuous and `|b| ≤ K`, then for all real
`a`, `δ`, `l` the squared residual `z ↦ residualSq b a δ l z` is continuous on `ℝ × ℝ`. (The
functions `F`, `f`, `g`, `g'`, `g''` are differentiable by the fields of `Seed`, hence continuous;
the bound on `b` gives the continuity of the shear components `S b`, `W b` and the lower bound
`1/2 ≤ D b` for the denominator.) -/
theorem continuous_sq (h3 : Continuous p.dddg) {b : ℝ} (hb : |b| ≤ p.K) (a δ l : ℝ) :
    Continuous (p.residualSq b a δ l) := by
  have w := p.continuousW hb
  have s := p.continuousS hb
  have f := continuous_iff_continuousAt.mpr fun x => (p.prof.deriv x).continuousAt
  have F := continuous_iff_continuousAt.mpr fun x => (p.prim x).continuousAt
  have g := continuous_iff_continuousAt.mpr fun x => (p.cut.deriv x).continuousAt
  have d := continuous_iff_continuousAt.mpr fun x => (p.cut2 x).continuousAt
  have e := continuous_iff_continuousAt.mpr fun x => (p.cut3 x).continuousAt
  have nz (z : ℝ × ℝ) : p.D b z.1 z.2 ≠ 0 := by linarith [p.D_lb hb z.1 z.2]
  have cd : Continuous (fun z : ℝ × ℝ => p.D b z.1 z.2) := by unfold D; fun_prop
  have cv : Continuous (fun z : ℝ × ℝ => p.v b a z.1 z.2) := by
    have cn : Continuous (fun z : ℝ × ℝ => a * p.f z.1 * p.g (p.W b z.1 z.2)) := by
      fun_prop
    exact cn.div cd nz
  have cw : Continuous (fun z : ℝ × ℝ => p.va b a δ z.1 z.2) := by
    have cn : Continuous (fun z : ℝ × ℝ =>
        δ * p.f z.1 * p.g (p.W b z.1 z.2) +
        2*a * p.f z.1 * p.dg (p.W b z.1 z.2) * p.v b a z.1 z.2 +
        b * p.f z.1 * p.ddg (p.W b z.1 z.2) * p.v b a z.1 z.2 ^ 2) := by
      fun_prop
    exact cn.div cd nz
  have cu : Continuous (fun z : ℝ × ℝ => p.ua b a δ z.1 z.2) := by
    unfold ua
    fun_prop
  unfold residualSq rx ry px pw
  fun_prop

/-- The closed rectangle `[-1, 1] × [-1/ε, 1/ε]` of labels `(s, y)`, where `ε = p.ε`. A label
outside it has `1 ≤ |s|` or `1 ≤ ε|y|`, so by `compact_error` the momentum residuals `rx`, `ry`
vanish there when `|b| ≤ K`. -/
def rect := Icc (-1:ℝ) 1 ×ˢ Icc (-p.ε⁻¹) p.ε⁻¹

/-- The rectangle `p.rect` is a measurable subset of `ℝ × ℝ`. -/
theorem rect_meas : MeasurableSet p.rect := measurableSet_Icc.prod measurableSet_Icc

/-- The rectangle `p.rect = [-1, 1] × [-1/ε, 1/ε]` has two-dimensional Lebesgue measure `4/ε`, as
a real number (`volume.real`); this uses `0 < ε`, a field of `Seed`. -/
theorem rect_vol : volume.real p.rect = 4/p.ε := by
  have e := p.eps
  rw [rect,measureReal_def, Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,
    Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by have := inv_pos.mpr e; linarith)]
  ring

/-- `L²` bound for the momentum residual. If the third derivative `p.dddg` of the cutoff is
continuous and `|b|`, `|a|`, `|δ|`, `|l|` are all at most `K`, then `residualSq b a δ l` is
integrable over `ℝ × ℝ` for Lebesgue measure and `∫ (rx² + ry²) ≤ 5200 ε K²⁴`. The constant comes
from the pointwise bounds `|rx| ≤ 30 ε K¹²` and `|ry| ≤ 20 ε K¹²` (`rx_bound`, `ry_bound`), which
give `rx² + ry² ≤ 1300 ε² K²⁴`, the vanishing of both residuals outside `p.rect` (`compact_error`)
and the area `4/ε` of `p.rect`. It is used in `long_strip`, where `ε ≤ ρ/(5200 K²⁴)` makes this
integral at most the tolerance `ρ`. -/
theorem energy_bound (h3 : Continuous p.dddg) {b a δ l : ℝ} (hb : |b| ≤ p.K)
    (ha : |a| ≤ p.K) (hd : |δ| ≤ p.K) (hl : |l| ≤ p.K) :
    Integrable (p.residualSq b a δ l) ∧
    (∫ z, p.residualSq b a δ l z) ≤ 5200 * p.ε * p.K ^ 24 := by
  let C := 1300 * p.ε^2 * p.K^24
  have hC : Integrable (p.rect.indicator (fun _ => C)) := by
    rw [integrable_indicator_iff p.rect_meas]
    exact integrableOn_const ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  have hn : ∀ᵐ z, 0 ≤ p.residualSq b a δ l z := Eventually.of_forall
    fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h : ∀ᵐ z, p.residualSq b a δ l z ≤ p.rect.indicator (fun _ => C) z := by
    apply Eventually.of_forall
    rintro ⟨s,y⟩
    by_cases t : (s,y) ∈ p.rect
    · rw [indicator_of_mem t]
      have x := p.rx_bound hb ha hd hl s y
      have y' := p.ry_bound hb ha hd hl s y
      have xx := pow_le_pow_left₀ (abs_nonneg _) x 2
      have yy := pow_le_pow_left₀ (abs_nonneg _) y' 2
      rw [sq_abs] at xx yy
      unfold residualSq C
      dsimp
      linarith
    · rw [indicator_of_notMem t]
      have out : 1 ≤ |s| ∨ 1 ≤ p.ε * |y| := by
        by_contra! hc
        apply t
        exact ⟨abs_le.mp hc.1.le,abs_le.mp (by
          rw [← one_div,le_div_iff₀ p.eps,mul_comm]
          exact hc.2.le)⟩
      obtain ⟨rx,ry⟩ := p.compact_error hb a δ l out
      simp [residualSq,rx,ry]
  refine ⟨hC.mono_nonneg (p.continuous_sq h3 hb a δ l).aestronglyMeasurable hn h,?_⟩
  apply (integral_mono_of_nonneg hn hC h).trans
  rw [integral_indicator_const C p.rect_meas, p.rect_vol,smul_eq_mul]
  unfold C
  have e := p.eps
  field_simp
  linarith

end
end BoussinesqWholePlane.Seed
