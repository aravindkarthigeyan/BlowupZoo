/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# One-dimensional oscillation bound on `[-1, 1]`

Elementary measure-theoretic tools for the local Poincaré inequality on the square `[-1, 1]²`
proved in `Proof/Poincare.lean`: a Cauchy-Schwarz inequality for real integrals, the Lebesgue
measure `σ` on the interval `I = [-1, 1]`, and the bound `(u y - u x)² ≤ 2 ∫_I (u')²` on the
oscillation over `I` of a function `u : ℝ → ℝ` that is differentiable on all of `ℝ` with
continuous derivative `u'`. The Cauchy-Schwarz inequality `sq_integral_mul` is also used
directly in `Proof/Dual.lean` and `Proof/Time.lean`.

## Main definitions

* `I`: the interval `[-1, 1]`.
* `σ`: Lebesgue measure restricted to `I`, of total mass `2`.

## Main results

* `sq_integral_mul`: Cauchy-Schwarz, `(∫ f g)² ≤ (∫ f²) (∫ g²)`, for real functions on an
  arbitrary measure space.
* `span`: for `u` with derivative `v` at every real point, `v` continuous, and `x, y ∈ I`,
  `(u y - u x)² ≤ 2 ∫_I v²`.
-/
namespace BoussinesqWholePlane
open Set MeasureTheory Filter
noncomputable section

/-- Cauchy-Schwarz inequality for real integrals: for real functions `f`, `g` on a measure space
`(Z, μ)` such that `f²`, `f g` and `g²` are all `μ`-integrable,
`(∫ f g dμ)² ≤ (∫ f² dμ) (∫ g² dμ)`. Proved from the nonnegativity of the quadratic
`t ↦ ∫ (f t + g)² dμ` via its discriminant. -/
theorem sq_integral_mul {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g : Z → ℝ}
    (h₁ : Integrable (fun z => f z^2) μ) (h₂ : Integrable (fun z => f z*g z) μ)
    (h₃ : Integrable (fun z => g z^2) μ) :
    (∫ z, f z*g z ∂μ)^2 ≤ (∫ z, f z^2 ∂μ) * (∫ z, g z^2 ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ z, f z^2 ∂μ)*(t*t) +
      (2*(∫ z, f z*g z ∂μ))*t + (∫ z, g z^2 ∂μ) := by
    have h12 : Integrable (fun z => f z ^ 2 * (t*t) + 2 * (f z*g z) * t) μ :=
      (h₁.mul_const _).add ((h₂.const_mul _).mul_const _)
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (h₁.mul_const _) ((h₂.const_mul _).mul_const _),
      ← integral_add h12 h₃]
    exact integral_nonneg (fun z => by
      simp only [Pi.zero_apply]; nlinarith [sq_nonneg (f z*t + g z)])
  have d := discrim_le_zero h
  unfold discrim at d
  linarith

/-- The closed interval `[-1, 1] ⊆ ℝ`; the square `Q = I ×ˢ I` of `Proof/Poincare.lean` is
built from it. -/
def I := Icc (-1:ℝ) 1
/-- Lebesgue measure on `ℝ` restricted to `I = [-1, 1]`; it is not normalised, its total mass
is `2` (`total_real`). -/
def σ : Measure ℝ := volume.restrict I

/-- The measure `σ` (Lebesgue measure on `[-1, 1]`) is finite. -/
instance : IsFiniteMeasure σ := by
  unfold σ I
  exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne

/-- `σ`-almost every real number lies in `I = [-1, 1]`. -/
theorem σ_mem : ∀ᵐ x ∂σ, x ∈ I := ae_restrict_mem measurableSet_Icc
/-- The total mass of `σ`, as a real number, is `2` (the length of `[-1, 1]`). This is
`MeasureTheory.measureReal_restrict_apply_univ` specialized to `I`, evaluated with
`Real.volume_real_Icc_of_le`. -/
theorem total_real : σ.real univ = 2 := by
  rw [σ,I,measureReal_def,Measure.restrict_apply_univ,← measureReal_def,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

/-- The `σ`-integral of a real constant `a` is `2 a`, i.e. `∫_{[-1,1]} a dt = 2 a`. -/
theorem integral_sigma_const (a : ℝ) : (∫ _ : ℝ, a ∂σ) = 2*a := by
  rw [integral_const,total_real,smul_eq_mul]

/-- Ordered case of `span`: if `u : ℝ → ℝ` has derivative `v t` at every real `t`, `v` is
continuous, and `x ≤ y` are two points of `I = [-1, 1]`, then
`(u y - u x)² ≤ 2 ∫_{[-1,1]} v(t)² dt`. Proved by the fundamental theorem of calculus and
Cauchy-Schwarz on `[x, y]`, using `y - x ≤ 2`. -/
theorem span_le {u v : ℝ → ℝ} (h : ∀ t, HasDerivAt u (v t) t) (c : Continuous v)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hle : x ≤ y) :
    (u y-u x)^2 ≤ 2 * ∫ t, v t^2 ∂σ := by
  have hsub : Icc x y ⊆ I := Icc_subset_Icc hx.1 hy.2
  have eq : (∫ t in Icc x y, v t) = u y-u x := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)
  have cs := sq_integral_mul (μ:=volume.restrict (Icc x y)) (f:=fun _ => 1) (g:=v)
    (continuous_const.integrableOn_Icc)
    ((continuous_const.mul c).integrableOn_Icc) ((c.pow 2).integrableOn_Icc)
  simp only [one_mul,one_pow,eq] at cs
  rw [setIntegral_const, Real.volume_real_Icc_of_le hle,smul_eq_mul,mul_one] at cs
  apply cs.trans
  have up : y-x ≤ 2 := by linarith [hx.1,hy.2]
  apply mul_le_mul up _ (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  exact setIntegral_mono_set ((c.pow 2).integrableOn_Icc)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @hsub _)

/-- Oscillation bound on `[-1, 1]`: if `u : ℝ → ℝ` has derivative `v t` at every real `t` and
`v` is continuous, then for any two points `x`, `y` of `I = [-1, 1]` (in either order)
`(u y - u x)² ≤ 2 ∫_{[-1,1]} v(t)² dt`. It is applied along horizontal and vertical segments
of the square in the Poincaré inequality of `Proof/Poincare.lean`. -/
theorem span {u v : ℝ → ℝ} (h : ∀ t, HasDerivAt u (v t) t) (c : Continuous v)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (u y-u x)^2 ≤ 2 * ∫ t, v t^2 ∂σ := by
  rcases le_total x y with hxy | hyx
  · exact span_le h c hx hy hxy
  · rw [sub_sq_comm]; exact span_le h c hy hx hyx

end
end BoussinesqWholePlane
