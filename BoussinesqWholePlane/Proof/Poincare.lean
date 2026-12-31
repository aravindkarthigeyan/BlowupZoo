/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Span

/-! # A Poincaré inequality for the gradient on a box

On the square `Q = [-1,1]²`, with `σ` Lebesgue measure restricted to `I = [-1,1]` (both from
`Proof.Span`), this module proves the Poincaré inequality with an explicit constant: a
function `u` with continuous partial derivatives `v = ∂ₓu`, `w = ∂ᵧu` satisfies
`∫_Q (u - c)² ≤ 8 ∫_Q (v² + w²)` for a suitable constant `c`. The constant `c` is a point
value of `u`, not its mean. The proof joins `(x,y)` to `(t,0)` by a horizontal and then a
vertical segment, where the vertical line `x = t` is chosen so that the integral of `w²` over
it is at most the average over the square, and applies the one-dimensional bound `span` on
each segment. The inequality is consumed by `dual_box` in `Proof.Dual`.

## Main definitions

* `Q`: the square `[-1,1] × [-1,1]`.
* `Gradient u v w`: `u` is continuous with continuous partial derivatives `v` and `w`.

## Main results

* `box_eq`: `σ.prod σ` is Lebesgue measure restricted to `Q`.
* `choose_line`: some vertical line carries at most the average of a continuous function.
* `poincare`: the Poincaré inequality on `Q` with constant `8`.
-/

namespace BoussinesqWholePlane
open Set MeasureTheory Filter
noncomputable section

/-- The closed square `Q = I × I = [-1,1] × [-1,1]` in `ℝ × ℝ`, of area `4`. -/
def Q := I ×ˢ I

/-- The product measure `σ.prod σ`, where `σ` is Lebesgue measure on `ℝ` restricted to
`I = [-1,1]`, equals two-dimensional Lebesgue measure restricted to the square `Q`. This is
`MeasureTheory.Measure.prod_restrict` specialized to `volume` on `ℝ` and `s = t = I`. -/
theorem box_eq : σ.prod σ = volume.restrict Q := by
  rw [Measure.volume_eq_prod,σ,Measure.prod_restrict,Q]

/-- A continuous function `f : ℝ × ℝ → ℝ` is integrable over the square `Q`, that is, with
respect to `σ.prod σ`. This is `ContinuousOn.integrableOn_compact` specialized to the compact
set `Q`, after rewriting with `box_eq`. -/
theorem box_int {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (σ.prod σ) := by
  rw [box_eq]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- For continuous `f : ℝ × ℝ → ℝ` there is `t ∈ [-1,1]` such that the integral of `f` over
the vertical segment `{t} × [-1,1]` is at most the average of the segment integrals:
`2 ∫_{-1}^{1} f(t,y) dy ≤ ∫_Q f`. No sign condition on `f` is needed. This is
`MeasureTheory.exists_le_setAverage` specialized to `x ↦ ∫ y, f (x,y) ∂σ` on `I`, combined
with Fubini's theorem `MeasureTheory.integral_prod`. -/
theorem choose_line {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃ t ∈ I, 2 * (∫ y, f (t,y) ∂σ) ≤ ∫ z, f z ∂σ.prod σ := by
  have b := box_int hf
  have n : volume I ≠ 0 := by rw [I,Real.volume_Icc]; norm_num
  obtain ⟨t,ht,k⟩ := exists_le_setAverage n isCompact_Icc.measure_lt_top.ne b.integral_prod_left
  rw [setAverage_eq,I,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul] at k
  rw [integral_prod f b]
  refine ⟨t,ht,?_⟩
  change (∫ y, f (t,y) ∂σ) ≤ (1-(-1:ℝ))⁻¹ * ∫ x, ∫ y, f (x,y) ∂σ ∂σ at k
  linarith

/-- `Gradient u v w` states that `u : ℝ × ℝ → ℝ` is continuous on the whole plane and has
continuous partial derivatives `v = ∂u/∂x` and `w = ∂u/∂y` at every point, where `(x,y)` are
the two coordinates of `ℝ × ℝ`. Only partial (not Fréchet) differentiability is recorded. -/
structure Gradient (u v w : ℝ × ℝ → ℝ) : Prop where
  /-- The function `u` is continuous on `ℝ × ℝ`. -/
  base : Continuous u
  /-- The candidate `x`-derivative `v` is continuous on `ℝ × ℝ`. -/
  first : Continuous v
  /-- The candidate `y`-derivative `w` is continuous on `ℝ × ℝ`. -/
  second : Continuous w
  /-- For all real `x`, `y`, the function `t ↦ u (t,y)` has derivative `v (x,y)` at `t = x`. -/
  dx : ∀ x y, HasDerivAt (fun t => u (t,y)) (v (x,y)) x
  /-- For all real `x`, `y`, the function `t ↦ u (x,t)` has derivative `w (x,y)` at `t = y`. -/
  dy : ∀ x y, HasDerivAt (fun t => u (x,t)) (w (x,y)) y

/-- Poincaré inequality on the square `Q = [-1,1]²`: if `u` is continuous with continuous
partial derivatives `v = ∂ₓu` and `w = ∂ᵧu` (`Gradient u v w`), then there is a real constant
`c` with `∫_Q (u - c)² ≤ 8 (∫_Q v² + ∫_Q w²)`. The proof takes `c = u (t,0)` for the line
`x = t` given by `choose_line` applied to `w²`. This is the input to the duality estimate
`dual_box`. -/
theorem poincare {u v w : ℝ × ℝ → ℝ} (g : Gradient u v w) :
    ∃ c, (∫ z, (u z - c)^2 ∂σ.prod σ) ≤
      8*((∫ z, v z^2 ∂σ.prod σ) + ∫ z, w z^2 ∂σ.prod σ) := by
  let V (y : ℝ) := ∫ x, v (x,y)^2 ∂σ
  let W (x : ℝ) := ∫ y, w (x,y)^2 ∂σ
  obtain ⟨t,ht,k⟩ := choose_line (f:=fun z => w z ^ 2) (g.second.pow 2)
  change 2 * W t ≤ _ at k
  let f (z : ℝ × ℝ) := 4 * (V z.2 + W t)
  have b := box_int (f:=fun z => v z ^ 2) (g.first.pow 2)
  have e : Integrable V σ := b.integral_prod_right
  have h : Integrable f (σ.prod σ) := ((e.comp_snd σ).add (integrable_const _)).const_mul _
  have upper : (∫ z, f z ∂σ.prod σ) ≤
      8*((∫ z, v z^2 ∂σ.prod σ) + ∫ z, w z^2 ∂σ.prod σ) := by
    rw [integral_prod_symm f h,integral_prod_symm _ b]
    change (∫ y, ∫ _ : ℝ, 4 * (V y + W t) ∂σ ∂σ) ≤
      8*((∫ y, V y ∂σ) + ∫ z, w z^2 ∂σ.prod σ)
    simp only [integral_sigma_const,integral_const_mul,integral_add e (integrable_const _)]
    linarith
  refine ⟨u (t,0),le_trans ?_ upper⟩
  apply integral_mono_ae (box_int ((g.base.sub continuous_const).pow 2)) h
  have mem : ∀ᵐ z ∂σ.prod σ, z ∈ Q := by
    rw [box_eq]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [mem] with z hz
  obtain ⟨x,y⟩ := z
  have a : (u (x,y)-u (t,y))^2 ≤ 2*V y :=
    span (fun s => g.dx s y) (g.first.comp (continuous_id.prodMk continuous_const)) ht hz.1
  have d : (u (t,y)-u (t,0))^2 ≤ 2*W t :=
    span (g.dy t) (g.second.comp (continuous_const.prodMk continuous_id))
      (show (0:ℝ) ∈ I by norm_num [I]) hz.2
  change (u (x,y) - u (t,0))^2 ≤ 4*(V y + W t)
  nlinarith [sq_nonneg (u (x,y)+u (t,0)-2*u (t,y))]

end
end BoussinesqWholePlane
