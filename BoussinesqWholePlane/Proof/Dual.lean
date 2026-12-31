/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Poincare

/-! # A homogeneous negative-Sobolev (duality) estimate on the unit box

Throughout, `I = [-1, 1]`, `σ` is Lebesgue measure restricted to `I`, `Q = I × I` and
`σ.prod σ` is Lebesgue measure restricted to `Q` (`box_eq`). `Gradient u v w` says that
`u, v, w : ℝ × ℝ → ℝ` are continuous with `∂ₓu = v` and `∂ᵧu = w` everywhere.

This module turns the Poincaré inequality `poincare` on `Q` into a dual (`Ḣ⁻¹`-type) bound:
a continuous density `r` of mean zero on `Q` pairs with any such `u` with
`(∫_Q r u)² ≤ 8 (∫_Q r²) (∫_Q |∇u|²)`. The constant `8` is absolute; it does not involve any
norm of `u` itself, only of its gradient. It also shows that the curl `∂ₓq - ∂ᵧp` of a vector
field `(p, q)` with `p = 0` on the lines `y = ±1` and `q = 0` on the lines `x = ±1` (so the
tangential component vanishes on `∂Q`) has mean zero on `Q`. In `Proof/Projection.lean`,
`curl_mean` supplies the mean-zero hypothesis of `dual_box` in `compact_curl_projection` and
the vanishing boundary term in the integration by parts `CurlData.pairing`.

## Main results

* `dual_box`: the dual estimate with all integrals over `Q`.
* `low_frequency`: the same estimate with whole-plane integrals, for `r` vanishing outside `Q`
  and `|∇u|²` integrable on the plane.
* `line_ends`: a continuous derivative of a function vanishing at `±1` has integral zero on `I`.
* `curl_mean`: `∫_Q (a - b) = 0` when `a = ∂ₓq` and `b = ∂ᵧp` are continuous, `q = 0` on the
  vertical lines `x = ±1` and `p = 0` on the horizontal lines `y = ±1`.
-/
namespace BoussinesqWholePlane
open Set MeasureTheory Filter
noncomputable section

/-- Dual Poincaré estimate on the box `Q = [-1,1]²`. Let `u` be continuous with continuous
partial derivatives `v = ∂ₓu`, `w = ∂ᵧu` on the plane (`Gradient u v w`), and let `r` be
continuous with `∫_Q r = 0`. Then `(∫_Q r u)² ≤ (∫_Q r²) · 8 (∫_Q v² + ∫_Q w²)`. Proved by
subtracting from `u` the constant given by `poincare` and applying Cauchy-Schwarz; used in
`compact_curl_projection` with `r` the curl of a compactly supported field. -/
theorem dual_box {u v w r : ℝ × ℝ → ℝ} (g : Gradient u v w)
    (hr : Continuous r) (hz : (∫ z, r z ∂σ.prod σ) = 0) :
    (∫ z, r z * u z ∂σ.prod σ)^2 ≤ (∫ z, r z^2 ∂σ.prod σ) *
      (8*((∫ z, v z^2 ∂σ.prod σ) + ∫ z, w z^2 ∂σ.prod σ)) := by
  obtain ⟨c,h⟩ := poincare g
  have eq : (∫ z, r z * u z ∂σ.prod σ) = ∫ z, r z * (u z - c) ∂σ.prod σ := by
    simp_rw [mul_sub]
    rw [integral_sub (f:=fun z => r z*u z) (g:=fun z => r z*c) (box_int (hr.mul g.base))
        (box_int (hr.mul continuous_const)),
      integral_mul_const,hz,zero_mul,sub_zero]
  rw [eq]
  apply (sq_integral_mul (f:=r) (g:=fun z => u z-c) (box_int (hr.pow 2))
    (box_int (hr.mul (g.base.sub continuous_const)))
    (box_int ((g.base.sub continuous_const).pow 2))).trans
  exact mul_le_mul_of_nonneg_left h (integral_nonneg fun _ => sq_nonneg _)

/-- Whole-plane form of `dual_box`. Let `u` be continuous with continuous partial derivatives
`v = ∂ₓu`, `w = ∂ᵧu` (`Gradient u v w`), let `r` be continuous, vanish outside `Q = [-1,1]²`
and have `∫ r = 0` over `ℝ²`, and let `v²`, `w²` be integrable on `ℝ²`. Then, with all
integrals over `ℝ²`, `(∫ r u)² ≤ (∫ r²) · 8 (∫ v² + ∫ w²)`. -/
theorem low_frequency {u v w r : ℝ × ℝ → ℝ} (g : Gradient u v w)
    (hr : Continuous r) (hs : ∀ z ∉ Q, r z = 0) (hz : (∫ z, r z) = 0)
    (hv : Integrable (fun z => v z^2)) (hw : Integrable (fun z => w z^2)) :
    (∫ z, r z*u z)^2 ≤ (∫ z, r z^2) * (8*((∫ z, v z^2) + ∫ z, w z^2)) := by
  have b := dual_box g hr (by
    rw [box_eq,setIntegral_eq_integral_of_forall_compl_eq_zero hs,hz])
  rw [box_eq, setIntegral_eq_integral_of_forall_compl_eq_zero
      (f:=fun z => r z * u z) (by intro z h; rw [hs z h,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (f:=fun z => r z ^ 2) (by intro z h; simp [hs z h])] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (setIntegral_le_integral hv (Eventually.of_forall fun _ => sq_nonneg _))
    (setIntegral_le_integral hw (Eventually.of_forall fun _ => sq_nonneg _))

/-- If `f : ℝ → ℝ` has derivative `g` at every point, `g` is continuous and
`f (-1) = f 1 = 0`, then `∫_{[-1,1]} g = 0` (fundamental theorem of calculus; the integral is
against `σ`, Lebesgue measure restricted to `[-1,1]`). This is
`intervalIntegral.integral_eq_sub_of_hasDerivAt` specialized to the interval `[-1,1]`, with
the interval integral rewritten as an integral against `σ`. -/
theorem line_ends {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (a : f (-1) = 0) (b : f 1 = 0) : (∫ x, g x ∂σ) = 0 := by
  have t := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=-1) (b:=1)
    (fun x _ => h x) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),setIntegral_congr_set Ioc_ae_eq_Icc,
    a,b,sub_zero] at t
  exact t

/-- The curl of a field with vanishing tangential boundary values has mean zero on the box.
Let `a, b` be continuous with `a = ∂ₓq` and `b = ∂ᵧp` at every point of the plane, and
suppose `p (x, ±1) = 0` for all `x` and `q (±1, y) = 0` for all `y`. Then
`∫_Q (a - b) = 0` on `Q = [-1,1]²`. No continuity of `p`, `q` is assumed beyond what the
derivative hypotheses give. -/
theorem curl_mean {p q a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (dx : ∀ x y, HasDerivAt (fun t => q (t,y)) (a (x,y)) x)
    (dy : ∀ x y, HasDerivAt (fun t => p (x,t)) (b (x,y)) y)
    (px : ∀ x, p (x,-1) = 0 ∧ p (x,1) = 0) (qy : ∀ y, q (-1,y) = 0 ∧ q (1,y) = 0) :
    (∫ z, a z-b z ∂σ.prod σ) = 0 := by
  have hx (y : ℝ) : (∫ x, a (x,y) ∂σ) = 0 := line_ends (fun x => dx x y)
    (ha.comp (continuous_id.prodMk continuous_const)) (qy y).1 (qy y).2
  have hy (x : ℝ) : (∫ y, b (x,y) ∂σ) = 0 := line_ends (dy x)
    (hb.comp (continuous_const.prodMk continuous_id)) (px x).1 (px x).2
  rw [integral_sub (box_int ha) (box_int hb),integral_prod_symm _ (box_int ha),
    integral_prod _ (box_int hb)]
  simp [hx,hy]

end
end BoussinesqWholePlane
