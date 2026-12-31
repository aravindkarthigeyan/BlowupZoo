/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiData

/-! # Sup-norm bound on the position for the Jacobi operator

Throughout, `V` and `E` are real Hilbert spaces and `d : Data V E T K` is the coefficient data of
`JacobiData`: operator paths `F, G, H, C : ℝ → V →L[ℝ] E`, continuous in time, with `G = F'` and
`H = G'` on `[0,T]`, all of operator norm at most `K` on `[0,T]`, and for `t ∈ [0,T]`, `u : V`
the lower bound `‖u‖ ≤ K ‖F t u‖` and the curvature inequality `-‖F t u‖² ≤ T² ⟪F t u, C t u⟫`;
moreover `0 < T ≤ K`, `1 ≤ K` and `1 ≤ K T`. Further `a : Curve T v w f` is a curve `v : ℝ → V`
with `v, w, f` continuous, `v' = w` and `w' = f` on `[0,T]`, and `v 0 = v T = 0`. The Jacobi
operator along the curve is
`d.value t (v t) (w t) (f t) = (F t)† ((F v)'' t) - (C t)† (F t (v t))` (`†` the Hilbert adjoint,
`(F v)'' = H v + 2 G w + F f`), and `d.blend s t (v t) (w t) (f t) = (1-s) • f t + s • value` is
its convex combination with the plain second derivative `f = v''`.

This module shows that the position `v` is controlled in sup norm by the blended operator:
if `s ∈ [0,1]`, `0 ≤ B` and `‖d.blend s t (v t) (w t) (f t)‖ ≤ B` on `[0,T]` then
`‖v t‖ ≤ 2 K⁴ B` on `[0,T]`. This is the bound `sup ‖v‖ ≤ 2 K⁴ B` of the companion's
subsection "Coercivity and surjectivity" (PDF page 18), the first of the a priori estimates for
the projected Jacobi equation; it is used in `JacobiEstimate` and `JacobiStrong`.

## Main results

* `Data.power`: `5‖v x‖² ≤ 6 T K² ∫₀ᵀ -⟪v, value⟫` for `x ∈ [0,T]`.
* `Data.blend_power`: the same inequality for every `d.blend s`, `s ∈ [0,1]`.
* `Data.position`: the sup-norm bound `‖v t‖ ≤ 2 K⁴ B` on `[0,T]`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
variable {T K s B : ℝ} {v w f : ℝ → V}

namespace Data
variable (d : Data V E T K)

/-- Energy inequality for the Jacobi operator `d.value`: if `a : Curve T v w f` (so `v' = w`,
`w' = f` on `[0,T]` and `v 0 = v T = 0`), then for every `x ∈ [0,T]`
`5‖v x‖² ≤ 6 T K² ∫₀ᵀ -⟪v t, d.value t (v t) (w t) (f t)⟫ dt`. It is `Curve.energy` applied to
the transported curve `t ↦ F t (v t)` with `z = C t (v t)`, using the curvature hypothesis and
the lower bound `‖u‖ ≤ K‖F t u‖` of `d`. -/
lemma power (a : Curve T v w f) (x : ℝ) (hx : x ∈ Icc 0 T) :
    5*‖v x‖^2 ≤ 6*T*K^2 * ∫ t in (0:ℝ)..T, -⟪v t,d.value t (v t) (w t) (f t)⟫ := by
  simp_rw [d.value_pair]
  have e := (d.transformed a).energy d.time (d.cC.clm_apply a.cv)
    (fun t ht => d.curvature t ht (v t)) x hx
  have h := pow_le_pow_left₀ (norm_nonneg _) (d.lower x hx (v x)) 2
  linarith only [h,mul_le_mul_of_nonneg_left e (sq_nonneg K)]

/-- The energy inequality of `Data.power` holds uniformly along the homotopy
`d.blend s = (1-s) • f + s • d.value`: for `a : Curve T v w f`, `s ∈ [0,1]` and `x ∈ [0,T]`,
`5‖v x‖² ≤ 6 T K² ∫₀ᵀ -⟪v t, d.blend s t (v t) (w t) (f t)⟫ dt`. The endpoint `s = 0` is the
Poincaré-type bound `5‖v x‖² ≤ 6 T ∫₀ᵀ -⟪v, v''⟫` weakened by `1 ≤ K²`. -/
lemma blend_power (a : Curve T v w f) (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ Icc 0 T) :
    5*‖v x‖^2 ≤ 6*T*K^2 * ∫ t in (0:ℝ)..T, -⟪v t,d.blend s t (v t) (w t) (f t)⟫ := by
  have e := a.energy d.time (z:=fun _ => 0) continuous_const
    (fun t _ => by rw [inner_zero_right,mul_zero]; exact neg_nonpos.mpr (sq_nonneg _)) x hx
  simp only [inner_zero_right,zero_sub] at e
  have p := d.power a x hx
  let g := fun t => -⟪v t,f t⟫
  let b := fun t => -⟪v t,d.value t (v t) (w t) (f t)⟫
  have g1 : Continuous g := (a.cv.inner a.cf (𝕜:=ℝ)).neg
  have b1 : Continuous b := (a.cv.inner (d.value_cont a) (𝕜:=ℝ)).neg
  have r (t) : -⟪v t,d.blend s t (v t) (w t) (f t)⟫ = (1-s)*g t + s*b t := by
    rw [blend,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold g b; ring
  simp_rw [r]
  rw [intervalIntegral.integral_add
    (f:=fun t => (1-s)*g t) (g:=fun t => s*b t)
    ((continuous_const.mul g1).intervalIntegrable _ _)
    ((continuous_const.mul b1).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have u : 5*‖v x‖^2 ≤ 6*T*K^2 * ∫ t in (0:ℝ)..T, g t := by
    have t := mul_le_mul_of_nonneg_left e (sq_nonneg K)
    have o : 1 ≤ K^2 := one_le_pow₀ d.one
    unfold g
    linarith only [t,mul_le_mul_of_nonneg_right o (sq_nonneg ‖v x‖)]
  change 5*‖v x‖^2 ≤ 6*T*K^2 * ∫ t in (0:ℝ)..T, b t at p
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left p hs.1]

/-- Sup-norm bound on the position by the blended Jacobi operator: let `a : Curve T v w f`
(so `v' = w`, `w' = f` on `[0,T]` and `v 0 = v T = 0`), `s ∈ [0,1]` and `0 ≤ B`. If
`‖d.blend s t (v t) (w t) (f t)‖ ≤ B` for all `t ∈ [0,T]`, then `‖v t‖ ≤ 2 K⁴ B` for all
`t ∈ [0,T]`. Proved by applying `Data.blend_power` at a maximum point of `‖v‖`, Cauchy-Schwarz
and `T ≤ K`. -/
theorem position (a : Curve T v w f) (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ B)
    (g : ∀ t ∈ Icc 0 T, ‖d.blend s t (v t) (w t) (f t)‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ 2*K^4*B := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr d.time.le) a.cv.norm.continuousOn
  apply le_trans (h ht)
  let q := fun u => -⟪v u,d.blend s u (v u) (w u) (f u)⟫
  have c : Continuous q := (a.cv.inner (d.blend_cont s a) (𝕜:=ℝ)).neg
  have e : (∫ u in (0:ℝ)..T, q u) ≤ ∫ _ in (0:ℝ)..T, ‖v x‖*B := by
    apply intervalIntegral.integral_mono_on d.time.le (c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro u hu
    exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h hu) (g _ hu) (norm_nonneg _) (norm_nonneg _)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  have tp := d.time
  have u := (d.blend_power a hs x hx).trans (mul_le_mul_of_nonneg_left e (by positivity))
  have y := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ tp.le d.span 2) (by positivity : 0 ≤ 6*K^2*‖v x‖*B)
  by_cases z : ‖v x‖ = 0
  · change ‖v x‖ ≤ _
    rw [z]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  change ‖v x‖ * ‖v x‖ ≤ _
  linarith only [u,y, sq_nonneg ‖v x‖]

end Data
end
end BoussinesqWholePlane.Endpoint
