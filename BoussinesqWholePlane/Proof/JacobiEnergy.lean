/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Time

/-!
# Coercivity directly on smooth curves, including a one-sided potential

This module sets up the energy estimate behind the coercivity of the two-endpoint (Jacobi)
operator. A `Curve` is a twice differentiable curve `v` in a real Hilbert space on the time
interval `[0, T]` that vanishes at both endpoints, together with its velocity `w = v'` and its
acceleration `f = v''`. Integrating by parts and using the time Poincaré inequality
`6 ∫ ‖v‖² ≤ T² ∫ ‖v'‖²` of `BoussinesqWholePlane.Proof.Time`, the operator `v ↦ z - v''` is shown
to be coercive whenever the potential term `z` satisfies the one-sided bound
`-‖v‖² ≤ T² ⟪v, z⟫`: the pairing `∫ ⟪v, z - v''⟫` controls `sup ‖v‖²`.

## Main definitions

* `Curve`: a curve `v` with continuous first and second derivatives `w`, `f` on `[0, T]` and
  `v 0 = v T = 0`.

## Main results

* `Curve.parts`: integration by parts, `∫₀ᵀ ⟪v, v''⟫ + ∫₀ᵀ ‖v'‖² = 0`.
* `Curve.energy`: the pointwise energy bound `5 ‖v x‖² ≤ 6 T ∫₀ᵀ (⟪v, z⟫ - ⟪v, v''⟫)`.

This formalizes the integration by parts estimate `∫ (‖Y'‖² + ⟪Y, z⟫) ≥ (5/6) ∫ ‖Y'‖²` and the
resulting pointwise bound in Section 5.2, "Coercivity and surjectivity" (page 18), of the proof
companion; `Curve.energy` is applied in `Proof/JacobiPosition.lean`.
-/
namespace BoussinesqWholePlane.Endpoint
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {v w f z : ℝ → H} {T : ℝ}

/-- `Curve T v w f` packages a curve `v : ℝ → H` in a real Hilbert space `H` that is twice
differentiable on the closed time interval `[0, T]` and vanishes at both endpoints: `w` is its
velocity and `f` its acceleration there. The three functions are defined and continuous on all
of `ℝ`, but the derivative relations are only required at times in `[0, T]`. -/
structure Curve (T : ℝ) (v w f : ℝ → H) : Prop where
  /-- The position `v` is continuous on all of `ℝ`. -/
  cv : Continuous v
  /-- The velocity `w` is continuous on all of `ℝ`. -/
  cw : Continuous w
  /-- The acceleration `f` is continuous on all of `ℝ`. -/
  cf : Continuous f
  /-- At every time `t ∈ [0, T]` the position `v` has (two-sided) derivative `w t`. -/
  dv : ∀ t ∈ Icc 0 T, HasDerivAt v (w t) t
  /-- At every time `t ∈ [0, T]` the velocity `w` has (two-sided) derivative `f t`. -/
  dw : ∀ t ∈ Icc 0 T, HasDerivAt w (f t) t
  /-- The curve vanishes at the initial time: `v 0 = 0`. -/
  left : v 0 = 0
  /-- The curve vanishes at the final time: `v T = 0`. -/
  right : v T = 0

omit [CompleteSpace H] in
/-- Integration by parts for a curve vanishing at both endpoints: if `a : Curve T v w f` and
`0 < T`, then `∫₀ᵀ ⟪v t, f t⟫ dt + ∫₀ᵀ ‖w t‖² dt = 0`, i.e. `-∫ ⟪v, v''⟫ = ∫ ‖v'‖²`. The boundary
term `⟪v, w⟫` vanishes because `v 0 = v T = 0`. Completeness of `H` is not needed. -/
lemma Curve.parts (a : Curve T v w f) (ht : 0 < T) :
    (∫ t in (0:ℝ)..T, ⟪v t,f t⟫) + (∫ t in (0:ℝ)..T, ‖w t‖^2) = 0 := by
  have e (t) (m : t ∈ uIcc 0 T) :
      HasDerivAt (fun t => ⟪v t,w t⟫) (⟪v t,f t⟫+‖w t‖^2) t := by
    rw [uIcc_of_le ht.le] at m
    rw [←real_inner_self_eq_norm_sq]
    exact (a.dv _ m).inner ℝ (a.dw _ m)
  have b := (a.cv.inner a.cf (𝕜:=ℝ)).intervalIntegrable 0 T (μ:=volume)
  have c : IntervalIntegrable (fun t => ‖w t‖^2) volume 0 T :=
    (a.cw.norm.pow 2).intervalIntegrable _ _
  have g := intervalIntegral.integral_eq_sub_of_hasDerivAt e (b.add c)
  rw [intervalIntegral.integral_add b c, a.left, a.right,inner_zero_left,inner_zero_left,
    sub_zero] at g
  exact g

/-- Coercivity with a one-sided potential. Let `a : Curve T v w f` in a real Hilbert space with
`0 < T`, and let `z : ℝ → H` be continuous with `-‖v t‖² ≤ T² ⟪v t, z t⟫` for all `t ∈ [0, T]`.
Then for every `x ∈ [0, T]`,
`5 ‖v x‖² ≤ 6 T ∫₀ᵀ (⟪v t, z t⟫ - ⟪v t, f t⟫) dt`.
The proof combines `Curve.parts`, the Poincaré inequality `time_poincare` (which absorbs the
negative part of the potential, leaving `5 ∫ ‖w‖² ≤ 6 ∫ ⟪v, z - f⟫`) and the Cauchy-Schwarz bound
`‖v x‖² ≤ x ∫₀ˣ ‖w‖²` of `kinetic_interval`. It is applied in `Data.power` (to the transported
curve `t ↦ F t (v t)`, with `z = C t (v t)`) and in `Data.blend_power` (to `v` itself, with
`z = 0`), which together bound a curve by its pairing with the blended Jacobi operator. -/
lemma Curve.energy (a : Curve T v w f) (ht : 0 < T) (cz : Continuous z)
    (curv : ∀ t ∈ Icc 0 T, -(‖v t‖^2) ≤ T^2*⟪v t,z t⟫)
    (x : ℝ) (hx : x ∈ Icc 0 T) :
    5*‖v x‖^2 ≤ 6*T*∫ t in (0:ℝ)..T, (⟪v t,z t⟫-⟪v t,f t⟫) := by
  have y := time_poincare ht a.cw a.cv a.dv a.left a.right
  have cy := a.cv.inner cz (𝕜:=ℝ)
  have c := intervalIntegral.integral_mono_on (μ:=volume) ht.le
    ((a.cv.norm.pow 2).neg.intervalIntegrable _ _)
    ((continuous_const.mul cy).intervalIntegrable _ _) curv
  simp only [Pi.neg_apply,Pi.pow_apply,Pi.mul_apply] at c
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at c
  have e :
      5*(∫ t in (0:ℝ)..T, ‖w t‖^2) ≤
      6*(∫ t in (0:ℝ)..T, (⟪v t,z t⟫-⟪v t,f t⟫)) := by
    rw [intervalIntegral.integral_sub (cy.intervalIntegrable _ _)
      ((a.cv.inner a.cf (𝕜:=ℝ)).intervalIntegrable _ _)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    linarith only [y,c,congrArg (fun r : ℝ => T^2 * r) (a.parts ht)]
  have p := kinetic_interval hx.1 a.cw (Y:=v)
    (fun t h => a.dv t ⟨h.1,h.2.trans hx.2⟩)
  rw [a.left, sub_zero,sub_zero] at p
  have r : 0 ≤ ∫ t in x..T, ‖w t‖^2 :=
    intervalIntegral.integral_nonneg hx.2 fun _ _ => sq_nonneg _
  have k : 0 ≤ ∫ t in (0:ℝ)..x, ‖w t‖^2 :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ => sq_nonneg _
  rw [← intervalIntegral.integral_add_adjacent_intervals (f:=fun t => ‖w t‖^2)
    ((a.cw.norm.pow 2).intervalIntegrable 0 x) ((a.cw.norm.pow 2).intervalIntegrable x T)] at e
  linarith only [mul_le_mul_of_nonneg_left e ht.le,p,mul_nonneg ht.le r,
    mul_le_mul_of_nonneg_right hx.2 k]

end
end BoussinesqWholePlane.Endpoint
