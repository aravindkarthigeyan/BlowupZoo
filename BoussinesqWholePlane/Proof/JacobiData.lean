/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiEnergy

/-!
# Data for the projected Jacobi equation and continuity of its coefficients

This module sets up the abstract Hilbert-space form of the projected Jacobi equation
`F*(F v)'' - C* F v = q`, `v(0) = v(T) = 0`, where `F(t), C(t) : V → E` are time-dependent
bounded operators between real Hilbert spaces and `F*`, `C*` are the adjoints at the given
time. Expanding `(F v)'' = F'' v + 2 F' v' + F v''`, the left side becomes a pointwise
expression in the position `x = v(t)`, velocity `y = v'(t)` and acceleration `z = v''(t)`.
The module packages the hypotheses on the coefficients, defines this pointwise expression and
its affine combination with the identity on accelerations, and proves that both are continuous
in time along a curve (used in `JacobiPosition` to integrate pairings with the curve).

It formalizes the set-up of the companion's subsection "The Hilbert-space estimate" (theorem
"Projected Jacobi equation", PDF page 17), with `T` in place of the companion's `S`. The
estimates themselves are in `JacobiPosition`, `JacobiMass`, `JacobiEstimate`, `JacobiOperator`
and `JacobiStrong`.

## Main definitions

* `Data`: the coefficients `F`, `G = F'`, `H = F''`, `C` on a time interval `[0,T]` with a
  single constant `K` controlling all bounds.
* `Data.accel`: `F'' x + 2 F' y + F z`, the second derivative of `F v`.
* `Data.value`: `F*(F'' x + 2 F' y + F z) - C* F x`, the Jacobi operator at one time.
* `Data.blend`: `(1 - s) z + s • value`, the path from the identity to the Jacobi operator.

## Main results

* `Data.transformed`: if `v` is a curve vanishing at `0` and `T` then so is `F v`, with
  velocity `F' v + F v'` and acceleration `Data.accel`.
* `Data.value_pair`: `-⟪x, value⟫ = ⟪F x, C x⟫ - ⟪F x, accel⟫`.
* `Data.value_cont`, `Data.blend_cont`: continuity in time along a curve.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section

variable (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficients of the projected Jacobi equation `F*(F v)'' - C* F v = q` on the time interval
`[0,T]`, for real inner product spaces `V` and `E`, with one constant `K` for all bounds
(the companion's hypothesis `K ≥ max(1, S, S⁻¹)` with `S = T`). It packages operator-valued
paths `F, G, H, C : ℝ → (V →L[ℝ] E)`, defined and continuous for all real times, such that
`G = F'` and `H = F''` on `[0,T]`, all four have operator norm at most `K` on `[0,T]`, and for
every `t ∈ [0,T]` and `u : V` the lower bound `‖u‖ ≤ K ‖F t u‖` and the curvature inequality
`T² ⟪F t u, C t u⟫ ≥ -‖F t u‖²` hold; moreover `0 < T`, `1 ≤ K`, `T ≤ K` and `1 ≤ K T`.
Completeness of `V` and `E` is not part of the structure.

Remark on the intended application (not part of the structure): there `F`, `C` are operators
restricted to a closed Hilbert space of allowed variations and mapping into the full Hilbert
space, so that their adjoints include the projection onto that subspace. -/
structure Data (T K : ℝ) where
  /-- The operator path `F(t) : V → E`; the equation involves `(F v)''` and the adjoint `F*`. -/
  F : ℝ → V →L[ℝ] E
  /-- The first time derivative `F'` of `F` (see `dF`). -/
  G : ℝ → V →L[ℝ] E
  /-- The second time derivative `F''` of `F` (see `dG`). -/
  H : ℝ → V →L[ℝ] E
  /-- The zeroth-order (curvature) coefficient `C(t) : V → E`, entering through `C* F`. -/
  C : ℝ → V →L[ℝ] E
  /-- `F` is continuous on all of `ℝ` for the operator norm. -/
  cF : Continuous F
  /-- `G` is continuous on all of `ℝ` for the operator norm. -/
  cG : Continuous G
  /-- `H` is continuous on all of `ℝ` for the operator norm. -/
  cH : Continuous H
  /-- `C` is continuous on all of `ℝ` for the operator norm. -/
  cC : Continuous C
  /-- At every `t ∈ [0,T]`, `F` has (two-sided) derivative `G t` in the operator norm. -/
  dF : ∀ t ∈ Icc 0 T, HasDerivAt F (G t) t
  /-- At every `t ∈ [0,T]`, `G` has (two-sided) derivative `H t` in the operator norm. -/
  dG : ∀ t ∈ Icc 0 T, HasDerivAt G (H t) t
  /-- `‖F t‖ ≤ K` for `t ∈ [0,T]`. -/
  bF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ K
  /-- `‖G t‖ ≤ K` for `t ∈ [0,T]`. -/
  bG : ∀ t ∈ Icc 0 T, ‖G t‖ ≤ K
  /-- `‖H t‖ ≤ K` for `t ∈ [0,T]`. -/
  bH : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ K
  /-- `‖C t‖ ≤ K` for `t ∈ [0,T]`. -/
  bC : ∀ t ∈ Icc 0 T, ‖C t‖ ≤ K
  /-- Lower bound for `F`: `‖u‖ ≤ K ‖F t u‖` for all `t ∈ [0,T]` and `u : V`. -/
  lower : ∀ t ∈ Icc 0 T, ∀ u, ‖u‖ ≤ K*‖F t u‖
  /-- Curvature inequality: `-‖F t u‖² ≤ T² ⟪F t u, C t u⟫` for all `t ∈ [0,T]` and `u : V`. -/
  curvature : ∀ t ∈ Icc 0 T, ∀ u, -‖F t u‖^2 ≤ T^2 * ⟪F t u,C t u⟫
  /-- The time span is positive: `0 < T`. -/
  time : 0 < T
  /-- `1 ≤ K`. -/
  one : 1 ≤ K
  /-- `T ≤ K`. -/
  span : T ≤ K
  /-- `1 ≤ K T`, that is `T⁻¹ ≤ K` since `0 < T`. -/
  inv : 1 ≤ K*T

variable {V E} {T K : ℝ} {v w f : ℝ → V}

namespace Data
variable (d : Data V E T K)

/-- The acceleration of the transformed curve: `accel t x y z = H t x + 2 G t y + F t z` (written
in the code as `H t x + G t y + (G t y + F t z)`), which is `(F v)''(t) = F'' v + 2 F' v' + F v''`
when `x, y, z` are the position, velocity and acceleration of a curve `v` at time `t`. -/
def accel (t : ℝ) (x y z : V) : E := d.H t x + d.G t y + (d.G t y + d.F t z)

/-- For `d : Data V E T K`: if `(v, w, f)` is a `Curve` on `[0,T]` in `V` (`v, w, f` continuous,
`v' = w` and `w' = f` on `[0,T]`, `v 0 = v T = 0`), then `t ↦ F t (v t)` is a `Curve` on `[0,T]` in
`E` with velocity `G t (v t) + F t (w t)` and acceleration `d.accel t (v t) (w t) (f t)`.
No completeness of `V` or `E` is needed. -/
lemma transformed (a : Curve T v w f) :
    Curve T (fun t => d.F t (v t)) (fun t => d.G t (v t)+d.F t (w t))
      (fun t => d.accel t (v t) (w t) (f t)) := by
  have h := d.cG.clm_apply a.cw
  refine ⟨d.cF.clm_apply a.cv,(d.cG.clm_apply a.cv).add (d.cF.clm_apply a.cw),
    ((d.cH.clm_apply a.cv).add h).add (h.add (d.cF.clm_apply a.cf)),?_,?_,?_,?_⟩
  · intro t i
    exact (d.dF t i).clm_apply (a.dv _ i)
  · intro t i
    exact ((d.dG t i).clm_apply (a.dv _ i)).add ((d.dF t i).clm_apply (a.dw _ i))
  · simp [a.left]
  · simp [a.right]

variable [CompleteSpace V] [CompleteSpace E]

/-- The projected Jacobi operator at time `t`, as a function of position `x`, velocity `y` and
acceleration `z`, for complete `V` and `E`:
`value t x y z = (F t)* (accel t x y z) - (C t)* (F t x)`, with `*` the Hilbert adjoint.
Along a curve `v` this is `F*(F v)'' - C* F v`. -/
def value (t : ℝ) (x y z : V) : V :=
  adjoint (d.F t) (d.accel t x y z) - adjoint (d.C t) (d.F t x)

/-- The affine combination `blend s t x y z = (1 - s) • z + s • value t x y z` of the identity on
accelerations (`s = 0`) and the Jacobi operator (`s = 1`), for complete `V` and `E`. It is the
pointwise form of the companion's path `(1 - λ) I + λ A`, `0 ≤ λ ≤ 1`; here `s` is any real. -/
def blend (s t : ℝ) (x y z : V) : V := (1-s) • z + s • d.value t x y z

/-- Pairing identity, for `V` and `E` complete: for all real `t` and `x y z : V`,
`-⟪x, value t x y z⟫ = ⟪F t x, C t x⟫ - ⟪F t x, accel t x y z⟫`, obtained by moving the adjoints
`F*` and `C*` onto `x`. -/
lemma value_pair (t : ℝ) (x y z : V) :
    -⟪x,d.value t x y z⟫ = ⟪d.F t x,d.C t x⟫ - ⟪d.F t x,d.accel t x y z⟫ := by
  rw [value,inner_sub_right,adjoint_inner_right,adjoint_inner_right,real_inner_comm (d.C t x)]
  ring

/-- For `V` and `E` complete and `(v, w, f)` a `Curve` on `[0,T]` in `V`, the map
`t ↦ d.value t (v t) (w t) (f t)` is continuous on all of `ℝ`. -/
lemma value_cont (a : Curve T v w f) :
    Continuous fun t => d.value t (v t) (w t) (f t) := by
  exact ((adjoint.continuous.comp d.cF).clm_apply (d.transformed a).cf).sub
    ((adjoint.continuous.comp d.cC).clm_apply (d.cF.clm_apply a.cv))

/-- For `V` and `E` complete, `(v, w, f)` a `Curve` on `[0,T]` in `V` and every real `s`, the map
`t ↦ d.blend s t (v t) (w t) (f t)` is continuous on all of `ℝ`. -/
lemma blend_cont (s : ℝ) (a : Curve T v w f) :
    Continuous fun t => d.blend s t (v t) (w t) (f t) :=
  (continuous_const.smul a.cf).add (continuous_const.smul (d.value_cont a))

end Data
end
end BoussinesqWholePlane.Endpoint
