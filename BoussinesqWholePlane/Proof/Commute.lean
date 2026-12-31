/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Modulation

/-! # Commutation of path derivatives and incompressibility

In the slow-modulation calculus of `BoussinesqWholePlane.Slow` a scalar is a function of
`z = (ε,t,x,X) : Box = ℝ × ℝ × ℝ² × ℝ²`, to be evaluated physically at `X = εx`, and the
derivative of `f` along an `Axis` `d = ⟨dt,dx⟩` is `D d f z = f'(z) (path d z)` with
`path d z = (0,dt,dx,ε • dx)`: a time derivative, plus a fast space derivative, plus `ε` times
the slow space derivative, all in the same direction. The direction `path d z` depends on the
base point `z` only through its first coordinate `ε`, which `path d z` itself does not move, so
these first-order operators commute on smooth functions. This module proves that, and deduces
that the modulated perpendicular gradient `(-D ver f, D hor f)` of a smooth stream function is
divergence free, which `Transport.lean` uses for incompressibility of the trial velocity.

## Main results

* `second_path`: for `f` of class `C^∞`, `D v (D w f) z` is the second derivative of `f` at
  `z` applied to `path v z` and `path w z`.
* `commute`: `D v (D w f) z = D w (D v f) z` for `f` of class `C^∞`.
* `div_free`: `D hor (-D ver f) z + D ver (D hor f) z = 0` for `f` of class `C^∞`.
-/

namespace BoussinesqWholePlane.Slow
open Filter Topology ContDiff
noncomputable section

variable {f : Scalar}

/-- For `f : Box → ℝ` of class `C^∞`, every `z = (ε,t,x,X)` and all axes `v`, `w`, the iterated
path derivative is the second Fréchet derivative of `f` at `z` evaluated on the two path
directions: `D v (D w f) z = f''(z) (path v z) (path w z)`. No derivative of the direction
field `path w` appears because `path w` depends only on `ε` and `path v z` has zero
`ε`-component. -/
theorem second_path (h : ContDiff ℝ ∞ f) (z : Box) (v w : Axis) :
    D v (D w f) z = (fderiv ℝ (fderiv ℝ f) z) (path v z) (path w z) := by
  have dw : ContDiff ℝ ∞ (D w f) := (h.fderiv_right (m:=∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (path w) by unfold path; fun_prop)
  have df := (h.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z
  have l := (((hasDerivAt_id' (0:ℝ)).smul_const (path v z)).const_add z)
  rw [one_smul] at l
  have hh := (df.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)).clm_apply
    (hasDerivAt_const 0 (path w z))
  have e : (fun t : ℝ => D w f (z + t • path v z)) =
      fun t : ℝ => (fderiv ℝ f (z + t • path v z)) (path w z) := by
    ext t
    have p : path w (z+t • path v z) = path w z := by simp [path]
    simp only [D,p]
  rw [← (line dw v z).deriv,e]
  simpa using hh.deriv

/-- Path derivatives commute: for `f : Box → ℝ` of class `C^∞`, every point `z` and all axes
`v`, `w`, `D v (D w f) z = D w (D v f) z`. This is the symmetry of the second derivative
combined with `second_path`. -/
theorem commute (h : ContDiff ℝ ∞ f) (z : Box) (v w : Axis) :
    D v (D w f) z = D w (D v f) z := by
  rw [second_path h,second_path h]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The modulated perpendicular gradient is divergence free: for `f : Box → ℝ` of class `C^∞`
and every point `z`, `D hor (-D ver f) z + D ver (D hor f) z = 0`, where `hor` and `ver` are
the axes of the two space directions `(1,0)` and `(0,1)`. With `f` a stream function this says
that the velocity `(-D ver f, D hor f)` is incompressible for the modulated derivatives. -/
theorem div_free (h : ContDiff ℝ ∞ f) (z : Box) :
    D hor (-D ver f) z + D ver (D hor f) z = 0 := by
  rw [commute h z ver hor]
  simp only [D,fderiv_neg,neg_apply,neg_add_cancel]

end
end BoussinesqWholePlane.Slow
