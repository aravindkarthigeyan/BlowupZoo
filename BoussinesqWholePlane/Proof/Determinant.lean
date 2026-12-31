/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Repair

/-!
# Restoring the area constraint and computing the Newton residual

Pointwise algebra of 2 × 2 real matrices behind the incompressibility constraint `det F = 1`
for a deformation gradient `F`, together with the abstract nonlinear correction that restores
this constraint after a linearized (Newton) step.

In two dimensions the determinant is a quadratic form, `det (F + V) = det F + tr (adj F * V) +
det V`, and the cofactor matrix `(adj F)ᵀ` depends linearly on `F`. Hence a perturbation `V`
that is tangent to the constraint (`tr (adj F * V) = 0`) violates it only by the quadratic
term `det V`, which `restore_area` removes by the quadratic fixed-point lemma
`quadratic_repair` of `BoussinesqWholePlane.Proof.Repair`.

## Main definitions

* `Mat`, `Vec`: real 2 × 2 matrices and real 2-vectors.

## Main results

* `det_step`: exact second-order expansion of the 2 × 2 determinant.
* `cofactor_linear`: additivity of the cofactor matrix `F ↦ (adj F)ᵀ`.
* `determinant_flux`: pointwise divergence (flux) form of a Jacobian determinant.
* `restore_area`: a tangent perturbation `y` with `‖T‖ ‖y‖ ≤ 1/8` is corrected to `z` with
  `det (F i + D i z) = 1` for all labels `i`, `‖z‖ ≤ 2 ‖y‖` and `‖z - y‖ ≤ 4 ‖T‖ ‖y‖²`.
* `newton_identity`: if the increment `(B, Y, Q)` solves the linearization of the momentum
  equation `A + (adj F)ᵀ P = f`, then the residual at `(A + C, F + Z, P + Q)` equals
  `(C - B) + (adj (Z - Y))ᵀ P + (adj Z)ᵀ Q`, in which every term contains a correction
  `C - B`, `Z - Y` or a product of two increments.

The results are abstract: nothing in this module refers to the Boussinesq equations, and apart
from `det_step` and `cofactor_linear` (used in the proofs below) no theorem of this module is
invoked by name elsewhere in the library. The corresponding formulas of the proof companion are
the expansion `det (F + DZ) = det F + Div ((adj F) Z) + det DZ` of the section on material
coordinates and the flux `𝓙(Z) = (Z₁ ∂₂Z₂, -Z₁ ∂₁Z₂)` with `Div 𝓙(Z) = det DZ` of the section
"Removing both nonlinear defects".
-/

namespace BoussinesqWholePlane
open Matrix

/-- Real 2 × 2 matrices, indexed by `Fin 2`; used for deformation gradients and their
increments. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
/-- Real 2-vectors, as functions `Fin 2 → ℝ`; the vectors on which a `Mat` acts by `*ᵥ`. -/
abbrev Vec := Fin 2 → ℝ

/-- Exact expansion of the 2 × 2 determinant: for all real 2 × 2 matrices `F` and `V`,
`det (F + V) = det F + tr (adj F * V) + det V`, where `adj F` is the adjugate. The middle term
is the derivative of `det` at `F` in the direction `V`, and the remainder `det V` is exactly
quadratic. -/
theorem det_step (F V : Mat) :
    (F+V).det = F.det + (F.adjugate * V).trace + V.det := by
  simp only [det_fin_two,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [adjugate_fin_two]
  ring

/-- In dimension two the cofactor matrix `F ↦ (adj F)ᵀ` (transpose of the adjugate) is
additive: `(adj (F + V))ᵀ = (adj F)ᵀ + (adj V)ᵀ` for all real 2 × 2 matrices `F` and `V`. -/
theorem cofactor_linear (F V : Mat) :
    (F+V).adjugateᵀ = F.adjugateᵀ + V.adjugateᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two] <;> ring

/-- Pointwise divergence (flux) form of a 2 × 2 determinant. Let `u, a, b : ℝ × ℝ → ℝ` and
fix a point `(x, y)`. Assume `u` has partial derivatives `∂ₓu = U` and `∂ᵧu = V` there, and
that `∂ₓb = ∂ᵧa = w` there. Then
`∂ₓ(u b) - ∂ᵧ(u a) = U b - V a = det !![U, V; a, b]` at `(x, y)`.
With `(a, b)` the gradient of a second component `v`, the hypothesis says that the mixed
derivatives of `v` agree (with common value `w`), and the conclusion writes the Jacobian
determinant of `(u, v)` as the divergence of the flux `(u ∂ᵧv, -u ∂ₓv)`, in which the factor
`u` is undifferentiated. This is the flux `𝓙(Z) = (Z₁ ∂₂Z₂, -Z₁ ∂₁Z₂)`, `Div 𝓙(Z) = det DZ`, of
the companion's Newton correction (intended there for the low frequencies of the determinant);
the derivatives on the left are Lean's `deriv` of the one-variable restrictions. -/
theorem determinant_flux {u a b : ℝ × ℝ → ℝ} {x y U V w : ℝ}
    (ux : HasDerivAt (fun t => u (t,y)) U x)
    (uy : HasDerivAt (fun t => u (x,t)) V y)
    (bx : HasDerivAt (fun t => b (t,y)) w x)
    (ay : HasDerivAt (fun t => a (x,t)) w y) :
    deriv (fun t => u (t,y)*b (t,y)) x - deriv (fun t => u (x,t)*a (x,t)) y =
      (!![U,V;a (x,y),b (x,y)] : Mat).det := by
  have h : deriv (fun t => u (t,y)*b (t,y)) x = _ := (ux.mul bx).deriv
  have k : deriv (fun t => u (x,t)*a (x,t)) y = _ := (uy.mul ay).deriv
  rw [h,k,det_fin_two_of]
  ring

/-- Nonlinear restoration of the area constraint. Let `E` be a real Banach space of
perturbations, `T : E →L[ℝ] E →L[ℝ] E` a bounded bilinear map, and for each `i` in an arbitrary
index type `L` (the labels) let `F i` be a real 2 × 2 matrix with `det (F i) = 1` (`area`) and
`D i : E → Mat` a linear map (in the intended reading, the gradient of a perturbation
evaluated at the label `i`; the statement uses only linearity, not continuity, of `D i`). Assume
* `inverse`: `tr (adj (F i) * D i (T z z)) = -det (D i z)` for all `i` and all `z : E`, that is,
  `T z z` solves the linearized constraint with right-hand side `-det (D i z)`;
* `tangent`: `tr (adj (F i) * D i y) = 0` for all `i`, that is, `y` is tangent to the constraint;
* `h`: `‖T‖ * ‖y‖ ≤ 1/8`.
Then there is `z : E` with `det (F i + D i z) = 1` for every `i`, `‖z‖ ≤ 2 ‖y‖` and
`‖z - y‖ ≤ 4 ‖T‖ ‖y‖²`. The point `z` is the fixed point `z = y + T z z` supplied by
`quadratic_repair`, and the constraint follows from `det_step`.

The hypothesis on T is its divergence identity after the Piola change
of variables. All derivatives here are at a common physical label. -/
theorem restore_area {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E →L[ℝ] E) (D : L → E →ₗ[ℝ] Mat) (F : L → Mat)
    (area : ∀ i, (F i).det = 1)
    (inverse : ∀ i z, ((F i).adjugate * D i (T z z)).trace = -(D i z).det)
    (y : E) (tangent : ∀ i, ((F i).adjugate * D i y).trace = 0)
    (h : ‖T‖*‖y‖ ≤ 1/8) :
    ∃ z, (∀ i, (F i + D i z).det = 1) ∧ ‖z‖ ≤ 2*‖y‖ ∧ ‖z-y‖ ≤ 4*‖T‖*‖y‖^2 := by
  obtain ⟨z,hz,a,b⟩ := quadratic_repair T y h
  refine ⟨z,fun i => ?_,a,b⟩
  have c : ((F i).adjugate * D i z).trace = -(D i z).det := calc
    _ = ((F i).adjugate * D i (y+T z z)).trace := by rw [← hz]
    _ = _ := by rw [map_add,mul_add,trace_add,tangent,inverse,zero_add]
  rw [det_step,area,c]
  ring

/-- Residual of the momentum equation after a Newton step; a purely algebraic identity for real
2 × 2 matrices `F, Y, Z` and real 2-vectors `A, B, C, P, Q, f`. Write `cof M = (adj M)ᵀ` for
the cofactor matrix. Assume (`linear`) that the residual `A + cof F *ᵥ P - f` of the equation
`A + cof F *ᵥ P = f` at the state `(A, F, P)` is cancelled by its linearization at the
increment `(B, Y, Q)`:
`A + cof F *ᵥ P - f + (B + cof Y *ᵥ P + cof F *ᵥ Q) = 0`.
Then, for arbitrary `C` and `Z` (no relation to `B`, `Y` is assumed), the residual at the state
`(A + C, F + Z, P + Q)` is
`(A + C) + cof (F + Z) *ᵥ (P + Q) - f = (C - B) + cof (Z - Y) *ᵥ P + cof Z *ᵥ Q`.
In the intended reading `(C, Z)` is the nonlinearly corrected replacement of the linear
increment `(B, Y)`, so that `C - B` and `Z - Y` are of second order, as is `cof Z *ᵥ Q`:

Once the linearized equation and determinant are restored, the only
remaining momentum terms are quadratic or higher. -/
theorem newton_identity (F Y Z : Mat) (A B C P Q f : Vec)
    (linear : A + F.adjugateᵀ *ᵥ P - f + (B + Y.adjugateᵀ *ᵥ P + F.adjugateᵀ *ᵥ Q) = 0) :
    (A + C) + (F+Z).adjugateᵀ *ᵥ (P+Q) - f =
      (C-B) + (Z-Y).adjugateᵀ *ᵥ P + Z.adjugateᵀ *ᵥ Q := by
  have d : (Z-Y).adjugateᵀ = Z.adjugateᵀ - Y.adjugateᵀ :=
    eq_sub_iff_add_eq.mpr (by rw [← cofactor_linear, sub_add_cancel])
  rw [cofactor_linear,d,add_mulVec,mulVec_add,mulVec_add,sub_mulVec]
  calc
    _ = ((C-B) + (Z.adjugateᵀ *ᵥ P - Y.adjugateᵀ *ᵥ P) + Z.adjugateᵀ *ᵥ Q) +
        (A + F.adjugateᵀ *ᵥ P - f + (B + Y.adjugateᵀ *ᵥ P + F.adjugateᵀ *ᵥ Q)) := by abel
    _ = _ := by rw [linear,add_zero]

end BoussinesqWholePlane
