/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiPair
import BoussinesqWholePlane.Proof.ScalarBoundary

/-!
# Scalar jets, the second-order pairing and positive time weights

This module sets up the function-space language for the scalar (one time variable) second-order
operator `a₀ y + a₁ y' + a₂ y''` on a time interval `[0,T]` that is inverted in the transverse
part of the proof (the operator `p y'' + p' y' - q y` of `Datum` in `ScalarDomain`). A function
`y` is represented by its *jet* `(y, y', y'')`, a triple of continuous functions on `[0,T]`, and
the operator becomes the bounded bilinear pairing of a coefficient triple with a jet. The fact
that the three entries of a jet are successive derivatives is not part of the type; it is imposed
later by the predicate `Domain`.

All spaces carry the supremum norm: `Line T = C([0,T], ℝ)` with the sup norm over `[0,T]`, and
`Jet T = Fin 3 → Line T` with the maximum of the three component norms.
No sign condition is imposed on `T` in this module: for `T < 0` the interval is empty and all
statements hold trivially.

## Main definitions

* `Line T`, `Jet T`: continuous real functions on `[0,T]` and triples of them.
* `scalar`: the continuous bilinear map `(a, x) ↦ a₀ x₀ + a₁ x₁ + a₂ x₂` from coefficient
  triples and jets to `Line T`.
* `scale k`: multiplication of all three components of a jet by a function `k`.
* `Gauge T`: a continuous strictly positive weight `w` on `[0,T]`, with the operators
  `Gauge.input` and `Gauge.output` that divide a function, respectively a jet, by `w`.

## Main results

* `scalar_le`: the pairing `scalar` has operator norm at most `3`.
* `commute`: `scalar a (k · x) = k · scalar a x`, i.e. the pairing is `Line T`-linear in the jet.
* `Gauge.undo`, `Gauge.undo_input`: multiplying by `w` undoes the division by `w`.

These are the algebraic inputs of the weighted parameter-derivative estimate `scalar_gevrey` in
`ScalarGevrey`, where the weight is frozen at one parameter value (companion p. 29, "Derivatives
with a weight frozen at one label"), and `Gauge` is reused as `Clock` in `Footprint`.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff

/-- Scalar paths: `Line T` is the space `C([0,T], ℝ)` of continuous real-valued functions on the
closed time interval `[0,T]`, with the supremum norm and pointwise multiplication. -/
abbrev Line (T : ℝ) := Path T ℝ
/-- Triples `(x 0, x 1, x 2)` of continuous real functions on `[0,T]`, with the maximum of the
three sup norms. A triple is meant to hold a function and its first two time derivatives (this
relation is imposed separately, by `Domain`), or the coefficients `(a₀, a₁, a₂)` of a
second-order operator. -/
abbrev Jet (T : ℝ) := Fin 3 → Line T

/-- The algebraic (not yet continuous) bilinear map underlying `scalar`: it sends a coefficient
triple `a` and a jet `x` to the function `a 0 * x 0 + a 1 * x 1 + a 2 * x 2` on `[0,T]`,
products being pointwise. This is `dotProduct` (`Matrix.dotProductBilin ℝ ℝ`) on `Fin 3 → Line T`,
written out as a three-term sum. -/
def scalarLin : Jet T →ₗ[ℝ] Jet T →ₗ[ℝ] Line T :=
  LinearMap.mk₂ ℝ (fun (a x : Jet T) => a 0*x 0 + a 1*x 1 + a 2*x 2)
    (fun _ _ _ => by simp only [Pi.add_apply,add_mul]; abel)
    (fun _ _ _ => by simp only [Pi.smul_apply,smul_mul_assoc,smul_add])
    (fun _ _ _ => by simp only [Pi.add_apply,mul_add]; abel)
    (fun _ _ _ => by simp only [Pi.smul_apply,mul_smul_comm,smul_add])

/-- Boundedness of `scalarLin`: `‖a 0 * x 0 + a 1 * x 1 + a 2 * x 2‖ ≤ 3 ‖a‖ ‖x‖` for all triples
`a`, `x`, in the sup norms of `Line T` and `Jet T`. -/
lemma scalarLin_le (a x : Jet T) : ‖scalarLin a x‖ ≤ 3*‖a‖*‖x‖ := by
  have h (i : Fin 3) : ‖a i*x i‖ ≤ ‖a‖*‖x‖ :=
    (norm_mul_le _ _).trans
      (mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm x i) (norm_nonneg _) (norm_nonneg _))
  have g := (norm_add_le (a 0*x 0+a 1*x 1) (a 2*x 2)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))) (h 2))
  exact g.trans (le_of_eq (by ring))

/-- The second-order pairing as a continuous bilinear map: `scalar a x` is the function
`a 0 * x 0 + a 1 * x 1 + a 2 * x 2` on `[0,T]`. When `x = (y, y', y'')` it is the value
`a₀ y + a₁ y' + a₂ y''` of the differential operator with coefficient triple `a`. It is
`scalarLin` made continuous by the bound `scalarLin_le`, through `LinearMap.mkContinuous₂`
(via the alias `Endpoint.lift₂`). -/
def scalar : RCLM (Jet T) (Jet T →L[ℝ] Line T) :=
  lift₂ (X:=Jet T) (Y:=Jet T) (Z:=Line T)
    scalarLin 3 (scalarLin_le (T:=T))

/-- The bilinear map `scalar` has operator norm at most `3`, i.e. `‖scalar a x‖ ≤ 3 ‖a‖ ‖x‖`.
This is `ContinuousLinearMap.opNorm_le_bound₂` applied to the bound `scalarLin_le`. -/
lemma scalar_le : ‖scalar (T:=T)‖ ≤ 3 :=
  scalar.opNorm_le_bound₂ (by norm_num) scalarLin_le

/-- Pointwise formula for the pairing: at every time `s ∈ [0,T]`,
`scalar a x s = a 0 s * x 0 s + a 1 s * x 1 s + a 2 s * x 2 s`. -/
lemma apply_scalar (a x : Jet T) (s : Icc (0:ℝ) T) :
    scalar a x s = a 0 s*x 0 s + a 1 s*x 1 s + a 2 s*x 2 s := rfl

/-- Multiplication of a jet by a function: for `k : Line T`, `scale k` is the bounded linear map
on `Jet T` sending `x` to the triple `(k * x 0, k * x 1, k * x 2)` of pointwise products. -/
def scale (k : Line T) : Jet T →L[ℝ] Jet T :=
  ContinuousLinearMap.piMap fun _ => ContinuousLinearMap.mul ℝ (Line T) k

/-- Pointwise formula for `scale`: `scale k x i s = k s * x i s` for every component `i` and
every time `s ∈ [0,T]`. -/
lemma scale_apply (k : Line T) (x : Jet T) (i) (s : Icc (0:ℝ) T) :
    scale k x i s = k s * x i s := rfl

/-- The pairing commutes with multiplication by a function of time: for all triples `a`, `x` and
every `k : Line T`, `scalar a (scale k x) = k * scalar a x`. Used in `scalar_gevrey` to move a
time weight through the operator. -/
lemma commute (a x : Jet T) (k : Line T) : scalar a (scale k x) = k * scalar a x := by
  ext t
  rw [apply_scalar,_root_.mul_apply,apply_scalar,
    scale_apply,scale_apply,scale_apply]
  ring

/-- A time weight on `[0,T]`: a continuous function `w : [0,T] → ℝ` that is strictly positive at
every point. Functions and jets are measured after division by `w` (see `Gauge.input` and
`Gauge.output`). -/
structure Gauge (T : ℝ) where
  /-- The weight, a continuous real function on `[0,T]`. -/
  w : Line T
  /-- The weight is strictly positive at every time `t ∈ [0,T]`. -/
  pos : ∀ t, 0 < w t

namespace Gauge
variable (d : Gauge T)
/-- The reciprocal weight `t ↦ (w t)⁻¹` of a gauge `d`, as a continuous function on `[0,T]`
(continuity uses the positivity of `w`). -/
def inv : Line T := ⟨fun t => (d.w t)⁻¹,d.w.continuous.inv₀ (fun t => (d.pos t).ne')⟩
/-- Division of a function by the weight: the bounded linear map on `Line T` sending `g` to the
pointwise product `w⁻¹ * g`. -/
def input : Line T →L[ℝ] Line T := ContinuousLinearMap.mul ℝ (Line T) d.inv
/-- Division of a jet by the weight: the bounded linear map on `Jet T` sending `x` to
`(w⁻¹ * x 0, w⁻¹ * x 1, w⁻¹ * x 2)`, i.e. `scale d.inv`. -/
def output : Jet T →L[ℝ] Jet T := scale d.inv

/-- Multiplying by the weight undoes `Gauge.output`: `scale d.w (d.output x) = x` for every jet
`x`. -/
theorem undo (x : Jet T) : scale d.w (d.output x) = x := by
  ext i t
  change d.w t * ((d.w t)⁻¹ * x i t) = _
  rw [mul_inv_cancel_left₀ (d.pos t).ne']

/-- Multiplying by the weight undoes `Gauge.input`: `d.w * d.input x = x` for every
`x : Line T`. -/
lemma undo_input (x : Line T) : d.w * d.input x = x := by
  ext t
  change d.w t * ((d.w t)⁻¹ * x t) = _
  rw [mul_inv_cancel_left₀ (d.pos t).ne']

end Gauge

end
end BoussinesqWholePlane.Transverse
