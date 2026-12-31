/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarControl

/-! # A bounded inverse on the scalar domain

For a transverse datum `d : Datum T K bc` the scalar operator sends a jet `x = (x₀, x₁, x₂)` of
continuous functions on `[0, T]` to `scalar d.a x = a₀ x₀ + a₁ x₁ + a₂ x₂`; on the domain
`Domain bc` (where `x₁ = x₀'`, `x₂ = x₁'` and the boundary conditions selected by `bc` hold) this
is the second-order operator `y ↦ (p y')' - q y` of the mode `d.m`. `Datum.wellposed`
(`ScalarControl`) shows that it is a bijection from the domain onto all continuous right-hand
sides, with a bound in the norms weighted by the gauge `d.gauge.w`. This module turns that
statement into a single bounded linear operator between the unweighted sup-norm spaces, in the
form consumed by the frozen-weight Gevrey estimate `scalar_gevrey` (`ScalarGevrey`; companion
p. 29, "Derivatives with a weight frozen at one label").

Conventions: `Line T` is the space of continuous real functions on `[0, T]` with the sup norm and
`Jet T = Fin 3 → Line T` carries the maximum of the three sup norms. For the gauge weight
`w = d.gauge.w > 0`, `d.gauge.input g = g / w` and `d.gauge.output x = (x₀ / w, x₁ / w, x₂ / w)`.

## Main definitions

* `Datum.solve`: the solution map `g ↦ x`, the unique jet in the domain with `scalar d.a x = g`.
* `Datum.linear`: `Datum.solve` as a linear map.
* `Datum.normalized`: the gauge-conjugated solution map `g ↦ (solve (w g)) / w`.
* `Datum.inverse`: `Datum.normalized` as a continuous linear map `Line T →L[ℝ] Jet T`.

## Main results

* `Datum.spec`, `Datum.unique`: the defining properties of `Datum.solve`.
* `Datum.inverse_le`: `‖d.inverse‖ ≤ price T K`.
* `Datum.inverse_on_domain`: `d.inverse` is a left inverse of the gauge-conjugated scalar
  operator on the domain.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff
variable {bc : Bool}
namespace Datum
variable (d : Datum T K bc) {g : Line T} {y z : ℝ → ℝ}

/-- The solution of the scalar equation with right-hand side `g`: the jet `x` chosen from
`Datum.wellposed`, which lies in `Domain bc` and satisfies `scalar d.a x = g`. By `Datum.unique`
it is the only such jet. -/
def solve (g : Line T) := (d.wellposed g).choose

/-- Defining properties of `d.solve g`, for every continuous `g` on `[0, T]`: it lies in
`Domain bc`, it solves `scalar d.a (d.solve g) = g`, and in the gauge-weighted sup norms
`‖(d.solve g) / w‖ ≤ price T K * ‖g / w‖`, where `w = d.gauge.w`. -/
lemma spec (g : Line T) : Domain bc (d.solve g) ∧ scalar d.a (d.solve g)=g ∧
    ‖d.gauge.output (d.solve g)‖ ≤ price T K * ‖d.gauge.input g‖ :=
  ⟨(d.wellposed g).choose_spec.1,(d.wellposed g).choose_spec.2.1,
    (d.wellposed g).choose_spec.2.2.1⟩

/-- Uniqueness of solutions in the domain: if a jet `x` lies in `Domain bc` and
`scalar d.a x = g`, then `d.solve g = x`. -/
lemma unique {x : Jet T} (v : Domain bc x) (e : scalar d.a x=g) :
    d.solve g = x := ((d.wellposed g).choose_spec.2.2.2 x v e).symm

/-- The solution map `g ↦ d.solve g` as an `ℝ`-linear map from `Line T` to `Jet T`. Additivity
and homogeneity follow from uniqueness (`Datum.unique`), since `Domain bc` is closed under sums
and scalar multiples and `scalar d.a` is linear. -/
def linear : Line T →ₗ[ℝ] Jet T where
  toFun := d.solve
  map_add' x y := d.unique ((d.spec x).1.add (d.spec y).1)
    (by rw [map_add,(d.spec x).2.1,(d.spec y).2.1])
  map_smul' c x := d.unique ((d.spec x).1.smul c)
    (by rw [map_smul,(d.spec x).2.1,RingHom.id_apply])

/-- The gauge-conjugated solution map, as an `ℝ`-linear map `Line T → Jet T`: multiply the
right-hand side by the gauge weight `w = d.gauge.w`, solve, and divide the three components of
the solution by `w`; that is, `g ↦ (d.solve (w * g)) / w`. -/
def normalized : Line T →ₗ[ℝ] Jet T :=
  d.gauge.output.toLinearMap.comp (d.linear.comp
    ((ContinuousLinearMap.mul ℝ (Line T)) d.gauge.w).toLinearMap)

/-- Unfolding of `Datum.normalized`: `d.normalized g = d.gauge.output (d.solve (d.gauge.w * g))`,
the solution with right-hand side `w * g` divided componentwise by `w`. -/
lemma normalized_apply (g : Line T) :
    d.normalized g = d.gauge.output (d.solve (d.gauge.w*g)) := rfl

/-- The gauge-conjugated solution map is bounded in the unweighted sup norms:
`‖d.normalized g‖ ≤ price T K * ‖g‖` for every continuous `g` on `[0, T]`. This is the weighted
bound of `Datum.spec` applied to `w * g`, using `(w * g) / w = g`. -/
lemma normalized_le (g : Line T) : ‖d.normalized g‖ ≤ price T K * ‖g‖ := by
  rw [d.normalized_apply]
  apply (d.spec (d.gauge.w*g)).2.2.trans
  have e : d.gauge.input (d.gauge.w*g)=g := by
    ext t
    change (d.gauge.w t)⁻¹ * (d.gauge.w t*g t) = _
    rw [inv_mul_cancel_left₀ (d.gauge.pos _).ne']
  rw [e]

/-- The gauge-conjugated solution map `g ↦ (d.solve (d.gauge.w * g)) / d.gauge.w` as a continuous
linear map from `Line T` to `Jet T` (sup norms), built from `Datum.normalized` and the bound
`Datum.normalized_le`. -/
def inverse : Line T →L[ℝ] Jet T :=
  Endpoint.lift₁ (X:=Line T) (Y:=Jet T) d.normalized (price T K) d.normalized_le

/-- The operator norm of `d.inverse` is at most `price T K`, a constant depending only on the
time `T` and the constant `K` of the datum. -/
lemma inverse_le : ‖d.inverse‖ ≤ price T K :=
  d.inverse.opNorm_le_bound (price_nn d.m.time.le d.weight.pos.le) d.normalized_le

/-- `d.inverse` is a left inverse of the gauge-conjugated scalar operator on the domain: for
every jet `x` in `Domain bc`, applying `d.inverse` to `(scalar d.a x) / w` returns `x / w`
(componentwise), where `w = d.gauge.w`. -/
lemma inverse_on_domain (x : Jet T) (v : Domain bc x) :
    d.inverse (d.gauge.input (scalar d.a x)) = d.gauge.output x := by
  change d.normalized _ = _
  rw [d.normalized_apply,d.gauge.undo_input,d.unique v rfl]
end Datum

end
end BoussinesqWholePlane.Transverse
