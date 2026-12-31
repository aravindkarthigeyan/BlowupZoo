/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarWitness

/-! # Bounds in the gauge norm and well-posedness

This module assembles the weighted estimates for the transverse scalar equation
`(p y')' - q y = g` on `[0, T]` into a single well-posedness statement in the gauge norm
`‖g / w‖` (sup norm on `[0, T]` after division by the positive weight `w` of a `Gauge T`).
The three constants of the position, velocity and acceleration bounds, all linear in the forcing
size, are added up into the single constant `price T K`. The result is the input from which
`ScalarInverse` builds the bounded solution operator `Datum.inverse` of norm at most
`price T K`.

## Main definitions

* `price`: the constant `T K · charge T K 1 + velCost T K 1 + accCost T K 1`.

## Main results

* `price_nn`, `price_bounds`: `price T K` is nonnegative and `price T K * A` dominates each of
  the three constants at forcing size `A`.
* `Gauge.upper`, `Gauge.norm`: passage between pointwise bounds `|x t| ≤ A w t` and bounds on the
  gauge norm.
* `Datum.wellposed`: existence, uniqueness and the bound `‖x / w‖ ≤ price T K * ‖g / w‖`
  for the solution jet `x = (y, y', y'')` of the scalar equation with either set of boundary
  conditions.

Companion: "Bounding the endpoint adjustment" (page 28 of the whole-plane Boussinesq notes).
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff

/-- The constant `price T K = T K · charge T K 1 + velCost T K 1 + accCost T K 1`: the sum of
the constants of the weighted position, velocity and acceleration bounds (`Weight.position`,
`Weight.velocity`, `Weight.acceleration`) at unit forcing size `A = 1`. Since each of the three
is linear in `A`, `price T K * A` bounds all of them (`price_bounds`); it is the bound on the
norm of the solution operator of the transverse scalar equation in the gauge norm
(`Datum.wellposed`). In the companion this is `P = Y + V₁ + V₂` evaluated at `A₀ = 1`. -/
def price (T K : ℝ) := T*K*charge T K 1 + velCost T K 1 + accCost T K 1

/-- For `0 ≤ T` and `0 ≤ K` the constant `price T K` is nonnegative. -/
lemma price_nn (h : 0 ≤ T) (k : 0 ≤ K) : 0 ≤ price T K := by
  unfold price accCost velCost charge budget penalty
  positivity

/-- For `0 ≤ T`, `0 ≤ K` and `0 ≤ A`, each of the three constants `T K · charge T K A`
(position), `velCost T K A` (velocity) and `accCost T K A` (acceleration) is at most
`price T K * A`. In fact
`price T K * A` equals their sum and each summand is nonnegative. -/
lemma price_bounds (h : 0 ≤ T) (k : 0 ≤ K) (a : 0 ≤ A) :
    T*K*charge T K A ≤ price T K * A ∧ velCost T K A ≤ price T K * A ∧
      accCost T K A ≤ price T K * A := by
  have e : price T K * A = T*K*charge T K A + velCost T K A + accCost T K A := by
    unfold price accCost velCost charge budget penalty
    ring
  have v : 0 ≤ T*K*charge T K A := by unfold charge budget penalty; positivity
  have b : 0 ≤ velCost T K A := by unfold velCost charge budget penalty; positivity
  have c : 0 ≤ accCost T K A := by unfold accCost velCost charge budget penalty; positivity
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A continuous function `g` on `[0, T]` is bounded pointwise by its gauge norm times the weight:
`|g t| ≤ ‖g / w‖ * w t` for every `t ∈ [0, T]`, where `w` is the positive continuous weight of
the gauge `d`, `d.input g = g / w`, and the norm is the sup norm on `[0, T]`. This is
`ContinuousMap.norm_coe_le_norm` specialized to `g / w`, after clearing the weight. -/
lemma Gauge.upper (d : Gauge T) (g : Line T) (t) :
    |g t| ≤ ‖d.input g‖ * d.w t := by
  have h := d.pos t
  apply (div_le_iff₀ h).mp
  have e := (d.input g).norm_coe_le_norm t
  change ‖(d.w t)⁻¹ * g t‖ ≤ _ at e
  rwa [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos h,mul_comm,← div_eq_mul_inv] at e

/-- Converse of `Gauge.upper` for jets: if `0 ≤ A` and the three components of the jet `x`
satisfy `|x i t| ≤ A * w t` for all `i` and all `t ∈ [0, T]`, where `w` is the weight of the
gauge `d`, then the gauge norm of `x` is at most `A`: `‖x / w‖ ≤ A`, with `d.output x = x / w`
componentwise and the norm the maximum over the three components of the sup norms on `[0, T]`.
This is `pi_norm_le_iff_of_nonneg` and `ContinuousMap.norm_le` specialized to `x / w`. -/
lemma Gauge.norm (d : Gauge T) {x : Jet T} (a : 0 ≤ A)
    (h : ∀ i t, |x i t| ≤ A * d.w t) : ‖d.output x‖ ≤ A := by
  apply (pi_norm_le_iff_of_nonneg a).mpr
  intro i
  apply (ContinuousMap.norm_le _ a).mpr
  intro t
  change ‖(d.w t)⁻¹ * x i t‖ ≤ A
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (d.pos _),mul_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ (d.pos _)).mpr (h i t)

variable {bc : Bool}
namespace Datum
variable (d : Datum T K bc)

/-- Well-posedness of the transverse scalar equation in the gauge norm. Let `d : Datum T K bc` be
a datum on `[0, T]` (so `0 < T`): a mode `d.m` with coefficients `p`, `q` and positive homogeneous
solution `b`, the coefficient jet `d.a = (-q, p', p)`, a gauge with positive continuous weight
`w`, and the hypotheses `Coefficients d.m K`, `Weight d.m K w` and the field `extra`: for
`bc = true` it is `regular d.m K`, for `bc = false` it is `b t * w s ≤ K * (b s * w t)` for
`0 ≤ s ≤ t ≤ T`. Then for every continuous `g` on `[0, T]` there is a jet
`x = (x 0, x 1, x 2)` of continuous functions on `[0, T]` such that

* `x` lies in `Domain bc`: on `[0, T]`, `x 0 = y`, `x 1 = y'` and `x 2 = y''` for a function `y`
  with `y 0 = 0` and, in addition, `y T = 0` if `bc = true`, resp. `y' 0 = 0` if `bc = false`;
* `scalar d.a x = g`, that is `-q y + p' y' + p y'' = g`, the equation `(p y')' - q y = g`;
* `‖x / w‖ ≤ price T K * ‖g / w‖`, where `g / w = d.gauge.input g` has the sup norm on
  `[0, T]` and `x / w = d.gauge.output x` the maximum of the sup norms of its three components;
* `x` is the only jet in `Domain bc` with `scalar d.a x = g`.

The solution is the canonical one of `Datum.canonical`, turned into a jet by
`Datum.recover_jet`; uniqueness comes from `Datum.to_flux`. This is the statement from which
`Datum.solve` and the bounded inverse `Datum.inverse` are defined in `ScalarInverse`. -/
theorem wellposed (g : Line T) :
    ∃ x : Jet T, Domain bc x ∧ scalar d.a x=g ∧
      ‖d.gauge.output x‖ ≤ price T K * ‖d.gauge.input g‖ ∧
      ∀ r, Domain bc r → scalar d.a r=g → r=x := by
  have a := norm_nonneg (d.gauge.input g)
  obtain ⟨y,z,q,l,f,b,u⟩ := d.canonical a g (d.gauge.upper g)
  obtain ⟨x,d0,dx,v⟩ := d.recover_jet q l f
  have pk := d.weight.pos.le
  have tp := d.m.time.le
  refine ⟨x,d0,dx,?_,?_⟩
  · apply d.gauge.norm (mul_nonneg (price_nn tp pk) a)
    intro i t
    have e := (d.gauge.pos t).le
    obtain ⟨p₁,p₂,p₃⟩ := price_bounds tp pk a
    obtain ⟨v₁,v₂,v₃⟩ := v t
    have wt : extend d.m.time d.gauge.w t = d.gauge.w t :=
      Endpoint.extend_eq _ _ _ t.property
    fin_cases i
    · change |x 0 t| ≤ _
      rw [←v₁,←wt]
      exact (b.pos _ t.property).trans (mul_le_mul_of_nonneg_right p₁ (by rwa [wt]))
    · change |x 1 t| ≤ _
      rw [←v₂,←wt]
      exact (b.vel _ t.property).trans (mul_le_mul_of_nonneg_right p₂ (by rwa [wt]))
    · change |x 2 t| ≤ _
      obtain ⟨a',s,t'⟩ := b.acc _ t.property
      rw [v₃.unique s,←wt]
      exact t'.trans (mul_le_mul_of_nonneg_right p₃ (by rwa [wt]))
  · intro r dr er
    obtain ⟨Y,Z,eq,m,n,h⟩ := d.to_flux _ dr er
    obtain ⟨o,p⟩ := u Y Z eq m n
    have one : r 0=x 0 := by
      ext s
      rw [←(h s).1,←(v s).1,o s.property]
    have two : r 1=x 1 := by
      ext s
      rw [←(h s).2,←(v s).2.1,p s.property]
      rfl
    have three : r 2=x 2 := by
      rw [d.last_unique _ _ er,d.last_unique _ _ dx,one,two]
    funext i
    fin_cases i
    · exact one
    · exact two
    · exact three
end Datum

end
end BoussinesqWholePlane.Transverse
