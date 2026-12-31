/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Uniform

/-! # Fourth-power estimates for spatial derivatives of every order

A profile `f : Scalar` is a function of `(ε,t,x,X)` (parameter, time, fast position, slow
position), and its physical trace at parameter `ε` is `x ↦ f (eval ε t x) = f (ε,t,x,εx)`. This
module shows that if `f` is `Nice L` (smooth, `L`-periodic in the fast variable, supported in
`‖X‖ ≤ 1` for the sup norm on `ℝ × ℝ`) and `Frozen T` (zero at `ε = 0` for `t ∈ [0,T]`), then the
fourth power of the trace, and of each of its iterated spatial directional derivatives, has
Lebesgue integral over `ℝ²` at most `C ε²`, uniformly for `ε ∈ (0,1]` and `t ∈ [0,T]`. The bound
combines `|f| ≤ C ε` (`uniform`) with the fact that the trace is supported in the square
`rectangle ε` of area `4/ε²`. It is applied in `Proof/Physical.lean` (`Flow.all_residuals`) to
the three residual profiles `errorX`, `errorY`, `errorH` of a `Flow`.

## Main definitions

* `spatial`: iterated directional derivatives of a function on the plane.
* `jets`: the corresponding iterated derivatives `D (axis v)` of a profile.

## Main results

* `spatial_jets`: spatial derivatives of the trace are traces of the profile derivatives.
* `fourth_power`: the `C ε²` bound for the trace of a nice frozen profile.
* `all_orders`: the same bound for every iterated spatial derivative of the trace.
-/

namespace BoussinesqWholePlane.Slow
open Set Filter Topology ContDiff MeasureTheory
noncomputable section

variable {L T : ℝ} {f : Scalar}

/-- Chain rule for the physical trace of a profile. If `f` is `Nice L`, then for all `ε`, `t`, `x`
and every axis `d` the function `u ↦ f (eval ε (t + u d.dt) (x + u d.dx))` has derivative
`D d f (eval ε t x)` at `u = 0`: differentiating the trace `(t,x) ↦ f (ε,t,x,εx)` along `d` is
evaluating the profile derivative `D d f`, which moves the slow variable at speed `ε d.dx`. -/
theorem derivative_eval (h : Nice L f) (ε t : ℝ) (x : Pt) (d : Axis) :
    HasDerivAt (fun u : ℝ => f (eval ε (t+u*d.dt) (x+u • d.dx)))
      (D d f (eval ε t x)) 0 := by
  apply (line h.smooth d (eval ε t x)).congr_of_eventuallyEq
  refine Eventually.of_forall (fun u => ?_)
  simp [eval,path,Prod.mk_add_mk,smul_add,smul_comm ε u]

/-- Iterated directional derivatives of a function `g` on the plane `Pt = ℝ × ℝ`:
`spatial [] g = g` and `spatial (v :: vs) g x` is the derivative at `u = 0` of
`u ↦ spatial vs g (x + u • v)`, so that `spatial [v₁,…,vₙ] g = ∂_{v₁} ⋯ ∂_{vₙ} g` with the head of
the list applied last. It uses `deriv`, hence the value is `0` wherever that derivative does not
exist. In this file `g` is the trace `x ↦ f (eval ε t x)` at fixed `ε` and `t`. -/
def spatial : List Pt → (Pt → ℝ) → (Pt → ℝ)
  | [], g => g
  | v::vs,g => fun x => deriv (fun u : ℝ => spatial vs g (x+u • v)) 0

/-- Iterated profile derivatives matching `spatial`: `jets [] f = f` and
`jets (v :: vs) f = D (axis v) (jets vs f)`, where `D (axis v)` differentiates a profile at
`(ε,t,x,X)` in the direction `(0,0,v,ε • v)`, i.e. the fast derivative along `v` plus `ε` times
the slow derivative along `v`, with no time component. -/
def jets : List Pt → Scalar → Scalar
  | [], f => f
  | v::vs,f => D (axis v) (jets vs f)

/-- If `f` is `Nice L` then so is `jets vs f` for every list of directions `vs`: smoothness, fast
`L`-periodicity and vanishing for `‖X‖ > 1` survive the iterated derivatives. -/
theorem nice_jets (h : Nice L f) (vs : List Pt) : Nice L (jets vs f) := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact ih.diff _

/-- If `f` is `Nice L` and `Frozen T` (it vanishes at `ε = 0` for all `t ∈ [0,T]` and all `x`,
`X`), then `jets vs f` is `Frozen T` for every list of directions `vs`. -/
theorem frozen_jets (h : Nice L f) (b : Frozen T f) (vs : List Pt) : Frozen T (jets vs f) := by
  induction vs with
  | nil => exact b
  | cons v vs ih => exact ih.diff (nice_jets h _) _

/-- For `f` that is `Nice L` and all `ε`, `t`, `vs`, the iterated spatial derivative `spatial vs`
of the trace `x ↦ f (eval ε t x)` is the trace `x ↦ jets vs f (eval ε t x)` of the iterated
profile derivative. -/
theorem spatial_jets (h : Nice L f) (ε t : ℝ) (vs : List Pt) :
    spatial vs (fun x => f (eval ε t x)) = fun x => jets vs f (eval ε t x) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    simp only [spatial,ih,jets]
    simpa only [axis,mul_zero,add_zero] using
      (derivative_eval (nice_jets h vs) ε t x (axis v)).deriv

/-- Fourth-power bound for the trace of a nice frozen profile. Let `0 < L`, and let `f` be
`Nice L` and `Frozen T`. Then there is `C > 0` such that for every `ε ∈ (0,1]` and `t ∈ [0,T]`
the function `x ↦ f (eval ε t x) ^ 4` is Lebesgue integrable on `ℝ²` with integral at most
`C ε²`. Indeed `|f| ≤ C₀ ε` by `uniform` and the trace vanishes off `rectangle ε`, of area
`4/ε²`, which gives `C = 4 C₀⁴`. -/
theorem fourth_power (l : 0 < L) (h : Nice L f) (b : Frozen T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun x => f (eval ε t x)^4) ∧ (∫ x, f (eval ε t x)^4) ≤ C*ε^2 := by
  obtain ⟨C,cp,k⟩ := uniform l h b
  refine ⟨4*C^4,by positivity,?_⟩
  intro ε he t ht
  have ep := he.1
  have m : MeasurableSet (rectangle ε) := measurableSet_Icc.prod measurableSet_Icc
  have j : Integrable ((rectangle ε).indicator (fun _ => (C*ε)^4)) :=
    (integrable_indicator_iff m).mpr <| integrableOn_const
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
  have hn : ∀ᵐ x, 0 ≤ f (eval ε t x)^4 := Eventually.of_forall fun _ => by positivity
  have hi : ∀ᵐ x, f (eval ε t x)^4 ≤ (rectangle ε).indicator (fun _ => (C*ε)^4) x := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ rectangle ε
    · rw [indicator_of_mem hx]
      have a := pow_le_pow_left₀ (abs_nonneg _) (k ε ⟨ep.le,he.2⟩ t ht x (ε • x)) 4
      rw [Even.pow_abs (by decide : Even 4)] at a
      exact a
    · rw [indicator_of_notMem hx,supported h ep _ _ hx]; norm_num
  have c : Continuous (fun x => f (eval ε t x)^4) :=
    (h.smooth.continuous.comp (show Continuous (eval ε t) by unfold eval; fun_prop)).pow 4
  refine ⟨j.mono_nonneg c.aestronglyMeasurable hn hi, (integral_mono_of_nonneg hn j hi).trans ?_⟩
  rw [integral_indicator_const _ m, rectangle_vol ep,smul_eq_mul]
  apply le_of_eq
  field_simp

/-- Fourth-power bound for all spatial derivatives of the trace. Let `0 < L`, let `f` be
`Nice L` and `Frozen T`, and let `vs` be a list of directions in the plane. Then there is `C > 0`
(depending on `vs`) such that for every `ε ∈ (0,1]` and `t ∈ [0,T]` the fourth power of
`spatial vs (fun z => f (eval ε t z))` is Lebesgue integrable on `ℝ²` with integral at most
`C ε²`. This is `fourth_power` applied to `jets vs f`; it is applied to the residual profiles
`errorX`, `errorY`, `errorH` in `Flow.all_residuals`. -/
theorem all_orders (l : 0 < L) (h : Nice L f) (b : Frozen T f) (vs : List Pt) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun x => (spatial vs (fun z => f (eval ε t z)) x)^4) ∧
      (∫ x, (spatial vs (fun z => f (eval ε t z)) x)^4) ≤ C*ε^2 := by
  simp only [spatial_jets h]
  exact fourth_power l (nice_jets h vs) (frozen_jets h b vs)

end
end BoussinesqWholePlane.Slow
