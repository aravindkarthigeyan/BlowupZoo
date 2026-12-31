/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Primitive

/-! # Recovering position and velocity from a primitive

Let `V` be a real Hilbert space and `T > 0`. A continuous path `x : [0,T] → V`
(`Path T V`, with the sup norm) is regarded as an acceleration. `Proof/Primitive.lean` defines
the mean-corrected primitives

* `vel x t = ∫₀ᵗ x − c` and
* `pos x t = ∫₀ᵗ ∫₀ˢ x − t • c`, where `c = shift x = T⁻¹ ∫₀ᵀ ∫₀ˢ x`,

(with `x` extended to `ℝ` by its endpoint values). This module shows that
`(pos x, vel x, x)` is a Dirichlet curve in the sense of `Endpoint.Curve`
(`Proof/JacobiEnergy.lean`): `pos' = vel` and `vel' = x` on `[0,T]` and `pos` vanishes at both
endpoints. So every continuous acceleration is realized by a curve with zero
boundary values. It also proves the sup-norm bounds `‖vel x t‖ ≤ 2T‖x‖` and `‖pos x t‖ ≤ 2T²‖x‖`
for `t ∈ [0,T]`, and uses them (through `LinearMap.mkContinuous`) to package `x ↦ vel x` and
`x ↦ pos x`, restricted to `[0,T]`, as continuous linear maps of `C([0,T]; V)`. These two maps
enter the definition of the Jacobi operator `Data.operator` in `Proof/JacobiOperator.lean`.

## Main results

* `realize`: `(pos x, vel x, extend x)` is an `Endpoint.Curve` on `[0,T]`.
* `prim_bound`, `integral_bound`, `shift_bound`, `vel_bound`, `pos_bound`: the bounds
  `T‖x‖`, `T‖x‖`, `T‖x‖`, `2T‖x‖`, `2T²‖x‖` (with `‖x‖` the sup norm of `x` on `[0,T]`) for the
  primitive `∫₀ᵗ x` at `t ∈ [0,T]`, the sup norm of `integrate x`, the vector `shift x`, and the
  velocity `vel x t` and position `pos x t` at `t ∈ [0,T]`.

## Main definitions

* `velocity`, `position`: the continuous linear maps `x ↦ vel x` and `x ↦ pos x` on `Path T V`.

Companion: part of the Hilbert-space (Jacobi) estimate, p. 17 of the proof companion.
-/

namespace BoussinesqWholePlane.Endpoint
open Set
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {T : ℝ} (ht : 0 < T)

/-- Every continuous acceleration is realized by a Dirichlet curve: for `T > 0` and a continuous
path `x : [0,T] → V` in a real Hilbert space, the triple `(pos x, vel x, extend x)` satisfies
`Endpoint.Curve T`, i.e. all three are continuous on `ℝ`, `(pos x)' = vel x` and
`(vel x)' = x` at every `t ∈ [0,T]`, and `pos x 0 = pos x T = 0`. Here `extend x` is `x`
extended to `ℝ` by its endpoint values. -/
theorem realize (x : Path T V) :
    Curve T (pos ht x) (vel ht x) (extend ht x) := by
  refine ⟨pos_c ht x,vel_c ht x,extend_c ht x,?_,?_,?_,?_⟩
  · intro t hx
    have v := anti_d ht (integrate ht x) t
    rw [extend_eq ht _ _ hx,integrated] at v
    have u := (hasDerivAt_id' t).smul_const (shift ht x)
    rw [one_smul] at u
    exact v.sub u
  · intro t _
    exact (anti_d ht x t).sub_const _
  · simp [pos,anti]
  · change anti ht (integrate ht x) T - T • (T⁻¹ • anti ht (integrate ht x) T) = 0
    rw [smul_inv_smul₀ ht.ne',sub_self]

omit [CompleteSpace V] in
/-- Pointwise bound for the primitive: for `T > 0`, a continuous path `x : [0,T] → V` in a real
inner product space (completeness of `V` is not assumed) and `t ∈ [0,T]`,
`‖∫₀ᵗ x‖ ≤ T * ‖x‖`, where `∫₀ᵗ x` is `anti x t` and `‖x‖` is the sup norm on `[0,T]`. -/
theorem prim_bound (x : Path T V) (t : Icc (0:ℝ) T) :
    ‖anti ht x t‖ ≤ T * ‖x‖ := by
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (f:=extend ht x)
    (a:=0) (b:=t.val) (C:=‖x‖) fun _ _ => x.norm_coe_le_norm _).trans
    (by rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]
        exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg x))

/-- The integration operator `x ↦ (t ↦ ∫₀ᵗ x)` on `C([0,T]; V)`, for `T > 0` and `V` a
real Hilbert space, satisfies `‖integrate x‖ ≤ T * ‖x‖` in the sup norm. -/
theorem integral_bound (x : Path T V) : ‖integrate ht x‖ ≤ T * ‖x‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr (prim_bound ht x)

/-- The correction vector `shift x = T⁻¹ ∫₀ᵀ ∫₀ˢ x` of a continuous path `x : [0,T] → V` in a
real Hilbert space, `T > 0`, has norm at most `T * ‖x‖` (sup norm of `x`). -/
theorem shift_bound (x : Path T V) : ‖shift ht x‖ ≤ T * ‖x‖ := by
  let t : Icc (0:ℝ) T := ⟨T,ht.le,le_rfl⟩
  change ‖(T⁻¹) • anti ht (integrate ht x) t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ T⁻¹),inv_mul_le_iff₀ ht]
  exact (prim_bound ht _ _).trans (mul_le_mul_of_nonneg_left (integral_bound ht _) ht.le)

/-- For `T > 0`, a continuous path `x : [0,T] → V` in a real Hilbert space and `t ∈ [0,T]`, the
velocity `vel x t = ∫₀ᵗ x − shift x` satisfies `‖vel x t‖ ≤ 2T * ‖x‖` (sup norm of `x`). -/
theorem vel_bound (x : Path T V) (t : Icc (0:ℝ) T) :
    ‖vel ht x t‖ ≤ (2*T)*‖x‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (prim_bound ht x t) (shift_bound ht x)).trans
    (le_of_eq (by ring)))

/-- For `T > 0`, a continuous path `x : [0,T] → V` in a real Hilbert space and `t ∈ [0,T]`, the
position `pos x t = ∫₀ᵗ ∫₀ˢ x − t • shift x` satisfies `‖pos x t‖ ≤ 2T² * ‖x‖` (sup norm of
`x`). -/
theorem pos_bound (x : Path T V) (t : Icc (0:ℝ) T) :
    ‖pos ht x t‖ ≤ (2*T^2)*‖x‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg t.property.1]
  have a := (prim_bound ht (integrate ht x) t).trans
    (mul_le_mul_of_nonneg_left (integral_bound ht x) ht.le)
  have b := mul_le_mul t.property.2 (shift_bound ht x) (norm_nonneg _) ht.le
  exact (add_le_add a b).trans (le_of_eq (by ring))

/-- The velocity operator: the continuous linear map on `C([0,T]; V)` (`T > 0`, `V` a real
Hilbert space, sup norm) sending an acceleration `x` to the restriction of `vel x` to `[0,T]`,
i.e. `t ↦ ∫₀ᵗ x − shift x`. It is built from the bound `‖vel x‖ ≤ 2T * ‖x‖` of `vel_bound`. -/
def velocity : Path T V →L[ℝ] Path T V :=
  (show Path T V →ₗ[ℝ] Path T V from
    { toFun := fun x => ⟨fun t => vel ht x t, (vel_c ht x).comp continuous_subtypeVal⟩
      map_add' := fun x y => ContinuousMap.ext (vel_add ht x y)
      map_smul' := fun c x => ContinuousMap.ext (vel_smul ht c x) }).mkContinuous
    (2*T) (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr (vel_bound ht x))

/-- The position operator: the continuous linear map on `C([0,T]; V)` (`T > 0`, `V` a real
Hilbert space, sup norm) sending an acceleration `x` to the restriction of `pos x` to `[0,T]`,
i.e. `t ↦ ∫₀ᵗ ∫₀ˢ x − t • shift x`, the curve with second derivative `x` vanishing at `0` and `T`
(`realize`). It is built from the bound `‖pos x‖ ≤ 2T² * ‖x‖` of `pos_bound`. -/
def position : Path T V →L[ℝ] Path T V :=
  (show Path T V →ₗ[ℝ] Path T V from
    { toFun := fun x => ⟨fun t => pos ht x t, (pos_c ht x).comp continuous_subtypeVal⟩
      map_add' := fun x y => ContinuousMap.ext (pos_add ht x y)
      map_smul' := fun c x => ContinuousMap.ext (pos_smul ht c x) }).mkContinuous
    (2*T^2) (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr (pos_bound ht x))

end
end BoussinesqWholePlane.Endpoint
