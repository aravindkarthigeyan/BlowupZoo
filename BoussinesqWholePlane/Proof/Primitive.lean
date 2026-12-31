/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiEnergy

/-! # Dirichlet curves parametrized by their continuous accelerations

A continuous path `x : [0,T] → V` in a Banach space is regarded as an acceleration. This module
builds, by two successive integrations and the subtraction of a linear correction, a
curve `pos` with `pos'' = x` on `[0,T]` and Dirichlet conditions `pos 0 = pos T = 0`, together
with its velocity `vel = pos'`. Explicitly, with `A x t = ∫₀ᵗ x`,

* `vel x t = A x t - shift x`,
* `pos x t = A (A x) t - t • shift x`, where `shift x = T⁻¹ • A (A x) T`.

Only the definitions, their continuity and their linearity in `x` are established here. That
`(pos, vel, x)` is a `Curve` in the sense of `Proof.JacobiEnergy` (the derivative relations and
the two boundary conditions) and the norm bounds are proved in `Proof.Dirichlet`. Together with
`Proof.JacobiData` and `Proof.Dirichlet` this supports the Hilbert-space estimate of the
companion (Section 5.1, page 17), where the acceleration `x = v''` is taken as the unknown and
`pos`, `vel` are the operators written there `D₀ x = I²x - t (I²x)(S)/S` and
`D₁ x = I x - (I²x)(S)/S`, with `I f t = ∫₀ᵗ f` and final time `S` (here `T`).

## Main definitions

* `Path T V`: continuous maps `[0,T] → V` with the sup norm.
* `extend`: extension of a path to all of `ℝ`, constant outside `[0,T]`.
* `anti`: the primitive `t ↦ ∫₀ᵗ x` of the extended path, defined for all real `t`.
* `integrate`: the primitive as a continuous linear operator on `Path T V`.
* `shift`, `pos`, `vel`: the constant correction `T⁻¹ • ∫₀ᵀ ∫₀ˢ x`, and the position and
  velocity of the Dirichlet curve with acceleration `x`.

Throughout, `T` is a real number with `ht : 0 < T` (an explicit argument of every declaration
that uses it), and `V` is a normed group, from `anti` onwards a real Banach space.
-/
namespace BoussinesqWholePlane.Endpoint
open Set MeasureTheory
noncomputable section

/-- The space of continuous paths `[0,T] → V`, as the bundled continuous maps on the compact
interval `Icc 0 T`; when `V` is normed it carries the sup norm `‖x‖ = sup_{t ∈ [0,T]} ‖x t‖`. -/
abbrev Path (T : ℝ) (V : Type*) [TopologicalSpace V] := C(↥(Icc (0:ℝ) T), V)

variable {V : Type*} [NormedAddCommGroup V]
variable {T : ℝ} (ht : 0 < T)

/-- Extension of a path `x : [0,T] → V` to a function on all of `ℝ`, constant outside the
interval: `extend ht x t = x (max 0 (min T t))`, so it equals `x 0` for `t ≤ 0` and `x T` for
`t ≥ T`. Requires `0 < T`. -/
def extend (x : Path T V) : ℝ → V := IccExtend ht.le x

/-- For `0 < T`, the constant extension `extend ht x` of a continuous path `x : [0,T] → V` is
continuous on `ℝ`. -/
theorem extend_c (x : Path T V) : Continuous (extend ht x) :=
  x.continuous.comp continuous_projIcc

/-- For `0 < T` and `t ∈ [0,T]`, the extension agrees with the path: `extend ht x t = x t`. -/
theorem extend_eq (x : Path T V) (t : ℝ) (hx : t ∈ Icc (0:ℝ) T) :
    extend ht x t = x ⟨t,hx⟩ := IccExtend_of_mem ht.le x hx

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- The primitive of a path `x : [0,T] → V`, normalized to vanish at `t = 0`:
`anti ht x t = ∫₀ᵗ extend ht x u du` (Bochner interval integral in the real Banach space `V`),
defined for every real `t`; for `t ∈ [0,T]` it is `∫₀ᵗ x`. Requires `0 < T`. -/
def anti (x : Path T V) (t : ℝ) : V := ∫ u in (0:ℝ)..t, extend ht x u

/-- Fundamental theorem of calculus for `anti`: for `0 < T`, a continuous path `x : [0,T] → V`
in a real Banach space and every real `t`, the primitive `anti ht x` has derivative
`extend ht x t` at `t` (which is `x t` when `t ∈ [0,T]`). -/
theorem anti_d (x : Path T V) (t : ℝ) : HasDerivAt (anti ht x) (extend ht x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((extend_c ht x).intervalIntegrable 0 t)
    ((extend_c ht x).stronglyMeasurableAtFilter _ _) (extend_c ht x).continuousAt

/-- For `0 < T` and a path `x` in a real Banach space, the primitive `anti ht x` is continuous
on `ℝ`. -/
theorem anti_c (x : Path T V) : Continuous (anti ht x) :=
  continuous_iff_continuousAt.mpr fun t => (anti_d ht x t).continuousAt

/-- The primitive as a linear map on paths: `intPath ht x` is the restriction to `[0,T]` of
`t ↦ ∫₀ᵗ x`, for `0 < T` and `V` a real Banach space. Continuity is added in `integrate`. -/
def intPath : Path T V →ₗ[ℝ] Path T V where
  toFun x := ⟨fun t => anti ht x t, (anti_c ht x).comp continuous_subtypeVal⟩
  map_add' x y := by
    ext t
    exact intervalIntegral.integral_add ((extend_c ht x).intervalIntegrable _ _)
      ((extend_c ht y).intervalIntegrable _ _)
  map_smul' c x := by
    ext t
    exact intervalIntegral.integral_smul c (extend ht x)

/-- The integration operator `x ↦ (t ↦ ∫₀ᵗ x)` as a continuous linear map on `Path T V` with
the sup norm, for `0 < T` and `V` a real Banach space. It is built from `intPath` using the
pointwise bound `‖∫₀ᵗ x‖ ≤ T * ‖x‖` for `t ∈ [0,T]`. -/
def integrate : Path T V →L[ℝ] Path T V :=
  (intPath ht).mkContinuous T (by
    intro x
    apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ T*‖x‖)).mpr
    intro t
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t.val)
      (f:=extend ht x) (C:=‖x‖) fun _ _ => x.norm_coe_le_norm _).trans
    rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]
    exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg x))

/-- For `0 < T`, a path `x` in a real Banach space and `t ∈ [0,T]`, the value of the integration
operator is the primitive: `integrate ht x t = anti ht x t = ∫₀ᵗ x` (true by definition). -/
theorem integrated (x : Path T V) (t : Icc (0:ℝ) T) :
    integrate ht x t = anti ht x t := rfl

/-- The value at `T` of the double primitive divided by `T`, i.e. the mean over `[0,T]` of the
primitive: `shift ht x = T⁻¹ • ∫₀ᵀ (∫₀ˢ x) ds`, as a continuous linear map `Path T V → V` (for
`0 < T`, `V` a real Banach space). It is the constant subtracted from the velocity in `vel`,
which makes the position defined by `pos` vanish at `t = T`. -/
def shift : Path T V →L[ℝ] V :=
  T⁻¹ • (ContinuousMap.evalCLM ℝ (⟨T,ht.le,le_rfl⟩ : ↥(Icc (0:ℝ) T))).comp
    ((integrate ht).comp (integrate ht))

/-- Position of the Dirichlet curve with acceleration `x`:
`pos ht x t = ∫₀ᵗ (∫₀ˢ x) ds - t • shift ht x`, for `0 < T`, a path `x : [0,T] → V` in a real
Banach space and every real `t` (the outer integrand being extended constantly outside
`[0,T]`). It vanishes at `t = 0` and `t = T`, and at each `t ∈ [0,T]` it has derivative
`vel ht x t`; these facts are proved in `realize` of `Proof.Dirichlet`. -/
def pos (x : Path T V) (t : ℝ) := anti ht (integrate ht x) t - t • shift ht x
/-- Velocity of the Dirichlet curve with acceleration `x`:
`vel ht x t = ∫₀ᵗ x - shift ht x`, for `0 < T`, a path `x : [0,T] → V` in a real Banach space
and every real `t` (with `x` extended constantly outside `[0,T]`). By `anti_d` its derivative at
`t` is `extend ht x t`, which is `x t` for `t ∈ [0,T]`. -/
def vel (x : Path T V) (t : ℝ) := anti ht x t - shift ht x

/-- For `0 < T` and a path `x` in a real Banach space, the position `pos ht x` is continuous
on `ℝ`. -/
theorem pos_c (x : Path T V) : Continuous (pos ht x) :=
  (anti_c _ _).sub (continuous_id.smul continuous_const)

/-- For `0 < T` and a path `x` in a real Banach space, the velocity `vel ht x` is continuous
on `ℝ`. -/
theorem vel_c (x : Path T V) : Continuous (vel ht x) := (anti_c _ _).sub continuous_const

/-- The position is additive in the acceleration at times of the interval: for `0 < T`, paths
`x`, `y` in a real Banach space and `t ∈ [0,T]`, `pos ht (x + y) t = pos ht x t + pos ht y t`. -/
theorem pos_add (x y : Path T V) (t : Icc (0:ℝ) T) :
    pos ht (x+y) t = pos ht x t + pos ht y t := by
  simp only [pos,← integrated, map_add,_root_.add_apply,smul_add]; abel

/-- The velocity is additive in the acceleration at times of the interval: for `0 < T`, paths
`x`, `y` in a real Banach space and `t ∈ [0,T]`, `vel ht (x + y) t = vel ht x t + vel ht y t`. -/
theorem vel_add (x y : Path T V) (t : Icc (0:ℝ) T) :
    vel ht (x+y) t = vel ht x t + vel ht y t := by
  simp only [vel,← integrated, map_add,_root_.add_apply]; abel

/-- The position is homogeneous in the acceleration at times of the interval: for `0 < T`, real
`c`, a path `x` in a real Banach space and `t ∈ [0,T]`, `pos ht (c • x) t = c • pos ht x t`. -/
theorem pos_smul (c : ℝ) (x : Path T V) (t : Icc (0:ℝ) T) :
    pos ht (c • x) t = c • pos ht x t := by
  simp only [pos,← integrated,map_smul,_root_.smul_apply,smul_sub]
  rw [smul_comm (↑t:ℝ) c]

/-- The velocity is homogeneous in the acceleration at times of the interval: for `0 < T`, real
`c`, a path `x` in a real Banach space and `t ∈ [0,T]`, `vel ht (c • x) t = c • vel ht x t`. -/
theorem vel_smul (c : ℝ) (x : Path T V) (t : Icc (0:ℝ) T) :
    vel ht (c • x) t = c • vel ht x t := by
  simp only [vel,← integrated,map_smul,_root_.smul_apply,smul_sub]

end
end BoussinesqWholePlane.Endpoint
