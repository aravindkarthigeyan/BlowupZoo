/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Continuation
import BoussinesqWholePlane.Proof.Dirichlet
import BoussinesqWholePlane.Proof.JacobiEstimate

/-!
# The Jacobi operator on acceleration paths and its invertibility

This module turns the two-endpoint (Dirichlet) problem for the projected Jacobi equation
`F*(F v)'' - C* F v = q`, `v(0) = v(T) = 0`, into a bounded operator equation on the Banach
space `Path T V = C([0,T], V)` (sup norm) and solves it. The unknown is the acceleration
`x = v''`; position and velocity are recovered as `v = pos x` and `v' = vel x`
(`Proof/Primitive.lean`, `Proof/Dirichlet.lean`), so that the equation reads `𝒜 x = q` with
`𝒜 x = F*(F'' v + 2 F' v' + F x) - C* F v`. Here `V`, `E` are real Hilbert spaces, the
coefficients `F, F', F'', C : ℝ → (V →L[ℝ] E)` are packaged in `Data V E T K`
(`Proof/JacobiData.lean`, where `F'`, `F''` are the fields `G`, `H`), and `*` is the Hilbert
adjoint at the given time. The a priori estimate `Data.estimate` of `Proof/JacobiEstimate.lean`
holds along the whole segment `(1 - s)·Id + s·𝒜`, `s ∈ [0,1]`, and the method of continuity
(`continuation` in `Proof/Continuation.lean`) then gives invertibility of `𝒜`.

It formalizes the invertibility step in the proof of the companion's Theorem 5.1 "Projected
Jacobi equation" (Section 5 "A two-endpoint inverse": the operator equation (5.2) on page 17 and
the continuation argument closing Section 5.2 "Coercivity and surjectivity" on page 18).

## Main definitions

* `action`: pointwise application `x ↦ (t ↦ A t (x t))` of a time-dependent bounded operator, as
  a bounded linear map between path spaces.
* `adjAction`: the same for the pointwise Hilbert adjoints `t ↦ (A t)*`.
* `Data.operator`: the Jacobi operator `𝒜` on `Path T V`.

## Main results

* `Data.norm_est`: `‖x‖ ≤ 74 K¹² ‖((1 - s)·Id + s·𝒜) x‖` for `s ∈ [0,1]`.
* `Data.unit_operator`: `𝒜` is invertible in the algebra of bounded operators on `Path T V`.
* `Data.solve`: for every continuous right-hand side `g` there is a unique acceleration path
  solving the Jacobi equation pointwise on `[0,T]`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T K : ℝ}

/-- Pointwise action of a time-dependent operator on paths. Let `V`, `E` be real inner product
spaces, `A : ℝ → (V →L[ℝ] E)` continuous in operator norm with `‖A t‖ ≤ K` for `t ∈ [0,T]`, and
`0 ≤ K`. Then `action A c b h` is the bounded linear map
`C([0,T], V) → C([0,T], E)`, `x ↦ (t ↦ A t (x t))`; it is constructed with the bound `K` on its
operator norm with respect to the sup norms. -/
def action (A : ℝ → V →L[ℝ] E) (c : Continuous A) (b : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K)
    (h : 0 ≤ K) : Path T V →L[ℝ] Path T E :=
  (show Path T V →ₗ[ℝ] Path T E from
    { toFun := fun x => ⟨fun t => A t (x t), (c.comp continuous_subtypeVal).clm_apply x.continuous⟩
      map_add' := fun x y => ContinuousMap.ext (fun t => map_add (A t) (x t) (y t))
      map_smul' := fun r x => ContinuousMap.ext (fun t => map_smul (A t) r (x t)) }).mkContinuous
    K (by
      intro x
      apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ K*‖x‖)).mpr
      intro t
      exact ((A t).le_opNorm _).trans
        (mul_le_mul (b _ t.property) (x.norm_coe_le_norm t) (norm_nonneg _) h))

variable [CompleteSpace V] [CompleteSpace E]

/-- Pointwise action of the adjoints. For real Hilbert spaces `V`, `E` and
`A : ℝ → (V →L[ℝ] E)` continuous in operator norm with `‖A t‖ ≤ K` on `[0,T]`, `0 ≤ K`,
`adjAction A c b h` is the bounded linear map `C([0,T], E) → C([0,T], V)`,
`y ↦ (t ↦ (A t)* (y t))`, where `(A t)*` is the Hilbert adjoint; it is `action` applied to
`t ↦ (A t)*`, which satisfies the same continuity and norm bound. -/
def adjAction (A : ℝ → V →L[ℝ] E) (c : Continuous A) (b : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K)
    (h : 0 ≤ K) : Path T E →L[ℝ] Path T V :=
  action (fun t => adjoint (A t)) (adjoint.continuous.comp c)
    (fun t ht => by rw [adjoint.norm_map]; exact b _ ht) h

namespace Data
variable (d : Data V E T K)

/-- The Jacobi operator `𝒜` of the data `d : Data V E T K` (`V`, `E` real Hilbert spaces), as a
bounded linear operator on the acceleration paths `C([0,T], V)`. Writing `v = pos x` and
`v' = vel x` for the position and velocity of the Dirichlet curve with acceleration `x` (so
`v'' = x` and `v(0) = v(T) = 0`), it is
`(𝒜 x)(t) = F(t)* (H(t) v(t) + 2 G(t) v'(t) + F(t) x(t)) - C(t)* (F(t) v(t))`,
where `G = F'`, `H = F''` on `[0,T]`; that is, `𝒜 x = F*(F v)'' - C* F v`, the left-hand side
of the projected Jacobi equation. It is assembled from `action`, `adjAction`, `position` and
`velocity`, using the common bound `K ≥ 1` on `F`, `G`, `H`, `C`. -/
def operator : Path T V →L[ℝ] Path T V :=
  let k := zero_le_one.trans d.one
  let f := action d.F d.cF d.bF k
  let g := (action d.G d.cG d.bG k).comp (velocity d.time)
  let h := (action d.H d.cH d.bH k).comp (Endpoint.position d.time)
  (adjAction d.F d.cF d.bF k).comp (h+g+(g+f)) -
    (adjAction d.C d.cC d.bC k).comp (f.comp (Endpoint.position d.time))

/-- Pointwise formula for the Jacobi operator: for every path `x` and `t ∈ [0,T]`,
`(d.operator x)(t) = d.value t (pos x t) (vel x t) (x t)`, i.e. the Jacobi expression
`F* (H v + 2 G v' + F x) - C* F v` at time `t` evaluated on the position, velocity and
acceleration of the Dirichlet curve of `x`. Holds by definition. -/
lemma operator_apply (x : Path T V) (t : Icc (0:ℝ) T) :
    d.operator x t = d.value t (pos d.time x t) (vel d.time x t) (x t) := rfl

/-- Pointwise formula along the continuation segment: for every real `s`, path `x` and
`t ∈ [0,T]`, `(((1 - s)·Id + s·𝒜) x)(t) = d.blend s t (pos x t) (vel x t) (x t)`, where
`𝒜 = d.operator` and `d.blend s t x y z = (1 - s) z + s · d.value t x y z`. Holds by
definition. -/
lemma interpolated (s : ℝ) (x : Path T V) (t : Icc (0:ℝ) T) :
    interpolate d.operator s x t =
      d.blend s t (pos d.time x t) (vel d.time x t) (x t) := rfl

/-- Uniform a priori estimate along the continuation segment: for data `d : Data V E T K`,
every `s ∈ [0,1]` and every path `x ∈ C([0,T], V)`,
`‖x‖ ≤ 74 K¹² ‖((1 - s)·Id + s·𝒜) x‖` in the sup norm, where `𝒜 = d.operator`. This is
`Data.estimate` applied to the Dirichlet curve of acceleration `x` (`realize`), and is the
hypothesis of the method of continuity. -/
lemma norm_est (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Path T V) :
    ‖x‖ ≤ 74*K^12*‖interpolate d.operator s x‖ := by
  have e (t) (h : t ∈ Icc 0 T) :
      ‖d.blend s t (pos d.time x t) (vel d.time x t) (extend d.time x t)‖ ≤
      ‖interpolate d.operator s x‖ := by
    rw [extend_eq d.time _ _ h]
    exact (interpolate d.operator s x).norm_coe_le_norm ⟨t,h⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have p := d.estimate (realize d.time x) hs (norm_nonneg _) e t t.property
  rwa [extend_eq d.time x t t.property] at p

/-- The Jacobi operator `d.operator` of data `d : Data V E T K` on real Hilbert spaces is
invertible: it is a unit of the algebra of bounded linear operators on `C([0,T], V)`. Proved by
the method of continuity (`continuation`) from the estimate `norm_est` with constant
`74 K¹²`. The parameter-dependent inversion of `Proof/JacobiParam.lean` and
`Proof/JacobiGevrey.lean` uses this invertibility fibre by fibre. -/
theorem unit_operator : IsUnit d.operator :=
  continuation (K:=74*K^12) (by positivity) d.norm_est

/-- Unique solvability of the two-endpoint Jacobi problem in terms of the acceleration: for data
`d : Data V E T K` on real Hilbert spaces and every continuous `g : [0,T] → V` there is exactly
one continuous `x : [0,T] → V` such that for all `t ∈ [0,T]`
`F(t)* (H(t) v(t) + 2 G(t) v'(t) + F(t) x(t)) - C(t)* (F(t) v(t)) = g(t)`,
where `v = pos x`, `v' = vel x` are the position and velocity of the curve with acceleration
`x` vanishing at `0` and `T`. -/
theorem solve (g : Path T V) :
    ∃! x : Path T V, ∀ t : Icc (0:ℝ) T,
      d.value t (pos d.time x t) (vel d.time x t) (x t) = g t := by
  obtain ⟨inj,surj⟩ := ContinuousLinearMap.isUnit_iff_bijective.mp d.unit_operator
  obtain ⟨x,e⟩ := surj g
  exact ⟨x,fun t => (d.operator_apply _ _).symm.trans (DFunLike.congr_fun e t),
    fun y hy => inj ((ContinuousMap.ext fun t => (d.operator_apply y t).trans (hy t)).trans e.symm)⟩

end Data
end
end BoussinesqWholePlane.Endpoint
