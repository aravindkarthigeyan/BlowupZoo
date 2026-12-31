/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib
import PDE.Analysis.Operator.MethodOfContinuity

/-!
# Method of continuity with a uniform estimate on a Banach space

Let `X` be a real Banach space and `A : X → X` a bounded linear operator. If every operator on
the segment `(1 - s)·Id + s·A`, `s ∈ [0, 1]`, satisfies the same a priori bound
`‖x‖ ≤ K ‖((1 - s)·Id + s·A) x‖`, then `A` is invertible in the Banach algebra of bounded
operators on `X`. This is the classical method of continuity: invertibility is propagated from
`s = 0` (the identity) to `s = 1`. The proof applies the PDEAtlas theorem
`PDE.Analysis.Operator.bijective_of_uniform_bound_on_segment`, which shows by a contraction argument
that surjectivity is locally constant along the segment.

In this library the theorem is applied once, in `Proof/JacobiOperator.lean`
(`Data.unit_operator`), to the Jacobi operator `Data.operator` on the space of continuous paths
`C([0,T], V)`, with constant `74 K¹²` supplied by the a priori estimate `Data.norm_est`. It is
the abstract form of the last paragraph of the companion subsection "Coercivity and
surjectivity" (`jacobi.tex`): subdivide the parameter interval into `N > 74 K¹² ‖𝒜 - Id‖` equal
steps and pass from each point to the next by a Neumann series, starting from the identity. The
PDEAtlas theorem uses connectedness of the parameter interval in place of this subdivision.

## Main definitions

* `interpolate`: the segment `s ↦ (1 - s)·Id + s·A` from the identity to `A`.

## Main results

* `perturb`: an operator close enough to an invertible operator that is bounded below is
  invertible.
* `continuation`: a uniform lower bound along the segment from the identity to `A` makes `A`
  invertible.
-/
namespace BoussinesqWholePlane.Endpoint
open Set
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The affine interpolation `(1 - s)·Id + s·A` between the identity (at `s = 0`) and the bounded
linear operator `A` (at `s = 1`) on the real Banach space `X`; it is defined for every real `s`,
not only for `s ∈ [0, 1]`. -/
def interpolate (A : X →L[ℝ] X) (s : ℝ) : X →L[ℝ] X :=
  (1-s) • 1 + s • A

/-- Stability of invertibility under small perturbations, with the smallness measured against a
lower bound: let `A`, `B` be bounded linear operators on the real Banach space `X` and `K ≥ 0`.
If `A` is invertible (a unit of the algebra of bounded operators), `‖x‖ ≤ K ‖A x‖` for all `x`
(so that `‖A⁻¹‖ ≤ K`) and `‖A - B‖ K < 1`, then `B` is invertible. Surjectivity is the
PDEAtlas theorem `surjective_of_uniform_bound_of_norm_sub_mul_lt_one`. This is the single step of
the companion's subdivision argument; `continuation` does not use it. -/
lemma perturb {A B : X →L[ℝ] X} {K : ℝ}
    (hk : 0 ≤ K) (a : IsUnit A) (est : ∀ x, ‖x‖ ≤ K * ‖A x‖)
    (near : ‖A-B‖*K < 1) : IsUnit B := by
  have small : K*‖B-A‖ < 1 := by rwa [mul_comm,norm_sub_rev]
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(injective_iff_map_eq_zero B).mpr fun x hx => ?_,
      PDE.Analysis.Operator.surjective_of_uniform_bound_of_norm_sub_mul_lt_one A B
        (C:=⟨K,hk⟩) est (ContinuousLinearMap.isUnit_iff_bijective.mp a).2 small⟩
  have e : ‖x‖ ≤ ‖A-B‖*K*‖x‖ := by
    have h := (A-B).le_opNorm x
    rw [sub_apply,hx,sub_zero] at h
    nlinarith [est x,mul_le_mul_of_nonneg_left h hk]
  by_contra n
  nlinarith [norm_pos_iff.mpr n]

/-- Method of continuity: let `A` be a bounded linear operator on the real Banach space `X` and
`K ≥ 0`. If `‖x‖ ≤ K ‖((1 - s)·Id + s·A) x‖` for all `s ∈ [0, 1]` and all `x ∈ X`, then `A` is
invertible, i.e. a unit of the algebra of bounded linear operators on `X` (bijective with bounded
inverse). No smallness of `‖Id - A‖` is assumed; only the uniform a priori bound along the
segment `interpolate A s` is needed. -/
theorem continuation {A : X →L[ℝ] X} {K : ℝ} (hk : 0 ≤ K)
    (est : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ K * ‖interpolate A s x‖) :
    IsUnit A :=
  ContinuousLinearMap.isUnit_iff_bijective.mpr
    (PDE.Analysis.Operator.bijective_of_uniform_bound_on_segment 1 A (C:=⟨K,hk⟩) est
      Function.surjective_id)

end
end BoussinesqWholePlane.Endpoint
