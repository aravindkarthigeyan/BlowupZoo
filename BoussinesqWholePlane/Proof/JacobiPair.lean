/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiNorm

/-! # The continuous bilinear pairing on paths

The Jacobi operator `Data.operator` of a coefficient datum `d : Data V E T K` depends
quadratically on the coefficient block `d.block = (F, G, H, C)`: it is the diagonal value
`quadratic d.time d.block d.block` of the form `quadratic` of `JacobiBlocks`. This module bundles
that form as a bounded bilinear map `pair` on the Banach space `Block T V E` of coefficient
blocks, with values in the bounded operators on the path space `C([0,T]; V)`, and records its
norm bound `4T² + 4T + 1` (`cost T`, from `quadratic_bound` in `JacobiNorm`).

Throughout, `V` and `E` are real Hilbert spaces, `0 < T`, `Path T V = C([0,T]; V)` carries the
sup norm, and `Block T V E` (four paths of operators `V → E`) carries the maximum of the four
sup norms.

## Main definitions

* `pairLinear`: `quadratic` as an algebraic bilinear map.
* `RCLM`: the type `X →L[ℝ] Y`, with its normed-space arguments made explicit.
* `pair`: `quadratic` as a continuous bilinear map.

## Main results

* `pair_le`: `‖pair‖ ≤ 4T² + 4T + 1`.
* `pair_value`: `pair d.block d.block = d.operator`.

Both results are used by `solution_bound` (`JacobiParam`), together with the invertibility and
inverse bound of `d.operator`, to apply the abstract Gevrey estimate `Gevrey.solve_quadratic` to
the parameter-dependent Jacobi equation; the companion treats this step under "Uniform parameter
derivatives" (p. 19).
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T K : ℝ}
variable [CompleteSpace V] [CompleteSpace E]

/-- The form `quadratic` as an `ℝ`-bilinear map (no continuity yet): for `0 < T` it sends two
coefficient blocks `A, B : Block T V E` (quadruples of continuous paths of bounded operators
`V → E` on `[0,T]`) to the bounded operator `quadratic ht A B` on `C([0,T]; V)`,
`x ↦ A₀* (B₂ (pos x) + 2 B₁ (vel x) + B₀ x) − A₃* (B₀ (pos x))` pointwise in `t`, where `*` is
the adjoint and `pos`, `vel` are the operators `position ht`, `velocity ht`. The content is that
`quadratic ht` is additive and homogeneous in each of its two block arguments. -/
def pairLinear (ht : 0 < T) :
    Block T V E →ₗ[ℝ] Block T V E →ₗ[ℝ] (Path T V →L[ℝ] Path T V) :=
  LinearMap.mk₂ ℝ (quadratic (V:=V) (E:=E) ht)
    (fun A B U => by
      simp only [quadratic,Pi.add_apply,map_add,add_comp]
      abel)
    (fun r A U => by
      simp only [quadratic,Pi.smul_apply,map_smul,smul_comp,smul_sub])
    (fun A U W => by
      simp only [quadratic,Pi.add_apply,map_add,add_comp,comp_add]
      abel)
    (fun r A U => by
      simp only [quadratic,Pi.smul_apply,map_smul,smul_comp,comp_smul,comp_add,smul_add,smul_sub])

/-- The space `X →L[ℝ] Y` of bounded `ℝ`-linear maps between real normed spaces `X` and `Y`,
under a name whose arguments spell out the normed-space instances; it is used to state the types
of nested operator spaces such as that of `pair`. -/
abbrev RCLM (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := X →L[ℝ] Y

/-- The form `quadratic` as a continuous bilinear map: for `0 < T`, `pair ht` is the bounded
bilinear map from `Block T V E × Block T V E` (curried) to the bounded operators on
`C([0,T]; V)` with `pair ht A B = quadratic ht A B`. It is `pairLinear ht` made continuous by
the estimate `‖quadratic ht A B‖ ≤ cost T * ‖A‖ * ‖B‖` of `quadratic_bound`, where
`cost T = 4T² + 4T + 1`. -/
def pair (ht : 0 < T) :
    RCLM (Block T V E) (RCLM (Block T V E) (Path T V →L[ℝ] Path T V)) :=
  lift₂ (X:=Block T V E) (Y:=Block T V E) (Z:=Path T V →L[ℝ] Path T V)
    (pairLinear (V:=V) (E:=E) ht) (cost T) (quadratic_bound (V:=V) (E:=E) ht)

/-- For `0 < T`, the bilinear map `pair ht` has operator norm at most `cost T = 4T² + 4T + 1`,
i.e. `‖pair ht A B‖ ≤ (4T² + 4T + 1) ‖A‖ ‖B‖` for all blocks `A`, `B`. -/
lemma pair_le (ht : 0 < T) : ‖pair (V:=V) (E:=E) ht‖ ≤ cost T :=
  (pair (V:=V) (E:=E) ht).opNorm_le_bound₂ (by unfold cost; positivity)
    (fun x y => quadratic_bound ht x y)

/-- For a coefficient datum `d : Data V E T K` and any proof `ht` of `0 < T`, the diagonal value
of `pair ht` at the coefficient block `d.block = (F, G, H, C)` restricted to `[0,T]` is the
Jacobi operator `d.operator`. This exhibits `d.operator` as a quadratic function of the block,
which is the form required by `Gevrey.solve_quadratic` in `solution_bound`. -/
lemma pair_value (d : Data V E T K) (ht : 0 < T) : pair ht d.block d.block = d.operator :=
  diagonal d

end
end BoussinesqWholePlane.Endpoint
