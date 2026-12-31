/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiBlocks

/-! # Operator-norm bound for the quadratic Jacobi operator

Notation: `Path T X` is `C([0,T]; X)` with the sup norm, and a `Block T V E` is a quadruple
`A = (A 0, A 1, A 2, A 3)` of continuous paths of bounded operators `V → E` between real
Hilbert spaces, normed by the maximum of the four sup norms. `mulPath A` is the pointwise
application operator `x ↦ (t ↦ A t (x t))` and `starPath` takes pointwise adjoints.

This module bounds the bilinear expression `quadratic ht A B` of `JacobiBlocks`,
`(A 0)* ∘ (B 2 ∘ position + 2 • B 1 ∘ velocity + B 0) - (A 3)* ∘ B 0 ∘ position`,
in operator norm on `C([0,T]; V)` by `cost T * ‖A‖ * ‖B‖` with `cost T = 4T² + 4T + 1`.
The bound is what makes `quadratic` a continuous bilinear map of the two blocks (`pair` and
`pair_le` in `JacobiPair`), whose diagonal value is the Jacobi operator of a `Data`
(`diagonal` in `JacobiBlocks`). The companion treats this in "Uniform parameter derivatives"
(p. 19), the page to which the proof map assigns `JacobiBlocks` and `JacobiPair`.

## Main definitions

* `cost`: the constant `4T² + 4T + 1 = (2T + 1)²`.

## Main results

* `mulPath_le`, `mulBlock`, `adjBlock`: pointwise application by a path of operators, by a
  block component, or by the adjoint of a block component, has operator norm at most the
  norm of the path, respectively of the block.
* `pos_norm`, `vel_norm`: the position and velocity operators have norms at most `2T²`, `2T`.
* `quadratic_bound`: `‖quadratic ht A B‖ ≤ cost T * ‖A‖ * ‖B‖`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T K : ℝ}

/-- For a continuous path `A : [0,T] → (V →L[ℝ] E)` of bounded operators between real inner
product spaces, the pointwise application operator `mulPath A : x ↦ (t ↦ A t (x t))` from
`C([0,T]; V)` to `C([0,T]; E)` has operator norm at most the sup norm `‖A‖`. -/
lemma mulPath_le (A : Path T (V →L[ℝ] E)) : ‖mulPath A‖ ≤ ‖A‖ := by
  refine opNorm_le_bound (mulPath A) (norm_nonneg A) ?_
  intro x
  have b := mulPath_bound A x
  rw [one_mul] at b
  exact b

/-- For a block `A` (four continuous paths of operators `V → E`, with the maximum of their sup
norms as norm) and each index `i`, pointwise application by the component `A i` has operator
norm at most `‖A‖`. -/
lemma mulBlock (A : Block T V E) (i : Fin 4) : ‖mulPath (A i)‖ ≤ ‖A‖ :=
  (mulPath_le _).trans (norm_le_pi_norm A i)

variable [CompleteSpace V] [CompleteSpace E]

/-- For a block `A` over real Hilbert spaces `V`, `E` and each index `i`, pointwise application
by the adjoint path `t ↦ (A i t)*`, an operator from `C([0,T]; E)` to `C([0,T]; V)`, has
operator norm at most `‖A‖`. -/
lemma adjBlock (A : Block T V E) (i : Fin 4) : ‖mulPath (starPath (A i))‖ ≤ ‖A‖ := by
  apply (mulPath_le _).trans
  have b := starPath_bound (A i)
  rw [one_mul] at b
  exact b.trans (norm_le_pi_norm A i)

omit [CompleteSpace E] in
/-- For `T > 0` and a real Hilbert space `V`, the position operator on `C([0,T]; V)` with the
sup norm (which sends `x` to the curve `v` with `v'' = x` and `v(0) = v(T) = 0`) has operator
norm at most `2T²`. -/
lemma pos_norm (ht : 0 < T) : ‖position (V:=V) ht‖ ≤ 2*T^2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

omit [CompleteSpace E] in
/-- For `T > 0` and a real Hilbert space `V`, the velocity operator on `C([0,T]; V)` with the
sup norm (the derivative of the position curve, `x ↦ (t ↦ ∫₀ᵗ x - shift x)` with
`shift x = T⁻¹ ∫₀ᵀ ∫₀ˢ x`) has operator norm at most `2T`. -/
lemma vel_norm (ht : 0 < T) : ‖velocity (V:=V) ht‖ ≤ 2*T :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The constant `cost T = 4T² + 4T + 1 = (2T + 1)²` bounding the quadratic Jacobi operator:
`‖quadratic ht A B‖ ≤ cost T * ‖A‖ * ‖B‖` (`quadratic_bound`). It is the sum of
`2T² + 2 * (2T) + 1` from the first term of `quadratic` and `2T²` from the second. -/
def cost (T : ℝ) := 4*T^2 + 4*T + 1

/-- For `T > 0`, real Hilbert spaces `V`, `E` and blocks `A`, `B`, the operator
`quadratic ht A B = (A 0)* ∘ (B 2 ∘ position + 2 • B 1 ∘ velocity + B 0) - (A 3)* ∘ B 0 ∘ position`
on `C([0,T]; V)` (components acting pointwise in time) satisfies
`‖quadratic ht A B‖ ≤ (4T² + 4T + 1) * ‖A‖ * ‖B‖`. This is the bound that makes `quadratic` a
continuous bilinear map of the two blocks (`pair` in `JacobiPair`). -/
theorem quadratic_bound (ht : 0 < T) (A B : Block T V E) :
    ‖quadratic ht A B‖ ≤ cost T * ‖A‖ * ‖B‖ := by
  let f := mulPath (B 0)
  let g := (mulPath (B 1)).comp (velocity ht)
  let h := (mulPath (B 2)).comp (position ht)
  have m : ‖f‖ ≤ ‖B‖ := mulBlock B 0
  have k : ‖g‖ ≤ ‖B‖*(2*T) :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (mulBlock B 1) (vel_norm ht) (norm_nonneg _) (norm_nonneg _))
  have l : ‖h‖ ≤ ‖B‖*(2*T^2) :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul (mulBlock B 2) (pos_norm ht) (norm_nonneg _) (norm_nonneg _))
  have p : ‖f.comp (position ht)‖ ≤ ‖B‖*(2*T^2) :=
    (opNorm_comp_le _ _).trans
      (mul_le_mul m (pos_norm ht) (norm_nonneg _) (norm_nonneg _))
  have s := (norm_add_le (h+g) (g+f)).trans
    (add_le_add ((norm_add_le h g).trans (add_le_add l k))
      ((norm_add_le g f).trans (add_le_add k m)))
  refine (norm_sub_le ((mulPath (starPath (A 0))).comp (h+g+(g+f)))
    ((mulPath (starPath (A 3))).comp (f.comp (position ht)))).trans ?_
  refine (add_le_add ((opNorm_comp_le (mulPath (starPath (A 0))) (h+g+(g+f))).trans
    (mul_le_mul (adjBlock A 0) s (norm_nonneg _) (norm_nonneg _)))
    ((opNorm_comp_le (mulPath (starPath (A 3))) (f.comp (position ht))).trans
    (mul_le_mul (adjBlock A 3) p (norm_nonneg _) (norm_nonneg _)))).trans ?_
  unfold cost
  exact le_of_eq (by ring)

end
end BoussinesqWholePlane.Endpoint
