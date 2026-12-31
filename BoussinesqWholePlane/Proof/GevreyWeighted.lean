/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.GevreyFreeze

/-!
# Uniform Gevrey estimates with a possibly rapidly varying weight

For a smooth family of linear equations `A p (u p) = g p` between normed spaces, parametrised by
`p` in a normed space `P`, this module bounds the parameter derivatives of the solution after it
has been multiplied by a weight operator that is frozen at the base point: the derivatives of
`p ↦ U q (u p)` are estimated at `p = q`, with `q` held fixed inside the weight. Since the weight
is never differentiated, the weights `U q`, `V q` may depend on `q` in an arbitrary (even
discontinuous) way. The bounds are Gevrey bounds of order two, measured by the truncated sums
`Gevrey.size r N a = ∑ n < N, r^n / (n!)² * a n`.

## Main results

* `Gevrey.weighted_inverse`: if the weighted equation at each base point has an inverse of norm at
  most `K` along the solution family, and the coefficient derivative bounds `a` satisfy
  `K * size r N a ≤ 1/2`, then `u` is smooth and the frozen-weight derivatives of `u` have Gevrey
  size at most `2 * K` times that of the frozen-weight derivatives of `g`.

It is applied in `Transverse.scalar_gevrey` (module `ScalarGevrey`) to the parameter dependence of
the solution jet `(y, y', y'')` of a scalar second-order equation on `[0,T]`; there `U q` and `V q`
divide jets and right-hand sides by the positive time weight (`Gauge`) of the datum at `q`, and
`R q` multiplies by it.

Companion: page 29, "Derivatives with a weight frozen at one label".
-/
namespace BoussinesqWholePlane.Gevrey
open ContinuousLinearMap Filter Topology
open scoped ContDiff
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {A : P → X →L[ℝ] Y} {g : P → Y} {u : P → X}

variable {a f : ℕ → ℝ} {K r : ℝ}

/-- Gevrey bound for the solution of a linear equation, with weights frozen at the base point.
Let `P`, `X`, `Y` be real normed spaces with `X` complete, let `A : P → (X →L Y)` and `g : P → Y`
be smooth (`C^∞`), and let `u : P → X` be any map. At each
base point `q` there are weight operators `U q` on `X` and `V q` on `Y` (no regularity in `q`)
and an operator `R q` such that, for all `q`, `i`, `p`:
* `undo`: `R q (U q (u p)) = u p`, so `R q` need only undo `U q` on the solution family;
* `action`: `A p (U q (u p)) = V q (g p)`, the weighted equation;
* `commute`: `A i (U q (u p)) = V q (A i (u p))`, the weights intertwine every `A i` on the family;
* `inv`: some `S : Y →L X` with `‖S‖ ≤ K` satisfies `S (V q (A q (u p))) = U q (u p)` for all `p`.

Let `a`, `f` be nonnegative sequences with `a 0 = 0`, `‖Dⁿ A (p)‖ ≤ a n` for all `p` and `n ≠ 0`,
and `‖Dⁿ (V q ∘ g) (q)‖ ≤ f n` for all `q`, `n`. If `r ≥ 0` and `K * size r N a ≤ 1/2` for every
`N`, then `u` is smooth and there is a nonnegative sequence `w` with
`‖Dⁿ (U q ∘ u) (q)‖ ≤ w n` for all `q`, `n` and `size r N w ≤ 2 * K * size r N f` for every `N`.
Derivatives are taken in `p` with `q` held fixed, so no bounds of any kind on derivatives of the
weights occur. -/
theorem weighted_inverse [CompleteSpace X] (c : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ g)
    (U R : P → X →L[ℝ] X) (V : P → Y →L[ℝ] Y)
    (undo : ∀ q p, R q (U q (u p)) = u p)
    (action : ∀ q p, A p (U q (u p)) = V q (g p))
    (commute : ∀ q i p, A i (U q (u p)) = V q (A i (u p)))
    (inv : ∀ q, ∃ S : Y →L[ℝ] X, ‖S‖ ≤ K ∧ ∀ p, S (V q (A q (u p))) = U q (u p))
    (hr : 0 ≤ r) (zero : a 0=0) (nn : ∀ i, 0 ≤ a i) (np : ∀ i, 0 ≤ f i)
    (ha : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n A p‖ ≤ a n)
    (hf : ∀ q n, ‖iteratedFDeriv ℝ n (⇑(V q) ∘ g) q‖ ≤ f n)
    (small : ∀ N, K * size r N a ≤ 1/2) :
    ContDiff ℝ ∞ u ∧ ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ q n, ‖iteratedFDeriv ℝ n (⇑(U q) ∘ u) q‖ ≤ w n) ∧
      (∀ N, size r N w ≤ 2*K*size r N f) := by
  have d : ContDiff ℝ ∞ u := by
    apply smooth_of_freeze c b
    intro q
    obtain ⟨S,_,h⟩ := inv q
    refine ⟨(R q).comp (S.comp (V q)),?_⟩
    intro p
    rw [comp_apply,comp_apply,sub_apply,map_sub (V q),map_sub (V q),←action q p,commute q p p,
      sub_sub_cancel,h,undo]
  obtain ⟨S,h,_⟩ := inv 0
  have hk := (norm_nonneg S).trans h
  refine ⟨d,envelope K a f,envelope_nn hk zero nn np,?_,
    fun N => envelope_bound hr hk zero nn np N (small N)⟩
  intro q
  obtain ⟨L,t,y⟩ := inv q
  refine frozen_bound c ((V q).contDiff.comp b) ((U q).contDiff.comp d) q L t ?_
    zero nn np ha (hf q)
  intro p
  simp only [Function.comp_apply,sub_apply,action q p,commute q q p,sub_sub_cancel,y]

end
end BoussinesqWholePlane.Gevrey
