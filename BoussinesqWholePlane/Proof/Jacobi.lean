/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-! # Inverting the Jacobi operator

An abstract Lax–Milgram inversion of a weak problem on real Hilbert spaces `V`, `E`. For bounded
linear maps `D, F, C : V → E` the bilinear form `B(v, u) = ⟪D v, D u⟫ + ⟪F v, C u⟫` on `V` is
coercive, `B(v, v) ≥ (5a²/6)‖v‖²`, whenever for all `v` one has the lower bound `a‖v‖ ≤ ‖D v‖`,
the bound `6‖F v‖² ≤ T²‖D v‖²` (hypothesis `time_bound`) and the one-sided bound
`-‖F v‖² ≤ T²⟪F v, C v⟫` (hypothesis `curv`), with `a, T > 0`. Hence the equation
`B(v, u) = ⟪f, u⟫` for all `u` has exactly one solution `v` for each `f : V`, and
`‖v‖ ≤ 6‖f‖/(5a²)`. The operators are abstract: nothing in this file refers to the Boussinesq
flow, and the theorem is not used by name in the other modules of the library.

## Main results

* `jacobi_inverse`: existence, uniqueness and the bound `5a²‖v‖ ≤ 6‖f‖` for the weak problem
  `⟪D v, D u⟫ + ⟪F v, C u⟫ = ⟪f, u⟫` for all `u`.

The inversion of the Jacobi operator acting on continuous accelerations, with Gevrey bounds in
a parameter, is `gevrey_jacobi` in `BoussinesqWholePlane.Proof.JacobiGevrey`.
-/

namespace BoussinesqWholePlane
open ContinuousLinearMap
open scoped RealInnerProductSpace

/-- Unique solvability of a weak problem with a coercive, not necessarily symmetric, form
(Lax–Milgram). Let `V`, `E` be real Hilbert spaces, `D F C : V → E` bounded linear maps and
`a, T > 0`, such that for all `v`: `a‖v‖ ≤ ‖D v‖`, `6‖F v‖² ≤ T²‖D v‖²` and
`-‖F v‖² ≤ T²⟪F v, C v⟫`. Then for every `f : V` there is a `v : V` with
`⟪D v, D u⟫ + ⟪F v, C u⟫ = ⟪f, u⟫` for all `u : V`, with `5a²‖v‖ ≤ 6‖f‖`, and every `y`
solving the same equation for all `u` equals `v`. The proof shows that the form
`B(v, u) = ⟪D v, D u⟫ + ⟪F v, C u⟫` satisfies `6 B(v, v) ≥ 5‖D v‖² ≥ 5a²‖v‖²`. The inversion of
the Jacobi operator on continuous accelerations is `gevrey_jacobi` in
`BoussinesqWholePlane.Proof.JacobiGevrey`. -/
theorem jacobi_inverse {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D F C : V →L[ℝ] E) (a T : ℝ) (ha : 0 < a) (ht : 0 < T)
    (low : ∀ v, a * ‖v‖ ≤ ‖D v‖)
    (time_bound : ∀ v, 6 * ‖F v‖^2 ≤ T^2 * ‖D v‖^2)
    (curv : ∀ v, -‖F v‖^2 ≤ T^2 * ⟪F v,C v⟫) (f : V) :
    ∃ v, (∀ u, ⟪D v,D u⟫ + ⟪F v,C u⟫ = ⟪f,u⟫) ∧
      5*a^2*‖v‖ ≤ 6*‖f‖ ∧
      ∀ y, (∀ u, ⟪D y,D u⟫ + ⟪F y,C u⟫ = ⟪f,u⟫) → y = v := by
  let L := (adjoint D).comp D + (adjoint C).comp F
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp L
  have eq (v u : V) : B v u = ⟪D v,D u⟫ + ⟪F v,C u⟫ := by
    change ⟪adjoint D (D v) + adjoint C (F v),u⟫ = _
    rw [inner_add_left,adjoint_inner_left,adjoint_inner_left]
  have b (v : V) : 5*a^2*‖v‖*‖v‖ ≤ 6*B v v := by
    rw [eq,real_inner_self_eq_norm_sq]
    have c : 5*‖D v‖^2 ≤ 6*(‖D v‖^2+⟪F v,C v⟫) := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      linarith [curv v,time_bound v]
    linarith [pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg v)) (low v) 2]
  have co : IsCoercive B := ⟨5*a^2/6,by positivity,fun v => by linarith [b v]⟩
  let R := co.continuousLinearEquivOfBilin
  let v := R.symm f
  have sol (u : V) : B v u = ⟪f,u⟫ := by
    rw [←co.continuousLinearEquivOfBilin_apply]
    exact congrArg (fun z => ⟪z,u⟫) (R.apply_symm_apply f)
  refine ⟨v,fun u => (eq v u).symm.trans (sol u),?_,?_⟩
  · by_cases h : v=0
    · rw [h,norm_zero,mul_zero]; positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
    have t := (le_abs_self _).trans (abs_real_inner_le_norm f v)
    linarith [b v,sol v]
  · intro y hy
    apply R.injective
    apply ext_inner_right ℝ
    intro u
    unfold R
    rw [co.continuousLinearEquivOfBilin_apply,co.continuousLinearEquivOfBilin_apply,eq,hy,sol]

end BoussinesqWholePlane
