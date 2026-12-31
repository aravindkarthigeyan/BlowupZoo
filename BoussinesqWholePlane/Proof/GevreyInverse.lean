/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.GevreyUniform

/-! # Derivative estimates for a smooth family of linear solves

Let `P` be a real normed space of parameters, `X` a real Banach space, `A : P → X →L[ℝ] X` a
smooth family of invertible bounded operators and `g : P → X` a smooth family of right-hand
sides. This module bounds every Fréchet derivative, in the parameter, of the solution
`F p = (A p)⁻¹ (g p)` of `A p (F p) = g p`.

The method is coefficient freezing: for a fixed base point `q`,
`F p = (A q)⁻¹ (g p - (A p - A q) (F p))`, and since `A p - A q` vanishes at `p = q`, the Leibniz
rule expresses the `n`-th derivative of `F` at `q` through derivatives of `F` of order `< n`
only. If `‖(A p)⁻¹‖ ≤ K`, `‖Dⁿ A‖ ≤ a n` for `n ≠ 0` and `‖Dⁿ g‖ ≤ f n` uniformly in `p`, strong
induction gives `‖Dⁿ F‖ ≤ envelope K a f n`, where `envelope` is the scalar majorant of
`GevreyUniform` defined by `E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E (n - k))` (with
`a 0 = 0`). Combined with `envelope_bound` this yields Gevrey-type bounds, with the weights
`r ^ n / (n !) ^ 2`, for the solution family; it is applied in `solve_quadratic`
(`GevreyBilinear`) to operators depending quadratically on the parameter.

## Main definitions

* `solve`: the solution family `p ↦ Ring.inverse (A p) (g p)`.

## Main results

* `smooth`: the solution family is `C^∞` when `A`, `g` are and every `A p` is invertible.
* `freeze`: the frozen-coefficient identity for any solution of `A p (F p) = g p`.
* `solve_le`: the derivative bound `‖Dⁿ (solve A g) q‖ ≤ envelope K a f n`.

Companion: subsection "Uniform parameter derivatives" (`jacobi.tex`), page 19 of the whole-plane
Boussinesq notes. -/

namespace BoussinesqWholePlane.Gevrey
open ContinuousLinearMap
open scoped ContDiff
noncomputable section

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {A : P → X →L[ℝ] X} {g : P → X} {K r : ℝ} {a f : ℕ → ℝ}

/-- The solution family of the parameter-dependent linear equation `A p x = g p`: the map
`p ↦ (A p)⁻¹ (g p)`, written with `Ring.inverse` in the algebra of bounded operators on `X`. By
the convention of `Ring.inverse` the value is `0` at parameters where `A p` is not invertible;
every result about `solve` in this file assumes that each `A p` is a unit. -/
def solve (A : P → X →L[ℝ] X) (g : P → X) (p : P) :=
  Ring.inverse (A p) (g p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace X] in
/-- If every `A p` is invertible, then `solve A g p` solves the equation:
`A p (solve A g p) = g p` for every parameter `p`. -/
lemma solve_eq (u : ∀ p, IsUnit (A p)) (g : P → X) (p : P) :
    A p (solve A g p) = g p := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (u p)) (g p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace X] in
/-- A uniform lower bound gives a uniform bound on the inverse: if every `A p` is invertible,
`0 ≤ K`, and `‖x‖ ≤ K * ‖A p x‖` for all `p` and `x`, then the operator norm of `(A p)⁻¹` is at
most `K` for every `p`. -/
lemma inverse_norm (u : ∀ p, IsUnit (A p)) (hk : 0 ≤ K)
    (bound : ∀ p x, ‖x‖ ≤ K * ‖A p x‖) (p : P) : ‖Ring.inverse (A p)‖ ≤ K := by
  apply opNorm_le_bound _ hk
  intro x
  have e : A p (Ring.inverse (A p) x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (u p)) x
  simpa only [e] using bound p (Ring.inverse (A p) x)

/-- If the operator family `A : P → X →L[ℝ] X` and the right-hand side `g : P → X` are `C^∞`
and every `A p` is invertible (with `X` complete), then the solution family
`p ↦ (A p)⁻¹ (g p)` is `C^∞` on the parameter space. -/
lemma smooth (c : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ g) (u : ∀ p, IsUnit (A p)) :
    ContDiff ℝ ∞ (solve A g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have e : ContDiffAt ℝ ∞ Ring.inverse (A x) := contDiffAt_ringInverse ℝ (u x).unit
  exact (e.comp x c.contDiffAt).clm_apply b.contDiffAt

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace X] in
/-- Frozen-coefficient identity. If every `A p` is invertible and `F : P → X` satisfies
`A p (F p) = g p` for all `p`, then for any base point `q` and every `p`,
`F p = (A q)⁻¹ (g p - (A p - A q) (F p))`; the statement is the corresponding equality of
functions of `p`. -/
lemma freeze {F : P → X} (u : ∀ p, IsUnit (A p)) (h : ∀ p, A p (F p)=g p) (q : P) :
    F = ⇑(Ring.inverse (A q) : X →L[ℝ] X) ∘
      (g - fun p => (A p - A q) (F p)) := by
  funext p
  simp only [Function.comp_apply, Pi.sub_apply,sub_apply,h,sub_sub_cancel]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (u q)) (F p)).symm

omit [CompleteSpace X] in
/-- Derivatives of the operator family recentred at `q`. If `A` is `C^∞`, the sequence `a` is
nonnegative, and `‖Dⁿ A(p)‖ ≤ a n` for all `p` and all `n ≠ 0`, then the `n`-th derivative at
`q` of `p ↦ A p - A q` has norm at most `a n` for every `n`, including `n = 0`, where the
function itself vanishes at `q`. -/
lemma shift {q : P} {n : ℕ} (c : ContDiff ℝ ∞ A) (ha : ∀ p n, n ≠ 0 →
    ‖iteratedFDeriv ℝ n A p‖ ≤ a n) (nn : ∀ i, 0 ≤ a i) :
    ‖iteratedFDeriv ℝ n (A - fun _ => A q) q‖ ≤ a n := by
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply,sub_self,norm_zero]
    exact nn _
  rw [iteratedFDeriv_sub (c.of_le (mod_cast le_top)) contDiff_const,
    iteratedFDeriv_const_of_ne h,sub_zero]
  exact ha q n h

/-- Derivative bounds for a smooth family of linear solves. Assume `A : P → X →L[ℝ] X` and
`g : P → X` are `C^∞`, with `X` complete, every `A p` invertible, and `‖x‖ ≤ K * ‖A p x‖` for
all `p`, `x` with `0 ≤ K` (so `‖(A p)⁻¹‖ ≤ K`). Let `a`, `f` be nonnegative sequences with
`a 0 = 0` such that `‖Dⁿ A(p)‖ ≤ a n` for all `p` and all `n ≠ 0`, and `‖Dⁿ g(p)‖ ≤ f n` for all
`p` and `n`. Then for every parameter `q` and every order `n`,
`‖Dⁿ (solve A g)(q)‖ ≤ envelope K a f n`, where `envelope K a f` is the solution of the scalar
recursion `E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E (n - k))`. Proved by strong
induction on `n` from the frozen-coefficient identity `freeze` and the Leibniz rule; this is
the derivative estimate used by `solve_quadratic`. -/
theorem solve_le (c : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ g) (u : ∀ p, IsUnit (A p))
    (hk : 0 ≤ K) (bound : ∀ p x, ‖x‖ ≤ K*‖A p x‖)
    (zero : a 0=0) (nn : ∀ i, 0 ≤ a i) (np : ∀ i, 0 ≤ f i)
    (ha : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n A p‖ ≤ a n)
    (hf : ∀ p n, ‖iteratedFDeriv ℝ n g p‖ ≤ f n)
    (q : P) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (solve A g) q‖ ≤ envelope K a f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have w := smooth c b u
    let F := solve A g
    let R := A - fun _ => A q
    let B := fun p => R p (F p)
    have cr : ContDiff ℝ ∞ R := c.sub contDiff_const
    have cb : ContDiff ℝ ∞ B := cr.clm_apply w
    have en : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have m : ‖iteratedFDeriv ℝ n B q‖ ≤
        leibniz a (envelope K a f) n := by
      apply (norm_iteratedFDeriv_clm_apply cr w q en).trans
      exact leibniz_mono (x:=fun i => ‖iteratedFDeriv ℝ i F q‖)
        (b:=fun i => ‖iteratedFDeriv ℝ i R q‖) zero (fun _ => norm_nonneg _)
        (envelope_nn hk zero nn np) (fun _ => shift c ha nn) n ih
    rw [freeze u (solve_eq u g) q,envelope_eq K zero]
    change ‖iteratedFDeriv ℝ n (⇑(Ring.inverse (A q) : X →L[ℝ] X) ∘ (g-B)) q‖ ≤ _
    rw [(Ring.inverse (A q)).iteratedFDeriv_comp_left (f:=g-B) (b.sub cb).contDiffAt en]
    apply ((Ring.inverse (A q)).norm_compContinuousMultilinearMap_le _).trans
    apply mul_le_mul (inverse_norm u hk bound q) _ (norm_nonneg _) hk
    rw [iteratedFDeriv_sub (b.of_le en) (cb.of_le en),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hf _ _) m)

end
end BoussinesqWholePlane.Gevrey
