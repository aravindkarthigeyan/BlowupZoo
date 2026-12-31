/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.GevreySquare

/-!
# A Gevrey estimate for the quadratic equation

Let `P` be a real normed space of parameters and `v : P → X` a smooth map whose derivatives of
every order are bounded uniformly in the parameter by a budget `c : ℕ → ℝ`. This module treats a
family of invertible operators that is quadratic in `v`, namely `A p = D (v p, v p)` for a bounded
bilinear map `D` with values in the bounded operators on a Banach space `Y`, and bounds all
parameter derivatives of the solution `p ↦ (A p)⁻¹ (g p)` of `A p x = g p`. The bound is in the
truncated Gevrey sums `size r N a = ∑_{n<N} r^n/(n!)² · a n`, at the same radius `r` as the data.

It specializes the general inverse estimate (`solve_le` in `GevreyInverse`, `envelope_bound` in
`GevreyUniform`) by feeding it the quadratic budget of `GevreySquare`. The numerical constants are
tailored to the single application, `solution_bound` in `BoussinesqWholePlane.Proof.JacobiParam`:
there the Jacobi operator satisfies the inverse bound `74 K¹²` and its bilinear map has norm at
most `9 K²`; the smallness threshold `6000 K¹⁵` is the one required by `quadratic_small`, and
`148 K¹² = 2 · 74 K¹²` is the loss in `envelope_bound`.

## Main definitions

* `Bilin W Z`: the space `W →L[ℝ] W →L[ℝ] Z` of bounded bilinear maps `W × W → Z`.

## Main results

* `positive_deriv`: for `n ≠ 0` the `n`-th derivative of `p ↦ B (v p, v p)` has norm at most
  `quadratic L c n = L · ∑_{k≤n} (n choose k) · c k · c (n-k)` when `‖B‖ ≤ L`.
* `solve_quadratic`: the solution family is smooth and has a derivative budget `w` with
  `size r N w ≤ 148 K¹² · size r N f` for every `N`, where `f` is the budget of `g`.

Companion: "Uniform parameter derivatives", page 19 of the whole-plane Boussinesq notes.
-/

namespace BoussinesqWholePlane.Gevrey
open ContinuousLinearMap
open scoped ContDiff
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {B : X →L[ℝ] X →L[ℝ] Y} {v : P → X} {L : ℝ} {c : ℕ → ℝ}

/-- Leibniz bound for a quadratic expression. Let `P`, `X`, `Y` be real normed spaces,
`B : X →L[ℝ] X →L[ℝ] Y` a bounded bilinear map with `‖B‖ ≤ L`, and `v : P → X` a `C^∞` map with
`‖Dⁿ v(p)‖ ≤ c n` for all `p` and `n`. Then for every `p` and every order `n ≠ 0`, the `n`-th
Fréchet derivative of `q ↦ B (v q, v q)` at `p` has norm at most
`quadratic L c n = L · ∑_{k≤n} (n choose k) · c k · c (n-k)`. (Order `0` is excluded because
`quadratic L c 0 = 0` by definition.) -/
lemma positive_deriv (b : ‖B‖ ≤ L) (sm : ContDiff ℝ ∞ v)
    (h : ∀ p n, ‖iteratedFDeriv ℝ n v p‖ ≤ c n) (p : P) (n : ℕ) (hn : n ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun q => B (v q) (v q)) p‖ ≤ quadratic L c n := by
  simp only [quadratic,positive,hn,↓reduceIte]
  apply (B.norm_iteratedFDeriv_le_of_bilinear sm sm p (n:=n) (mod_cast le_top)).trans
  apply mul_le_mul b _ (Finset.sum_nonneg (fun i _ => by positivity)) ((norm_nonneg B).trans b)
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h p i) (by positivity))
    (h p _) (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (h p i)))

/-- The space of bounded bilinear maps `W × W → Z` between real normed spaces, in curried form:
continuous linear maps from `W` to the continuous linear maps `W → Z`, with the operator norm. -/
abbrev Bilin (W Z : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := W →L[ℝ] W →L[ℝ] Z

/-- A derivative envelope for a parameter-dependent inverse with quadratic coefficients. No
commutativity and no finite-dimensional assumption.

Let `P`, `X` be real normed spaces, `Y` a real Banach space, `D` a bounded bilinear map from
`X × X` to the bounded operators on `Y`, and `v : P → X`, `g : P → Y` both `C^∞`. Put
`A p = D (v p, v p)` and assume every `A p` is invertible with `‖x‖ ≤ 74 K¹² · ‖A p x‖` for all
`p`, `x`, where `1 ≤ K` and `‖D‖ ≤ L ≤ 9 K²`. Let `c`, `f` be budgets with `‖Dⁿ v(p)‖ ≤ c n` and
`‖Dⁿ g(p)‖ ≤ f n` for all `p`, `n`, with `c 0 ≤ K`, and suppose that for some `r ≥ 0` the
positive-order part of `c` is small: `6000 K¹⁵ · size r N (positive c) ≤ 1` for every `N`, where
`size r N a = ∑_{n<N} r^n/(n!)² · a n`.

Then the solution family `solve A g : p ↦ (A p)⁻¹ (g p)` is `C^∞`, and there is a nonnegative
sequence `w`, independent of `p`, with `‖Dⁿ (solve A g)(p)‖ ≤ w n` for all `p`, `n` and
`size r N w ≤ 148 K¹² · size r N f` for every `N`. The sequence is
`w = envelope (74 K¹²) (quadratic L c) f`; no radius is lost. This is the abstract form of the
parameter-derivative estimate for the Jacobi operator and is applied in `JacobiParam`. -/
theorem solve_quadratic [CompleteSpace Y] {D : Bilin X (Y →L[ℝ] Y)}
    {A : P → Y →L[ℝ] Y} {g : P → Y} {K r : ℝ} {f : ℕ → ℝ}
    (form : ∀ p, D (v p) (v p) = A p) (u : ∀ p, IsUnit (A p))
    (bound : ∀ p x, ‖x‖ ≤ 74*K^12*‖A p x‖)
    (hk : 1 ≤ K) (b : ‖D‖ ≤ L) (l : L ≤ 9*K^2) (hr : 0 ≤ r)
    (sm : ContDiff ℝ ∞ v) (h : ∀ p n, ‖iteratedFDeriv ℝ n v p‖ ≤ c n)
    (z : c 0 ≤ K) (s : ∀ N, 6000*K^15 * size r N (positive c) ≤ 1)
    (sg : ContDiff ℝ ∞ g) (hg : ∀ p n, ‖iteratedFDeriv ℝ n g p‖ ≤ f n) :
    ContDiff ℝ ∞ (solve A g) ∧
    ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∀ p n, ‖iteratedFDeriv ℝ n (solve A g) p‖ ≤ w n) ∧
      (∀ N, size r N w ≤ 148*K^12*size r N f) := by
  have e : A = fun q => D (v q) (v q) := funext fun q => (form q).symm
  have ca : ContDiff ℝ ∞ A := by rw [e]; exact (D.contDiff.comp sm).clm_apply sm
  have hc (i : ℕ) : 0 ≤ c i := (norm_nonneg _).trans (h 0 i)
  have hf (i : ℕ) : 0 ≤ f i := (norm_nonneg _).trans (hg 0 i)
  have hl := (norm_nonneg D).trans b
  have hu : 0 ≤ 74*K^12 := by positivity
  have ha := quadratic_nn hl hc
  have h0 := quadratic_zero L c
  refine ⟨smooth ca sg u,envelope (74*K^12) (quadratic L c) f,
    envelope_nn hu h0 ha hf,solve_le ca sg u hu bound h0 ha hf ?_ hg,?_⟩
  · rw [e]
    exact positive_deriv b sm h
  · intro N
    rw [show 148*K^12 = 2*(74*K^12) by ring]
    exact envelope_bound hr hu h0 ha hf N (quadratic_small hr hk hl l hc z N (s N))

end
end BoussinesqWholePlane.Gevrey
