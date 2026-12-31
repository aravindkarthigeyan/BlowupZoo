/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Split

/-!
# Finite Neumann-type series for an approximate inverse

Abstract linear algebra, in arbitrary real normed spaces `V` (unknowns) and `E` (right hand
sides), for approximating `T f` by a finite sum `∑_{k<n} μ^k U k`, where `T` is a bounded left
inverse of a linear map `L : V → E` and `μ` is a small real parameter. The bounded inverse `T` is
applied only to the accumulated stage errors and to the last remainder `μ^n F n`, never to the
individual right hand sides `F k`. The spaces `V` and `E` carry unrelated norms, so the estimate
applies when `T` maps into a space with a different norm from the one in which the right hand
sides are measured (the original motivation: a final inverse that loses some radius).

Nothing here refers to the Boussinesq equations: the maps `L`, `S`, `M`, `P`, `T` and the
sequences `U`, `F`, `e` are arbitrary. The module is supplementary: it lies outside the
dependency closure of the main theorem `finite_time_blowup`, is imported only by
`Proof/Overview.lean`, and none of its statements is used by another module.

## Main results

* `split_error`: if `L = S + μ M` and `v` solves `S v = f` up to an error that is annihilated by
  `P` after adding `μ • old`, then the corrected residual `P (L (v + μ z) - f)` is exactly
  `μ • P (M (v + μ z) + S z - old)`.
* `finite_residual`: telescoping identity for the residual of the partial sum `∑_{k<n} μ^k U k`
  when each stage satisfies `F k - L (U k) = e k + μ • F (k+1)`.
* `small_series`: for `0 ≤ μ ≤ 1/2`, a `μ`-geometric sum of vectors of norm at most `ε` has norm
  at most `2ε`.
* `split_inverse`: under the stage equations, `‖e k‖ ≤ ε` for `k < n` and `0 ≤ μ ≤ 1/2`, the
  bound `‖T (F 0) - ∑_{k<n} μ^k U k‖ ≤ ‖T‖ (2ε + μ^n ‖F n‖)` for a bounded left inverse `T` of
  `L`.
-/
namespace BoussinesqWholePlane.Wave
open Finset
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One correction step of the `μ`-expansion, as an exact identity. Let `L, S, M : V → E` and
`P : E → E` be linear with `L x - S x = μ • M x` for all `x`. Suppose `S v - f = slow + fast` and
`P (slow + fast + μ • old) = 0`. Then for every `z : V`,
`P (L (v + μ • z) - f) = μ • P (M (v + μ • z) + S z - old)`: after applying `P`, the residual of
the corrected approximation `v + μ • z` is `μ` times an explicit expression. No norms or
smallness of `μ` are involved. -/
theorem split_error (L S M : V →ₗ[ℝ] E) (P : E →ₗ[ℝ] E)
    (μ : ℝ) (v z : V) (f slow fast old : E)
    (approx : S v - f = slow + fast)
    (grad : P (slow+fast+μ • old) = 0)
    (expand : ∀ x, L x - S x = μ • M x) :
    P (L (v + μ • z) - f) = μ • P (M (v + μ • z) + S z - old) := by
  have e : L (v+μ • z) - f =
      μ • (M (v+μ • z) + S z - old) + (slow+fast+μ • old) := by
    rw [← approx,smul_sub,smul_add,← expand,map_add S,map_smul]
    abel
  rw [e,map_add,grad,add_zero,map_smul]

/-- Telescoping residual identity for a finite series. Let `L : V → E` be linear, `μ` real, and
suppose that for every `k < n` the stage equation `F k - L (U k) = e k + μ • F (k+1)` holds
(`U k` solves the stage-`k` problem with right hand side `F k` up to the error `e k` and a
remainder `μ • F (k+1)` passed to the next stage). Then
`F 0 - L (∑_{k<n} μ^k • U k) = ∑_{k<n} μ^k • e k + μ^n • F n`. -/
theorem finite_residual (L : V →ₗ[ℝ] E) (μ : ℝ) (n : ℕ)
    (U : ℕ → V) (F e : ℕ → E)
    (step : ∀ k < n, F k - L (U k) = e k + μ • F (k+1)) :
    F 0 - L (∑ k ∈ range n, μ^k • U k) =
      (∑ k ∈ range n, μ^k • e k) + μ^n • F n := by
  have term (k : ℕ) (hk : k < n) :
      μ^k • e k + L (μ^k • U k) = μ^k • F k - μ^(k+1) • F (k+1) := by
    rw [map_smul,pow_succ,mul_smul,← smul_sub,← smul_add]
    congr 1
    exact (eq_sub_iff_add_eq.mpr (by rw [add_right_comm,← step k hk,sub_add_cancel]))
  have q := sum_congr (s₁:=range n) (s₂:=range n) rfl
    (fun k hk => term k (mem_range.mp hk))
  rw [sum_add_distrib,← map_sum,sum_range_sub' (fun k => μ^k • F k),pow_zero,one_smul] at q
  calc
    _ = ((∑ k ∈ range n, μ^k • e k) + L (∑ k ∈ range n, μ^k • U k) +
            μ^n • F n) - L (∑ k ∈ range n, μ^k • U k) := by rw [q,sub_add_cancel]
    _ = _ := by abel

/-- Geometric bound: if `0 ≤ μ ≤ 1/2`, `0 ≤ ε` and `‖e k‖ ≤ ε` for all `k < n`, then
`‖∑_{k<n} μ^k • e k‖ ≤ 2ε`, uniformly in `n` (since `∑_{k<n} μ^k ≤ 2`). -/
theorem small_series {μ ε : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ 1/2) (he : 0 ≤ ε)
    (n : ℕ) (e : ℕ → E) (small : ∀ k < n, ‖e k‖ ≤ ε) :
    ‖∑ k ∈ range n, μ^k • e k‖ ≤ 2*ε := by
  have p : 0 ≤ ∑ k ∈ range n, μ^k := sum_nonneg (fun k _ => pow_nonneg hμ k)
  have q : (∑ k ∈ range n, μ^k) ≤ 2 := by
    linarith [geom_sum_mul μ n,mul_le_mul_of_nonneg_left hm p,pow_nonneg hμ n]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right q he)
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hμ k)]
  exact mul_le_mul_of_nonneg_left (small k (mem_range.mp hk)) (pow_nonneg hμ _)

/-- Error bound for the finite-series approximate inverse. Let `L : V → E` be linear and
`T : E → V` a bounded linear left inverse, `T (L v) = v` for all `v`. Assume `0 ≤ μ ≤ 1/2`,
`0 ≤ ε`, the stage equations `F k - L (U k) = e k + μ • F (k+1)` for `k < n`, and `‖e k‖ ≤ ε`
for `k < n`. Then the partial sum approximates `T (F 0)`:
`‖T (F 0) - ∑_{k<n} μ^k • U k‖ ≤ ‖T‖ * (2ε + μ^n * ‖F n‖)`, where `‖T‖` is the operator norm
from `E` to `V` (two unrelated normed spaces). Combines `finite_residual` and `small_series`. -/
theorem split_inverse (L : V →ₗ[ℝ] E) (T : E →L[ℝ] V) (inv : ∀ v, T (L v) = v)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hm : μ ≤ 1/2) (he : 0 ≤ ε)
    (n : ℕ) (U : ℕ → V) (F e : ℕ → E)
    (step : ∀ k < n, F k - L (U k) = e k + μ • F (k+1))
    (small : ∀ k < n, ‖e k‖ ≤ ε) :
    ‖T (F 0) - ∑ k ∈ range n, μ^k • U k‖ ≤ ‖T‖ * (2*ε + μ^n * ‖F n‖) := by
  rw [← inv (∑ k ∈ range n, μ^k • U k),← map_sub,finite_residual L μ n U F e step]
  apply (T.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hμ n)]
  exact add_le_add_left (small_series hμ hm he n e small) _

end
end BoussinesqWholePlane.Wave
