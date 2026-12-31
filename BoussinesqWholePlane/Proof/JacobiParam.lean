/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiPair
import BoussinesqWholePlane.Proof.GevreyBilinear

/-! # Parameter dependence and cost of the Jacobi solution

For Jacobi data `d : Data V E T K` on Hilbert spaces `V`, `E` (coefficient curves `F`, `G = F'`,
`H = G'`, `C` on `[0, T]`, all of norm at most `K`), `d.operator` is the bounded operator on
`Path T V = C([0, T], V)` sending an acceleration `x` to `F*(F v)'' - C* F v`, where `v` is the
curve with `v'' = x` and `v(0) = v(T) = 0`. This module lets the data depend smoothly on a
parameter `p` in a real normed space `P` and bounds all parameter derivatives of the solution of
`(D p).operator x = g p` in the Gevrey class of order two, i.e. in the truncated sums
`Gevrey.size r N a = ∑ n < N, r^n / (n!)² * a n`.

The operator is the diagonal value `pair d.block d.block` of a bounded bilinear map on the block
of coefficients `d.block = (F, G, H, C)`, so the abstract estimate `Gevrey.solve_quadratic` for
inverses of quadratic operator families applies once its three inputs are supplied: invertibility
of every `d.operator` (`Data.unit_operator`), the lower bound `‖x‖ ≤ 74 K¹² ‖d.operator x‖`, and
the bound `‖pair‖ ≤ cost T ≤ 9 K²` for the norm of the bilinear map.

## Main definitions

* `solution`: the solution family `p ↦ ((D p).operator)⁻¹ (g p)`.

## Main results

* `solution_eq`: `solution D g p` solves `(D p).operator x = g p`.
* `Data.inverse_bound`: `‖x‖ ≤ 74 K¹² ‖d.operator x‖`.
* `Data.cost_le`: `cost T = 4T² + 4T + 1 ≤ 9 K²`.
* `solution_bound`: smoothness of the solution family in the parameter and a derivative envelope
  `w` with `Gevrey.size r N w ≤ 148 K¹² Gevrey.size r N f`; it is the analytic input of
  `gevrey_jacobi` in `JacobiGevrey`.

Companion: the subsection "Uniform parameter derivatives" of the section on the two-endpoint
inverse (page 19), where the smallness condition is `6000 K¹⁵ |c⁺|_{r,N} ≤ 1`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T K : ℝ}
variable [CompleteSpace V] [CompleteSpace E]
open scoped ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {D : P → Data V E T K} {g : P → Path T V} {c f : ℕ → ℝ} {r : ℝ}

/-- The solution family of the parameter-dependent Jacobi equation `(D p).operator x = g p`: the
map `p ↦ ((D p).operator)⁻¹ (g p)` from the parameter space `P` to `Path T V = C([0, T], V)`,
where `D p` are Jacobi data and `g p` are right-hand sides. It is `Gevrey.solve` applied to the
operator family, hence defined through `Ring.inverse`; every `(D p).operator` is invertible
(`Data.unit_operator`), so this is the genuine inverse. -/
def solution (D : P → Data V E T K) (g : P → Path T V) :=
  Gevrey.solve (fun p => (D p).operator) g

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For any family of Jacobi data `D p` and right-hand sides `g p` (over complete `V`, `E`, with
no structure needed on the parameter type), `solution D g p` solves the equation:
`(D p).operator (solution D g p) = g p` for every parameter `p`. -/
lemma solution_eq (D : P → Data V E T K) (g : P → Path T V) (p : P) :
    (D p).operator (solution D g p) = g p :=
  Gevrey.solve_eq (A:=fun p => (D p).operator) (fun p => (D p).unit_operator) g p

/-- Lower bound for the Jacobi operator of data `d : Data V E T K` (with `V`, `E` complete): every
path `x ∈ C([0, T], V)` satisfies `‖x‖ ≤ 74 K¹² ‖d.operator x‖` in the sup norm. This is the
endpoint `s = 1` of the estimate `Data.norm_est` along the interpolation `(1 - s)·Id + s·A`, and
it bounds the inverse of `d.operator` by `74 K¹²`. -/
lemma Data.inverse_bound (d : Data V E T K) (x : Path T V) :
    ‖x‖ ≤ 74*K^12*‖d.operator x‖ := by
  simpa [interpolate] using d.norm_est 1 ⟨zero_le_one,le_rfl⟩ x

omit [CompleteSpace E] [CompleteSpace V] in
/-- For Jacobi data `d : Data V E T K` the constant `cost T = 4T² + 4T + 1`, which bounds the norm
of the bilinear map `pair` (`pair_le`), is at most `9 K²`. Only the fields `0 < T`, `T ≤ K` and
`1 ≤ K` of `d` are used. -/
lemma Data.cost_le (d : Data V E T K) : cost T ≤ 9*K^2 := by
  unfold cost
  have h := pow_le_pow_left₀ d.time.le d.span 2
  have e : K ≤ K^2 := le_self_pow₀ d.one (by norm_num)
  linarith [d.span,d.one]

/-- Gevrey bound for the parameter derivatives of the Jacobi solution. Let `D p : Data V E T K`
and `g p ∈ C([0, T], V)` depend on a parameter `p` in a real normed space `P`, with `V`, `E`
complete, and let `r ≥ 0`. Assume that the coefficient block `p ↦ (D p).block = (F, G, H, C)` is
`C^∞` with `n`-th derivative bounded by `c n` at every `p` and for every `n` (in particular the
block itself by `c 0`), that `c 0 ≤ K`, that the positive-order part of `c` is small,
`6000 K¹⁵ ∑ 1 ≤ n < N, r^n / (n!)² * c n ≤ 1` for every `N` (the sum is
`Gevrey.size r N (Gevrey.positive c)`), and that `g` is `C^∞` with `n`-th derivative bounded by
`f n` at every `p` and for every `n`. Then `solution D g` is `C^∞`, and there is a nonnegative
sequence `w`, independent of `p`, bounding its derivatives, `‖Dⁿ (solution D g)(p)‖ ≤ w n` for
all `p` and `n`, with `Gevrey.size r N w ≤ 148 K¹² Gevrey.size r N f` for every `N`, where
`Gevrey.size r N a = ∑ n < N, r^n / (n!)² * a n`. Derivatives are Fréchet derivatives in `p`,
measured in the norm of `Block T V E` (maximum over the four entries of the sup norm over `[0, T]`
of the operator norm) and in the sup norm of `C([0, T], V)`.

This is `Gevrey.solve_quadratic` applied to the bilinear map `pair` with
`pair (D p).block (D p).block = (D p).operator`; it is used in `gevrey_jacobi`. -/
theorem solution_bound
    (hr : 0 ≤ r) (sm : ContDiff ℝ ∞ (fun p => (D p).block))
    (h : ∀ p n, ‖iteratedFDeriv ℝ n (fun q => (D q).block) p‖ ≤ c n)
    (z : c 0 ≤ K) (s : ∀ N, 6000*K^15 * Gevrey.size r N (Gevrey.positive c) ≤ 1)
    (sg : ContDiff ℝ ∞ g) (hg : ∀ p n, ‖iteratedFDeriv ℝ n g p‖ ≤ f n) :
    ContDiff ℝ ∞ (solution D g) ∧
    ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∀ p n, ‖iteratedFDeriv ℝ n (solution D g) p‖ ≤ w n) ∧
      (∀ N, Gevrey.size r N w ≤ 148*K^12*Gevrey.size r N f) := by
  have d := D 0
  exact Gevrey.solve_quadratic (X:=Block T V E) (Y:=Path T V) (P:=P)
    (D:=pair (V:=V) (E:=E) d.time) (A:=fun p => (D p).operator)
    (v:=fun p => (D p).block) (fun p => pair_value (D p) d.time)
    (fun p => (D p).unit_operator) (fun p => (D p).inverse_bound) d.one
    (pair_le (V:=V) (E:=E) d.time) d.cost_le hr sm h z s sg hg

end
end BoussinesqWholePlane.Endpoint
