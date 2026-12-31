/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarInverse
import BoussinesqWholePlane.Proof.GevreyWeighted
import BoussinesqWholePlane.Proof.GevreySquare

/-!
# Parameter derivatives for both scalar inverses

For a family of scalar problems `a_α · (y, y', y'') = g_α` on `[0,T]`, indexed by a parameter `α`
in a real normed space (called `p` in the Lean statements), with coefficient triple
`a_α = (-q, p', p)` (the operator `y ↦ p y'' + p' y' - q y = (p y')' - q y` of a `Datum`, whose
coefficients `p`, `q` depend on `α`) and either boundary condition (`bc = true`: `y` vanishes
at both endpoints; `bc = false`: `y` and `y'` vanish at time `0`), this module bounds all
parameter derivatives of the solution in the weighted Gevrey sums
`Gevrey.size r N s = ∑ n < N, r^n/(n!)² · s n`. Right-hand sides live in `Line T` (continuous
functions on `[0,T]`, sup norm) and solutions in `Jet T` (triples of such functions, maximum of
the three sup norms).

The time weight of the datum is frozen at the parameter value where the derivative is evaluated:
derivatives in `p` are taken first and only then is the result divided by the weight at that
point. Hence no regularity of the weights, or of the homogeneous mode, in the parameter is used;
only the coefficient triple and the right-hand side are assumed smooth.

## Main definitions

* `response D g`: the family `p ↦ (D p).solve (g p)` of solution jets.

## Main results

* `response_spec`: `response D g p` is the unique jet in the domain solving the equation at `p`.
* `scalar_gevrey`: if `r ≥ 0`, the coefficients and the right-hand side are smooth in the
  parameter, and `3 · price T K · |c|_{r,N} ≤ 1/2` for all `N`, where `c` bounds the
  positive-order derivatives of the coefficients, then the response is smooth and its weighted
  derivatives have Gevrey sums at most `2 · price T K` times those of the weighted data.

This is the estimate of the companion subsection "Derivatives with a weight frozen at one
label" (p. 29); it specializes `Gevrey.weighted_inverse` using the bounded inverse of
`ScalarInverse`, and is applied in `Footprint`.
-/
namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff

variable {bc : Bool} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {D : P → Datum T K bc} {g : P → Line T} {c h : ℕ → ℝ} {r : ℝ}

/-- The solution family of a parametrized scalar problem: for data `D p` (operator, boundary
condition `bc` and time weight at the parameter `p`) and right-hand sides `g p : Line T`,
`response D g p = (D p).solve (g p)` is the jet `(y, y', y'')` on `[0,T]` of the solution of
`(D p).a · (y, y', y'') = g p` selected by the well-posedness of `D p`. -/
def response (D : P → Datum T K bc) (g : P → Line T) (p : P) := (D p).solve (g p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Characterization of `response D g p`, for arbitrary families `D` of data and `g` of right-hand
sides (no regularity in the parameter): it lies in `Domain bc` (its components are a function
with its first two time derivatives, satisfying the boundary condition `bc`), it solves
`scalar (D p).a y = g p`, and every jet `y` in `Domain bc` solving this equation equals it. -/
theorem response_spec (D : P → Datum T K bc) (g : P → Line T) (p : P) :
    Domain bc (response D g p) ∧ scalar (D p).a (response D g p) = g p ∧
    ∀ y, Domain bc y → scalar (D p).a y=g p → y=response D g p :=
  ⟨((D p).spec _).1,((D p).spec _).2.1,fun _ v eq => ((D p).unique v eq).symm⟩

/-- Gevrey bounds for the parameter derivatives of the scalar solution, with the weight frozen at
the point of evaluation. Let `r ≥ 0`, let the coefficient triple `p ↦ (D p).a : Jet T` of the
operators and the right-hand side `p ↦ g p : Line T` be `C^∞` in the parameter `p : P`, let
`c n` bound the norm of the `n`-th Fréchet derivative of the coefficient triple at every point,
for every `n ≠ 0`, and let `h n` bound, for every `p` and `n`, the norm at `p` of the `n`-th
derivative of `z ↦ g z / w_p`, where `w_p = (D p).gauge.w` is the weight of `D p`, held fixed
during differentiation. If `3 * price T K * Gevrey.size r N c⁺ ≤ 1/2` for every `N`, where
`c⁺ = Gevrey.positive c` is `c` with its term of order zero set to `0` and `price T K` is the
bound of `Datum.inverse_le` on the norm of the weight-conjugated solution operator of a
`Datum T K bc`, then `response D g : P → Jet T` is `C^∞` and there is a nonnegative sequence `s`
such that `s n` bounds the norm at `p` of the `n`-th derivative of `z ↦ response D g z / w_p`
(all three components divided by `w_p`), for all `p` and `n`, and
`Gevrey.size r N s ≤ 2 * price T K * Gevrey.size r N h` for every `N`.

The radius condition is expressed entirely in terms of the coefficients of the operator; no
regularity in the parameter is assumed of the homogeneous mode or of the weights. -/
theorem scalar_gevrey (hr : 0 ≤ r)
    (ca : ContDiff ℝ ∞ (fun p => (D p).a)) (cg : ContDiff ℝ ∞ g)
    (ha : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n (fun z => (D z).a) p‖ ≤ c n)
    (hg : ∀ p n, ‖iteratedFDeriv ℝ n (⇑(D p).gauge.input ∘ g) p‖ ≤ h n)
    (small : ∀ N, 3 * price T K * Gevrey.size r N (Gevrey.positive c) ≤ 1/2) :
    ContDiff ℝ ∞ (response D g) ∧ ∃ s : ℕ → ℝ, (∀ i, 0 ≤ s i) ∧
      (∀ p n, ‖iteratedFDeriv ℝ n (⇑(D p).gauge.output ∘ response D g) p‖ ≤ s n) ∧
      (∀ N, Gevrey.size r N s ≤ 2 * price T K * Gevrey.size r N h) := by
  let a := fun i => 3*Gevrey.positive c i
  have nn : ∀ i, 0 ≤ a i := by
    intro i
    by_cases e : i=0
    · simp [a,e,Gevrey.positive]
    · have t := (norm_nonneg _).trans (ha 0 i e)
      simpa [a,Gevrey.positive,e] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) t)
  refine Gevrey.weighted_inverse (X:=Jet T) (Y:=Line T) (P:=P)
    (A:=fun p => scalar (D p).a) (g:=g) (u:=response D g)
    (a:=a) (scalar.contDiff.comp ca) cg
    (fun p => (D p).gauge.output) (fun p => scale (D p).gauge.w) (fun p => (D p).gauge.input)
    (fun q p => (D q).gauge.undo _) ?_ ?_ ?_ hr (by simp [a,Gevrey.positive]) nn
    (fun i => (norm_nonneg _).trans (hg 0 i)) ?_ hg ?_
  · intro q p
    change scalar (D p).a (scale _ _) = _
    rw [commute,(response_spec D g p).2.1]
    rfl
  · intro q i p
    exact commute _ _ _
  · intro q
    exact ⟨(D q).inverse,(D q).inverse_le,fun p =>
      (D q).inverse_on_domain _ (response_spec D g p).1⟩
  · intro p n hn
    have en : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    change ‖iteratedFDeriv ℝ n (⇑scalar ∘ (fun p => (D p).a)) p‖ ≤ _
    rw [scalar.iteratedFDeriv_comp_left (f:=fun p => (D p).a) ca.contDiffAt en]
    simp only [a,Gevrey.positive,hn,↓reduceIte]
    exact (scalar.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul scalar_le (ha p n hn) (norm_nonneg _) (by norm_num))
  · intro N
    unfold a
    rw [Gevrey.size_factor]
    linarith only [small N]

end
end BoussinesqWholePlane.Transverse
