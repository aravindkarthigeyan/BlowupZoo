/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.GevreyInverse

/-! # A frozen inverse on an admissible subspace

Variant of the coefficient-freezing argument of `GevreyInverse` in which the operators
`A p : X →L[ℝ] Y` map between two different real normed spaces and are not assumed invertible.
All that is required is a frozen-coefficient identity along one given family `u : P → X`: for a
base point `q` there is a bounded operator `S : Y →L[ℝ] X` with
`u p = S (g p - (A p - A q) (u p))` for every parameter `p`. (This is the identity
`x(p) = A(p₀)⁻¹ (q(p) - (A(p) - A(p₀)) x(p))` of the companion with the inverse replaced by `S`;
in the application `weighted_inverse`, `S` is only known to act as an inverse along the family.)
Since `A p - A q` vanishes at `p = q`, such identities at every base point give smoothness of `u`
when `A`, `g` are smooth and `X` is complete, and one such identity at `q` with `‖S‖ ≤ K` gives,
by the Leibniz rule and strong induction, the same derivative bounds at `q` as for a genuine
inverse. The majorant is `envelope K a f` of `GevreyUniform`, which for `a 0 = 0` satisfies
`E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E (n - k))` (`envelope_eq`).

## Main results

* `smooth_of_freeze`: a family satisfying a frozen identity at every base point is `C^∞`.
* `coefficient_bound`: derivative bounds at `q` for the recentred family `p ↦ A p - A q`.
* `frozen_bound`: `‖Dⁿ u(q)‖ ≤ envelope K a f n` from a frozen identity at `q` with `‖S‖ ≤ K`.

`smooth_of_freeze` and `frozen_bound` are applied in `weighted_inverse` (module
`GevreyWeighted`); `coefficient_bound` is used in the proof of `frozen_bound`. Companion: the
freezing identity and the majorant recursion are those of the subsection "Uniform parameter
derivatives" (page 19), which lists this module. -/
namespace BoussinesqWholePlane.Gevrey
open ContinuousLinearMap Filter Topology
open scoped ContDiff
noncomputable section

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {A : P → X →L[ℝ] Y} {g : P → Y} {u : P → X}

/-- Smoothness from frozen-coefficient identities. Let `A : P → X →L[ℝ] Y` and `g : P → Y` be
`C^∞` on the real normed space `P`, with `X` complete, and let `u : P → X` be any function such
that for every base point `q` there is a bounded operator `S : Y →L[ℝ] X` (depending on `q`, no
norm bound required) with `u p = S (g p - (A p - A q) (u p))` for all `p`. Then `u` is `C^∞`.
Only this identity along the family `u` is needed; the operators `A p` need not be isomorphisms.
Near `q` one has `u p = (1 + S ∘ (A p - A q))⁻¹ (S (g p))`, the operator being invertible for
`p` close to `q`. -/
theorem smooth_of_freeze [CompleteSpace X] (c : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ g)
    (h : ∀ q, ∃ S : Y →L[ℝ] X, ∀ p, u p = S (g p - (A p-A q) (u p))) :
    ContDiff ℝ ∞ u := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  obtain ⟨S,s⟩ := h q
  let L := fun p => (1 : X →L[ℝ] X) + S.comp (A p-A q)
  have r : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_const.clm_comp (c.sub contDiff_const))
  have v : IsUnit (L q) := by simp [L]
  have t : ContDiffAt ℝ ∞ Ring.inverse (L q) := contDiffAt_ringInverse ℝ v.unit
  have z := (t.comp q r.contDiffAt).clm_apply (S.contDiff.comp b).contDiffAt
  apply z.congr_of_eventuallyEq
  have e : ∀ᶠ p in 𝓝 q, IsUnit (L p) := r.continuous.continuousAt.eventually
    (Units.isOpen.eventually_mem v)
  filter_upwards [e] with p hp
  change u p = (Ring.inverse (L p)) (S (g p))
  have g' : L p (u p) = S (g p) := by
    simp only [L,add_apply,comp_apply]
    have j := s p
    rw [map_sub] at j
    exact eq_sub_iff_add_eq.mp j
  rw [← g']
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hp) (u p)).symm

variable {a f : ℕ → ℝ} {K : ℝ}

/-- Derivatives of the operator family recentred at `q`. If `A : P → X →L[ℝ] Y` is `C^∞`, the
sequence `a` is nonnegative, and `‖Dⁿ A(p)‖ ≤ a n` for all `p` and all `n ≠ 0`, then the `n`-th
derivative at `q` of `p ↦ A p - A q` has norm at most `a n` for every `n`, including `n = 0`,
where the function itself vanishes at `q`. This is `shift` of `GevreyInverse` for operators
between two different spaces. -/
lemma coefficient_bound (c : ContDiff ℝ ∞ A)
    (ha : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n A p‖ ≤ a n)
    (nn : ∀ i, 0 ≤ a i) (q : P) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (A-fun _ => A q) q‖ ≤ a n := by
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,Pi.sub_apply,sub_self,norm_zero]
    exact nn _
  rw [iteratedFDeriv_sub (c.of_le (mod_cast le_top)) contDiff_const,
    iteratedFDeriv_const_of_ne h,sub_zero]
  exact ha q n h

/-- Derivative bounds at a base point from a frozen-coefficient identity. Let
`A : P → X →L[ℝ] Y`, `g : P → Y` and `u : P → X` be `C^∞`, fix `q : P`, and let `S : Y →L[ℝ] X`
be a bounded operator with `‖S‖ ≤ K` such that `u p = S (g p - (A p - A q) (u p))` for all `p`.
Let `a`, `f` be nonnegative sequences with `a 0 = 0` such that `‖Dⁿ A(p)‖ ≤ a n` for all `p` and
all `n ≠ 0`, and `‖Dⁿ g(q)‖ ≤ f n` for all `n` (at the point `q` only). Then for every order `n`,
`‖Dⁿ u(q)‖ ≤ envelope K a f n`, where `envelope K a f` solves the scalar recursion
`E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E (n - k))`. No invertibility of `A p` and no
completeness is assumed. Proved by strong induction on `n` with the Leibniz rule, as `solve_le`
of `GevreyInverse`. -/
theorem frozen_bound (c : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ g) (d : ContDiff ℝ ∞ u)
    (q : P) (S : Y →L[ℝ] X) (bound : ‖S‖ ≤ K)
    (eq : ∀ p, u p = S (g p - (A p-A q) (u p)))
    (zero : a 0=0) (nn : ∀ i, 0 ≤ a i) (np : ∀ i, 0 ≤ f i)
    (ha : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n A p‖ ≤ a n)
    (hf : ∀ n, ‖iteratedFDeriv ℝ n g q‖ ≤ f n)
    (n : ℕ) : ‖iteratedFDeriv ℝ n u q‖ ≤ envelope K a f n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hk := (norm_nonneg S).trans bound
    let R := A - fun _ => A q
    let B := fun p => R p (u p)
    have cr : ContDiff ℝ ∞ R := c.sub contDiff_const
    have cb : ContDiff ℝ ∞ B := cr.clm_apply d
    have en : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have m : ‖iteratedFDeriv ℝ n B q‖ ≤ leibniz a (envelope K a f) n := by
      apply (norm_iteratedFDeriv_clm_apply cr d q en).trans
      exact leibniz_mono (x:=fun i => ‖iteratedFDeriv ℝ i u q‖)
        (b:=fun i => ‖iteratedFDeriv ℝ i R q‖) zero (fun _ => norm_nonneg _)
        (envelope_nn hk zero nn np) (coefficient_bound c ha nn q) n ih
    have e : u = ⇑S ∘ (g-B) := funext eq
    rw [e,envelope_eq K zero,S.iteratedFDeriv_comp_left (f:=g-B) (b.sub cb).contDiffAt en]
    apply (S.norm_compContinuousMultilinearMap_le _).trans
    apply mul_le_mul bound _ (norm_nonneg _) hk
    rw [iteratedFDeriv_sub (b.of_le en) (cb.of_le en),Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (hf _) m)

end
end BoussinesqWholePlane.Gevrey
