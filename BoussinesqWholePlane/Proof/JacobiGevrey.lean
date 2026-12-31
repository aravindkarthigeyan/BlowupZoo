/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiParam

/-!
# Gevrey inversion of a two-point boundary problem on Hilbert spaces

For Jacobi data `d : Data V E T K` on real Hilbert spaces `V`, `E` (operator-valued coefficients
`F`, `G = F'`, `H = F''`, `C` on `[0, T]`, all of norm at most `K`), the Jacobi operator
`d.operator` sends a continuous acceleration `x : [0, T] → V` to
`t ↦ F(t)* (F v)''(t) - C(t)* F(t) v(t)`, where `v` is the Dirichlet curve with `v'' = x` and
`v(0) = v(T) = 0`. This module solves the two-point boundary problem `(D p).operator (x p) = g p`
for a smooth family `D p`, `g p` over a normed parameter space `P`, and bounds all parameter
derivatives of the solution, of its position and of its velocity in the weighted sums
`Gevrey.size r N a = ∑ n < N, r^n / (n!)² * a n`. It is the final statement of the abstract
Jacobi inversion; in `Proof.Field` (`Ready.solve`) it is applied, fiber by fiber, to the
projected Jacobi problem whose right-hand side is the divergence-free projection of the force.

## Main results

* `transport_bound`: composing with a bounded linear map of norm at most `b` multiplies a bound
  on the `n`-th parameter derivative by `b`.
* `gevrey_jacobi`: existence, uniqueness, smoothness in the parameter and Gevrey bounds for the
  solution family, with loss factor `148 * K^12`.

Companion: "Uniform parameter derivatives" (page 19 of the proof companion).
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

omit [CompleteSpace V] [CompleteSpace E] in
/-- Parameter-derivative bounds pass through a bounded linear map. Let `L` be a continuous linear
map on the path space `C([0, T]; V)` with `‖L‖ ≤ b`, and let `g : P → C([0, T]; V)` be smooth
(`C^∞`) on the real normed space `P`. If at a point `p` the `n`-th iterated Fréchet derivative
of `g` has norm at most `f n`, then that of `L ∘ g` at `p` has norm at most `b * f n`.
This is `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` specialized to the path space, with
`‖L‖` weakened to the bound `b`. -/
lemma transport_bound (L : Path T V →L[ℝ] Path T V) {b : ℝ} (h : ‖L‖ ≤ b)
    (s : ContDiff ℝ ∞ g) (p : P) (n : ℕ)
    (u : ‖iteratedFDeriv ℝ n g p‖ ≤ f n) :
    ‖iteratedFDeriv ℝ n (⇑L ∘ g) p‖ ≤ b * f n :=
  (L.norm_iteratedFDeriv_comp_left s.contDiffAt (mod_cast le_top)).trans
    (mul_le_mul h u (norm_nonneg _) ((norm_nonneg L).trans h))

set_option maxHeartbeats 450000 in
-- The limit is raised above Lean's default of 200000 heartbeats (it is below the library-wide
-- 800000): unifying the long existential conclusion with `solution_bound` and `realize` is slow.
/-- Gevrey inversion of the Jacobi two-point boundary problem, uniformly in a parameter.
Let `V`, `E` be real Hilbert spaces, `P` a real normed space, `D p : Data V E T K` a family of
Jacobi data and `g p ∈ C([0, T]; V)` a family of right-hand sides, with `0 < T` and `0 ≤ r`.
Assume that the coefficient block `p ↦ (D p).block = (F, G, H, C)` restricted to `[0, T]` (a
point of `(C([0, T]; V →L E))⁴`, normed by the largest of the four sup norms over `[0, T]` of
the operator norm) is smooth (`C^∞`) in `p`, that its `n`-th parameter
derivative has norm at most `c n` at every `p` for every order `n ≠ 0` (order zero is bounded by
`K` by the definition of `Data`), and that these positive-order budgets are small:
`6000 * K^15 * ∑ 0 < n < N, r^n / (n!)² * c n ≤ 1` for all `N`. Assume also that `g` is smooth
with `n`-th derivative bounded in norm by `f n` at every `p`, for all `n`.

Then there is a family of accelerations `x p ∈ C([0, T]; V)` such that:
* `(pos (x p), vel (x p), extend (x p))` is a Dirichlet curve (`Curve T`): position `v` with
  `v(0) = v(T) = 0`, velocity `v'` and acceleration `v'' = x p` on `[0, T]` (`extend` continues
  a path on `[0, T]` to all of `ℝ` by its endpoint values);
* for every `t ∈ [0, T]` the Jacobi equation `F* (H v + 2 G v' + F v'') - C* F v = g p` holds
  at `t` (`Data.value`; since `G = F'`, `H = F''` this is `F* (F v)'' - C* F v = g p`);
* `x p` is the only path `y` with `(D p).operator y = g p`;
* `x`, the position `position ∘ x` and the velocity `velocity ∘ x` are smooth in `p`;
* there is a nonnegative sequence `w` bounding at every `p` and every order `n` the `n`-th
  parameter derivative of `x` by `w n`, of the position by `2 * T^2 * w n` and of the velocity
  by `2 * T * w n`, with `Gevrey.size r N w ≤ 148 * K^12 * Gevrey.size r N f` for all `N`.

Here `Gevrey.size r N a = ∑ n < N, r^n / (n!)² * a n`. -/
theorem gevrey_jacobi
    (ht : 0 < T) (hr : 0 ≤ r) (sm : ContDiff ℝ ∞ (fun p => (D p).block))
    (h : ∀ p n, n ≠ 0 → ‖iteratedFDeriv ℝ n (fun q => (D q).block) p‖ ≤ c n)
    (small : ∀ N, 6000*K^15 * Gevrey.size r N (Gevrey.positive c) ≤ 1)
    (sg : ContDiff ℝ ∞ g) (hg : ∀ p n, ‖iteratedFDeriv ℝ n g p‖ ≤ f n) :
    ∃ x : P → Path T V,
      (∀ p, Curve T (pos ht (x p)) (vel ht (x p)) (extend ht (x p))) ∧
      (∀ p t, t ∈ Icc 0 T →
        (D p).value t (pos ht (x p) t) (vel ht (x p) t) (extend ht (x p) t)
          = extend ht (g p) t) ∧
      (∀ p y, (D p).operator y = g p → y = x p) ∧
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ (⇑(position ht) ∘ x) ∧ ContDiff ℝ ∞ (⇑(velocity ht) ∘ x) ∧
      ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
        (∀ p n, ‖iteratedFDeriv ℝ n x p‖ ≤ w n ∧
          ‖iteratedFDeriv ℝ n (⇑(position ht) ∘ x) p‖ ≤ 2*T^2*w n ∧
          ‖iteratedFDeriv ℝ n (⇑(velocity ht) ∘ x) p‖ ≤ 2*T*w n) ∧
        (∀ N, Gevrey.size r N w ≤ 148*K^12*Gevrey.size r N f) := by
  let a : ℕ → ℝ := fun n => if n=0 then K else c n
  have e (p : P) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun q => (D q).block) p‖ ≤ a n := by
    by_cases hn : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero]
      simpa [a] using (D p).block_le
    simpa [a,hn] using h p n hn
  have s : Gevrey.positive a = Gevrey.positive c := by
    funext n
    by_cases hn : n = 0 <;> simp [Gevrey.positive,a,hn]
  obtain ⟨sx,w,hw,b,m⟩ := solution_bound hr sm e (by simp [a]) (by rw [s]; exact small) sg hg
  refine ⟨solution D g,fun p => realize ht _,?_,?_,sx,
    (position ht).contDiff.comp sx,(velocity ht).contDiff.comp sx,w,hw,?_,m⟩
  · intro p t h'
    rw [extend_eq ht _ _ h',extend_eq ht _ _ h']
    have v := DFunLike.congr_fun (solution_eq D g p) (⟨t,h'⟩ : Icc (0:ℝ) T)
    rw [Data.operator_apply] at v
    exact v
  · intro p y hy
    exact (isUnit_iff_bijective.mp (D p).unit_operator).1 (hy.trans (solution_eq D g p).symm)
  · intro p n
    exact ⟨b p n,transport_bound _ (pos_norm ht) sx p n (b p n),
      transport_bound _ (vel_norm ht) sx p n (b p n)⟩

end
end BoussinesqWholePlane.Endpoint
