/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Gevrey

/-!
# Derivative weights and radii in the Gevrey estimates

Scalar inequalities for the Gevrey-order-two weights `weight r n = r^n / (n!)²` and the truncated
weighted sums `size r N a = ∑_{n<N} weight r n * a n` of `BoussinesqWholePlane.Proof.Gevrey`.
Here `a n` stands for an (unweighted) bound on the derivatives of order `n` of some quantity.
The module shows that one derivative can be paid for by shrinking the radius from `r` to `s < r`,
at the cost of the factor `4r / (r-s)²`, and passes the truncated absorption estimate
`Gevrey.absorb` to the full series.

## Main results

* `geom_sq`: `(n+1)² tⁿ (1-t)² ≤ 4` for `0 ≤ t ≤ 1`.
* `derivative_weight`: `weight s n * (r-s)² ≤ 4r * weight r (n+1)` for `0 ≤ s < r`.
* `derivative_size`: the same loss of radius for the truncated sums of a shifted sequence.
* `inverse`: summability and the bound `∑ wₙ xₙ ≤ 2K ∑ wₙ fₙ` (with `wₙ = weight r n`) for
  nonnegative sequences satisfying the recursive inequality `xᵢ ≤ K (fᵢ + leibniz a x i)`, when
  `K * size r N a ≤ 1/2` for all `N` and `∑ wₙ fₙ` converges.
-/

namespace BoussinesqWholePlane.Gevrey
open Finset Filter Topology
noncomputable section

/-- For `0 ≤ u ≤ 1` and every `n`, `(n+1) uⁿ (1-u) ≤ 1`: each of the `n+1` terms of the geometric
sum `∑_{i≤n} uⁱ` is at least `uⁿ`, and `(1-u) ∑_{i≤n} uⁱ = 1 - u^(n+1) ≤ 1`. -/
private theorem geom {u : ℝ} (h : 0 ≤ u) (k : u ≤ 1) (n : ℕ) :
    (n+1 : ℝ)*u^n*(1-u) ≤ 1 := by
  have e : (n+1 : ℝ) * u^n ≤ ∑ i ∈ range (n+1), u^i := by
    calc
      _ = ∑ _i ∈ range (n+1), u^n := by simp
      _ ≤ _ := sum_le_sum (fun i hi => pow_le_pow_of_le_one h k
        (Nat.le_of_lt_succ (mem_range.mp hi)))
  linarith [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr k),geom_sum_mul u (n+1),
    pow_nonneg h (n+1)]

/-- For `0 ≤ t ≤ 1` and every `n`, `(n+1)² tⁿ (1-t)² ≤ 4`. This is the scalar inequality behind
the loss of radius in `derivative_weight`, with `t = s/r`. -/
theorem geom_sq {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) (n : ℕ) :
    (n+1 : ℝ)^2 * t^n * (1-t)^2 ≤ 4 := by
  let u := Real.sqrt t
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have uk : u ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using k⟩
  have us : u^2 = t := Real.sq_sqrt h
  have ht : 0 ≤ 1-u := by linarith
  have m := mul_le_mul (geom hu uk n) (show 1+u ≤ 2 by linarith) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1)
  calc
    _ = ((n+1 : ℝ)*u^n*(1-u)*(1+u))^2 := by rw [← us]; ring
    _ ≤ (1*2:ℝ)^2 := pow_le_pow_left₀ (by positivity) m 2
    _ = _ := by norm_num

/-- Loss of radius for one derivative: for `0 ≤ s < r` and every `n`, the Gevrey weights
`weight ρ n = ρ^n / (n!)²` satisfy `weight s n * (r-s)² ≤ 4r * weight r (n+1)`. -/
theorem derivative_weight {s r : ℝ} (hs : 0 ≤ s) (h : s < r) (n : ℕ) :
    weight s n * (r-s)^2 ≤ 4*r * weight r (n+1) := by
  have hr : 0 < r := by linarith
  have a := geom_sq (div_nonneg hs hr.le) ((div_le_one hr).mpr h.le) n
  rw [div_pow, show 1 - s / r = (r-s)/r by field_simp, div_pow] at a
  have p : (0:ℝ) < n.factorial := by positivity
  field_simp at a
  unfold weight
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  rw [pow_succ r n]
  linarith

/-- Loss of radius for the truncated Gevrey sums of a shifted sequence: if `0 ≤ s < r` and
`a i ≥ 0` for all `i`, then for every `N`
`(∑_{n<N} weight s n * a (n+1)) * (r-s)² ≤ 4r * ∑_{n<N+1} weight r n * a n`.
Thus the size at radius `s` of the sequence of bounds for a derivative is controlled by
`4r / (r-s)²` times the size at the larger radius `r` of the original sequence. -/
theorem derivative_size {s r : ℝ} (hs : 0 ≤ s) (h : s < r)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (N : ℕ) :
    size s N (fun i => a (i+1)) * (r-s)^2 ≤ 4*r * size r (N+1) a := by
  have hr : 0 < r := by linarith
  unfold size
  rw [sum_mul,sum_range_succ' (fun n => weight r n * a n),mul_add,mul_sum]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
    (mul_nonneg (weight_nonneg hr.le _) (ha _)))
  exact sum_le_sum (fun i _ => by
    linarith [mul_le_mul_of_nonneg_right (derivative_weight hs h i) (ha (i+1))])

/-- Absorption estimate for the full weighted series, without assuming summability of `x`.
Let `r ≥ 0`, `K ≥ 0` and let `a`, `x`, `f` be nonnegative sequences such that
`K * size r N a ≤ 1/2` for every truncation length `N`, the series `∑ weight r n * f n`
converges, and `x i ≤ K * (f i + leibniz a x i)` for every `i`, where
`leibniz a x i = ∑_{k≤i} (i choose k) * a k * x (i-k)`. Then `∑ weight r n * x n` converges and
is at most `2K * ∑ weight r n * f n`. This is the limit `N → ∞` of the truncated estimate
`absorb`, applied for every `N`; in the reading given there (the Jacobi solve), `K` bounds the
inverse at order zero and `a` collects the positive-order derivatives of the operator. -/
theorem inverse {r K : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ K) {a x f : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hx : ∀ n, 0 ≤ x n) (hf : ∀ n, 0 ≤ f n)
    (small : ∀ N, K * size r N a ≤ 1/2)
    (fin : Summable (fun n => weight r n * f n))
    (step : ∀ i, x i ≤ K * (f i + leibniz a x i)) :
    Summable (fun n => weight r n * x n) ∧
      (∑' n, weight r n * x n) ≤ 2*K * ∑' n, weight r n * f n := by
  have h (N : ℕ) : size r N x ≤ 2*K * ∑' n, weight r n * f n :=
    (absorb hr ha hx hk (small N) (fun i _ => step i)).trans
      (mul_le_mul_of_nonneg_left (fin.sum_le_tsum _ (fun i _ =>
        mul_nonneg (weight_nonneg hr i) (hf i))) (by positivity))
  have z : Summable (fun n => weight r n * x n) :=
    summable_of_sum_range_le (fun n => mul_nonneg (weight_nonneg hr n) (hx n)) h
  exact ⟨z,le_of_tendsto z.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

end
end BoussinesqWholePlane.Gevrey
