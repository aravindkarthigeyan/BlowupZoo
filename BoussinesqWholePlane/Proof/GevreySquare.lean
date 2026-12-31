/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.GevreyInverse

/-!
# Positive derivative budget for a bilinear expression

Throughout the `Gevrey` namespace a sequence `c : ℕ → ℝ` is a derivative budget: `c n` bounds the
`n`-th derivative of some map, and `size r N c = ∑_{n<N} r^n/(n!)² · c n` is its truncated weighted
sum. This module isolates the part of a budget carried by derivatives of positive order and
estimates the positive-order budget of a quadratic expression `B (v, v)`, where `B` is a bounded
bilinear map with `‖B‖ ≤ L` and `v` has budget `c`.

The outcome, `quadratic_small`, is the smallness hypothesis of `envelope_bound`, the absorption
step for a parameter-dependent inverse. It is consumed by `solve_quadratic` in
`BoussinesqWholePlane.Proof.GevreyBilinear`, which solves `B (v p, v p) x = g p` with Gevrey
control of the solution in the parameter `p`.

## Main definitions

* `positive`: the budget `c` with its order-zero entry replaced by `0`.
* `quadratic`: `L` times the positive-order part of the Leibniz square `leibniz c c`; it bounds
  the derivatives of order `n ≠ 0` of `p ↦ B (v p, v p)` (`positive_deriv` in `GevreyBilinear`).

## Main results

* `size_split`, `size_factor`, `size_nn`: splitting off the order-zero term, homogeneity and
  nonnegativity of the weighted sum `size`.
* `quadratic_size`: for `r ≥ 0`, `L ≥ 0` and `c ≥ 0`,
  `size r N (quadratic L c) ≤ L · (2 c 0 + x) · x` with `x = size r N (positive c)`.
* `quadratic_small`: if moreover `1 ≤ K`, `L ≤ 9 K²`, `c 0 ≤ K` and `6000 K¹⁵ · x ≤ 1`, then
  `74 K¹² · size r N (quadratic L c) ≤ 1/2`.
-/
namespace BoussinesqWholePlane.Gevrey
open Finset
noncomputable section

variable {r L K : ℝ} {c : ℕ → ℝ}

/-- The positive-order part of a derivative budget `c : ℕ → ℝ`: the sequence equal to `0` at
`n = 0` and to `c n` for `n ≥ 1`. -/
def positive (c : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else c n

/-- The positive-order part of any sequence vanishes at index `0`. -/
lemma positive_zero (c : ℕ → ℝ) : positive c 0 = 0 := by simp [positive]

/-- For any real `r` and any sequence `c`, a weighted sum with at least one term splits off its
order-zero term: `size r (N+1) c = c 0 + size r (N+1) (positive c)`, where
`size r M c = ∑_{n<M} r^n/(n!)² · c n` (the weight at `n = 0` is `1`). -/
lemma size_split (r : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    size r (N+1) c = c 0 + size r (N+1) (positive c) := by
  simp [size, sum_range_succ', positive, weight, add_comm]

/-- The weighted sum is homogeneous: `size r N (L · c) = L · size r N c` for all real `L`, `r`,
every sequence `c` and every truncation `N`. -/
lemma size_factor (L r : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    size r N (fun n => L*c n) = L * size r N c := by
  rw [size, size, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- If `0 ≤ r` and `c n ≥ 0` for all `n`, then the weighted sum
`size r N c = ∑_{n<N} r^n/(n!)² · c n` is nonnegative for every `N`. -/
lemma size_nn (hr : 0 ≤ r) (hc : ∀ n, 0 ≤ c n) (N : ℕ) : 0 ≤ size r N c :=
  sum_nonneg (fun i _ => mul_nonneg (weight_nonneg hr i) (hc i))

/-- The positive-order budget of a quadratic expression: `quadratic L c 0 = 0` and, for `n ≥ 1`,
`quadratic L c n = L · ∑_{k≤n} (n choose k) · c k · c (n-k)`. When `B` is a bounded bilinear map
with `‖B‖ ≤ L` and `v` is a `C^∞` map with `‖Dⁿ v(p)‖ ≤ c n` for all `p` and `n`, this bounds the
norm of the `n`-th derivative of `p ↦ B (v p, v p)` for `n ≠ 0` (`positive_deriv` in
`GevreyBilinear`). -/
def quadratic (L : ℝ) (c : ℕ → ℝ) (n : ℕ) := L * positive (leibniz c c) n

/-- The quadratic budget has no order-zero entry: `quadratic L c 0 = 0` for all `L` and `c`. -/
lemma quadratic_zero (L : ℝ) (c : ℕ → ℝ) : quadratic L c 0=0 := by
  rw [quadratic,positive_zero,mul_zero]

/-- If `0 ≤ L` and `c n ≥ 0` for all `n`, then every entry `quadratic L c i` is nonnegative. -/
lemma quadratic_nn (hl : 0 ≤ L) (hc : ∀ n, 0 ≤ c n) (i : ℕ) :
    0 ≤ quadratic L c i := by
  apply mul_nonneg hl
  unfold positive
  split
  · exact le_rfl
  · exact sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (by positivity) (hc k)) (hc _))

/-- Weighted size of the quadratic budget. If `0 ≤ r`, `0 ≤ L` and `c n ≥ 0` for all `n`, then
for every `N`, writing `x = size r N (positive c)`,
`size r N (quadratic L c) ≤ L · (2 · c 0 + x) · x`. This is the submultiplicativity of `size`
under the Leibniz product (`product`) with the order-zero term `c 0 · c 0` removed. -/
lemma quadratic_size (hr : 0 ≤ r) (hl : 0 ≤ L) (hc : ∀ n, 0 ≤ c n)
    (N : ℕ) :
    size r N (quadratic L c) ≤
      L*((2*c 0+size r N (positive c))*size r N (positive c)) := by
  cases N with
  | zero => simp [size]
  | succ N =>
    unfold quadratic
    rw [size_factor]
    apply mul_le_mul_of_nonneg_left _ hl
    have p := product hr (N+1) hc hc
    rw [size_split r (leibniz c c), size_split r c] at p
    have z : leibniz c c 0 = c 0 * c 0 := by simp [leibniz]
    rw [z] at p
    linarith only [p]

/-- Smallness of the quadratic budget. Assume `0 ≤ r`, `1 ≤ K`, `0 ≤ L ≤ 9 K²`, `c n ≥ 0` for all
`n` and `c 0 ≤ K`. If for some `N` the positive-order part satisfies
`6000 K¹⁵ · size r N (positive c) ≤ 1`, then `74 K¹² · size r N (quadratic L c) ≤ 1/2`. This is
the smallness hypothesis of `envelope_bound` with constant `74 K¹²`, as used in
`solve_quadratic`. -/
lemma quadratic_small (hr : 0 ≤ r) (hk : 1 ≤ K) (hl : 0 ≤ L)
    (l : L ≤ 9*K^2) (hc : ∀ n, 0 ≤ c n) (b : c 0 ≤ K)
    (N : ℕ) (s : 6000*K^15 * size r N (positive c) ≤ 1) :
    (74*K^12) * size r N (quadratic L c) ≤ 1/2 := by
  set x := size r N (positive c)
  have h : 0 ≤ x := size_nn hr (fun n => by
    unfold positive
    split
    · exact le_rfl
    · exact hc _) _
  have p : 1 ≤ K^15 := one_le_pow₀ hk
  have e : x ≤ K := by linarith only [hk,s,mul_le_mul_of_nonneg_right p h,h]
  have g : (2*c 0+x)*x ≤ (3*K)*x := mul_le_mul_of_nonneg_right (by linarith) h
  calc
    _ ≤ (74*K^12) * (L*((2*c 0+x)*x)) :=
      mul_le_mul_of_nonneg_left (quadratic_size hr hl hc N) (by positivity)
    _ ≤ (74*K^12) * ((9*K^2)*((3*K)*x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left g hl).trans
        (mul_le_mul_of_nonneg_right l (by positivity))
    _ ≤ _ := by linarith only [s]

end
end BoussinesqWholePlane.Gevrey
