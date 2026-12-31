/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# Gevrey sequences of order two

Scalar bookkeeping for the Gevrey bounds of order two in the independent parameters. A smooth
map `f` is measured through a sequence `a : ℕ → ℝ`, where `a m` bounds the unweighted supremum of
the `m`-th parameter derivative of `f`, and through the truncated weighted sums
`∑ m < N, w_m(r) * a m` with `w_m(r) = r^m / (m!)²`. A Gevrey bound `A` at radius `r` means that
these sums are at most `A` for every truncation length `N`; all estimates here hold for each fixed
`N`, hence uniformly in `N`. This module contains only real sequences and finite sums: no
functions or derivatives appear.

## Main definitions

* `Gevrey.weight`: the weight `w_n(r) = r^n / (n!)²`.
* `Gevrey.size`: the truncated weighted sum `∑ n < N, w_n(r) * a n`.
* `Gevrey.leibniz`: the binomial convolution `∑ k ≤ n, (n choose k) * a k * b (n - k)`, the bound
  that the Leibniz rule gives for the `n`-th derivative of a product (bilinear operation of norm
  at most 1).

## Main results

* `Gevrey.binomial`: `w_n(r) * (n choose k) ≤ w_k(r) * w_{n-k}(r)` for `r ≥ 0` and `k ≤ n`.
* `Gevrey.product`: for `r ≥ 0` and nonnegative sequences, the size of a binomial convolution is
  at most the product of the sizes, so that Gevrey bounds at a common radius multiply.
* `Gevrey.absorb`: if `x ≤ K * (f + a ⋆ x)` termwise below `N` and `K * size r N a ≤ 1/2`, then
  `size r N x ≤ 2 * K * size r N f`.

Companion: Section "Two estimates for the same field" (page 13), the weights and the product
bound following the definition of the Gevrey bound of order two.
-/
namespace BoussinesqWholePlane.Gevrey
open Finset
noncomputable section

/-- The Gevrey weight of order two, `w_n(r) = r^n / (n!)²`, attached to derivatives of order `n`
at radius `r`. -/
def weight (r : ℝ) (n : ℕ) := r^n / (n.factorial : ℝ)^2
/-- The truncated Gevrey sum `∑ n < N, w_n(r) * a n` of a real sequence `a` at radius `r`, with
`w_n(r) = r^n / (n!)²`. Only the first `N` terms `a 0, …, a (N - 1)` enter; a Gevrey bound is a
bound on this quantity that is uniform in `N`. -/
def size (r : ℝ) (N : ℕ) (a : ℕ → ℝ) := ∑ n ∈ range N, weight r n * a n
/-- The binomial convolution `(a ⋆ b) n = ∑ k ≤ n, (n choose k) * a k * b (n - k)` of two real
sequences. If `a k` and `b k` bound the `k`-th derivatives of two factors, this bounds the `n`-th
derivative of their product by the Leibniz rule (for a bilinear operation of norm at most 1). -/
def leibniz (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * a k * b (n-k)

variable {r : ℝ} (hr : 0 ≤ r)

include hr
/-- For `r ≥ 0` the weight `r^n / (n!)²` is nonnegative. -/
theorem weight_nonneg (n : ℕ) : 0 ≤ weight r n := by
  unfold weight
  positivity

/-- Submultiplicativity of the weights against binomial coefficients: for `r ≥ 0` and `k ≤ n`,
`w_n(r) * (n choose k) ≤ w_k(r) * w_{n-k}(r)` with `w_n(r) = r^n / (n!)²`. Indeed
`w_k(r) * w_{n-k}(r) = w_n(r) * (n choose k)²`, so the claim follows from `1 ≤ (n choose k)`.
This is the inequality behind the product estimate `product`. -/
theorem binomial {k n : ℕ} (h : k ≤ n) :
    weight r n * n.choose k ≤ weight r k * weight r (n-k) := by
  have f : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have c : (1:ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos h
  unfold weight
  rw [← f, show r^n = r^k * r^(n-k) by rw [← pow_add,Nat.add_sub_of_le h]]
  have p : 0 < (n.choose k : ℝ) := by linarith
  have k₁ : (0:ℝ) < k.factorial := by positivity
  have k₂ : (0:ℝ) < (n-k).factorial := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ r^k * r^(n-k) by positivity)]

/-- Monotonicity of the truncated Gevrey sum: for `r ≥ 0`, if `a i ≤ b i` for all `i < N` then
`size r N a ≤ size r N b`. -/
theorem mono {N : ℕ} {a b : ℕ → ℝ} (h : ∀ i < N, a i ≤ b i) :
    size r N a ≤ size r N b := by
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (weight_nonneg hr i)

/-- Product estimate: for `r ≥ 0` and nonnegative sequences `a`, `b`, the truncated Gevrey sum
of the binomial convolution satisfies `size r N (leibniz a b) ≤ size r N a * size r N b` for every
truncation length `N`. Hence two Gevrey bounds at the same radius multiply under a bilinear
operation of norm at most 1. -/
theorem product (N : ℕ) {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    size r N (leibniz a b) ≤ size r N a * size r N b := by
  let u := fun i => weight r i * a i
  let v := fun i => weight r i * b i
  have hu (i : ℕ) : 0 ≤ u i := mul_nonneg (weight_nonneg hr i) (ha i)
  have hv (i : ℕ) : 0 ≤ v i := mul_nonneg (weight_nonneg hr i) (hb i)
  calc
    _ ≤ ∑ n ∈ range N, ∑ k ∈ range (n+1), u k * v (n-k) := by
      apply sum_le_sum
      intro n _
      unfold leibniz
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      unfold u v
      linarith [mul_le_mul_of_nonneg_right (binomial hr hk') (mul_nonneg (ha k) (hb (n-k)))]
    _ = ∑ m ∈ range N, ∑ k ∈ range (N-m), u m * v k :=
      sum_range_diag_flip N (fun i j => u i * v j)
    _ ≤ (∑ m ∈ range N, u m) * ∑ k ∈ range N, v k := by
      rw [sum_mul]
      apply sum_le_sum
      intro m _
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        (fun k _ _ => mul_nonneg (hu m) (hv k))
    _ = _ := rfl

/-- Absorption of a small convolution term. Let `r ≥ 0`, `K ≥ 0`, and let `a`, `x` be nonnegative
sequences with `K * size r N a ≤ 1/2`. If `x i ≤ K * (f i + (a ⋆ x) i)` for all `i < N`, where
`⋆` is the binomial convolution `leibniz`, then `size r N x ≤ 2 * K * size r N f`. No sign
condition on `f` is needed, and `a 0 = 0` is not assumed.

Intended reading (differentiated inverse estimate): `x` bounds the parameter derivatives of the
solution of a linear equation, `f` those of the data, `K` bounds the inverse at order zero, and
`a` bounds the positive-order derivatives of the operator, with `a 0 = 0` in that application.
For the Jacobi solve, `a` is the sum of the positive-order block derivatives. -/
theorem absorb {N : ℕ} {a f x : ℕ → ℝ} {K : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) (hK : 0 ≤ K)
    (small : K * size r N a ≤ 1/2)
    (step : ∀ i < N, x i ≤ K * (f i + leibniz a x i)) :
    size r N x ≤ 2*K * size r N f := by
  have pos : 0 ≤ size r N x := sum_nonneg (fun i _ => mul_nonneg (weight_nonneg hr i) (hx i))
  have e : size r N x ≤ K * (size r N f + size r N (leibniz a x)) := by
    unfold size
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (step i (mem_range.mp hi)) (weight_nonneg hr i)]
  linarith [mul_le_mul_of_nonneg_left (product hr N ha hx) hK,mul_le_mul_of_nonneg_right small pos]

end
end BoussinesqWholePlane.Gevrey
