/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Gevrey

/-!
# A single majorant for a family of parameter-dependent linear solves

Derivative bounds for the solution `u` of a parameter-dependent linear equation obey a
recursive inequality of the form `x n ≤ K * (f n + ∑ k ≤ n, (n choose k) * a k * x (n - k))`,
where `a 0 = 0`, so that the right-hand side only involves `x i` with `i < n`
(`K` bounds the inverse at order zero, `a k` the order-`k` derivatives of the coefficients and
`f n` the order-`n` derivatives of the data). This module solves that recursion with equality.
The resulting sequence `envelope K a f` depends only on `K`, `a` and `f`, hence is one
majorant valid for every solve with these bounds, and its truncated Gevrey-2 sizes
`size r N`, with weights `r ^ n / (n !) ^ 2`, are controlled by those of `f`.

## Main definitions

* `envelope`: the sequence `E` defined by strong recursion, which for `a 0 = 0` satisfies
  `E n = K * (f n + leibniz a E n)`.

## Main results

* `past`, `leibniz_mono`: when `a 0 = 0`, the Leibniz sum `leibniz a x n` depends only on the
  values `x i` with `i < n`, and is monotone in them and in nonnegative coefficients.
* `envelope_eq`, `envelope_nn`: the fixed-point equation (for `a 0 = 0`) and the nonnegativity
  of the envelope (for `K`, `a`, `f` nonnegative).
* `envelope_bound`: `size r N (envelope K a f) ≤ 2 * K * size r N f` when `r`, `K`, `a`, `f`
  are nonnegative, `a 0 = 0` and `K * size r N a ≤ 1 / 2`.

The envelope is the majorant in the derivative bounds of `GevreyInverse`, `GevreyFreeze` and
`GevreyBilinear`.
-/
namespace BoussinesqWholePlane.Gevrey
open Finset
noncomputable section

variable {a f x y : ℕ → ℝ} {K r : ℝ}

/-- If `a 0 = 0` and the sequences `x`, `y` agree at all indices `i < n`, then the Leibniz sums
`∑ k ≤ n, (n choose k) * a k * x (n - k)` and `∑ k ≤ n, (n choose k) * a k * y (n - k)` are
equal: the only term involving index `n` of `x` or `y` carries the factor `a 0`. -/
lemma past (zero : a 0=0) (n : ℕ) (h : ∀ i < n, x i=y i) :
    leibniz a x n = leibniz a y n := by
  unfold leibniz
  apply sum_congr rfl
  intro i hi
  by_cases e : i=0
  · simp [e,zero]
  rw [h _ (by have := mem_range.mp hi; omega : n-i < n)]

/-- Monotonicity of the Leibniz sum `leibniz c z n = ∑ k ≤ n, (n choose k) * c k * z (n - k)` in
both arguments, using only earlier indices of the second: if `a 0 = 0`, `0 ≤ b i ≤ a i` and
`0 ≤ y i` for all `i`, and `x i ≤ y i` for all `i < n`, then `leibniz b x n ≤ leibniz a y n`.
No sign condition on `x` is needed. -/
lemma leibniz_mono {b : ℕ → ℝ} (zero : a 0=0)
    (ax : ∀ i, 0 ≤ b i) (by' : ∀ i, 0 ≤ y i) (ba : ∀ i, b i ≤ a i)
    (n : ℕ) (h : ∀ i < n, x i ≤ y i) : leibniz b x n ≤ leibniz a y n := by
  apply sum_le_sum
  intro i hi
  by_cases e : i=0
  · have z := le_antisymm ((ba _).trans (le_of_eq zero)) (ax _)
    simp [e,zero,z]
  have g := h _ (by have := mem_range.mp hi; omega : n-i<n)
  exact (mul_le_mul_of_nonneg_left g (mul_nonneg (by positivity) (ax _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ba i) (by positivity)) (by' _))

/-- The envelope sequence `E = envelope K a f`, defined by strong recursion on `n` as
`E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E' (n - k))`, where `E' i = E i` for `i < n` and
`E' i = 0` for `i ≥ n`. Thus the `k = 0` term contributes nothing by definition, whatever `a 0`
is, and when `a 0 = 0` the sequence satisfies `E n = K * (f n + leibniz a E n)` (see
`envelope_eq`). In the uses in `GevreyInverse` and `GevreyFreeze`, `K` bounds the norm of the
undifferentiated solution operator, `a k` the order-`k` derivatives of the coefficients and `f n`
the order-`n` derivatives of the data. -/
def envelope (K : ℝ) (a f : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.strongRec (motive:=fun _ => ℝ) (fun k y =>
    K*(f k+leibniz a (fun i => if h : i<k then y i h else 0) k)) n

/-- Fixed-point equation for the envelope `E = envelope K a f`: if `a 0 = 0` then for every `n`,
with no sign conditions, `E n = K * (f n + ∑ k ≤ n, (n choose k) * a k * E (n - k))`. -/
lemma envelope_eq (K : ℝ) (zero : a 0=0) (f : ℕ → ℝ) (n : ℕ) :
    envelope K a f n = K*(f n+leibniz a (envelope K a f) n) := by
  unfold envelope
  rw [Nat.strongRec_eq]
  congr 2
  exact past zero n (by intro i hi; simp [hi])

/-- The envelope is nonnegative: if `0 ≤ K`, `a 0 = 0`, and `0 ≤ a i`, `0 ≤ f i` for all `i`,
then `0 ≤ envelope K a f i` for all `i`. -/
lemma envelope_nn (hk : 0 ≤ K) (zero : a 0=0) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i) :
    ∀ i, 0 ≤ envelope K a f i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [envelope_eq K zero]
    apply mul_nonneg hk
    apply add_nonneg (hf _)
    apply sum_nonneg
    intro i hi
    by_cases e : i=0
    · simp [e,zero]
    exact mul_nonneg (mul_nonneg (by positivity) (ha _))
      (ih _ (by have := mem_range.mp hi; omega : n-i<n))

/-- Gevrey-2 bound for the envelope. Let `0 ≤ r`, `0 ≤ K`, `a 0 = 0`, and `0 ≤ a i`, `0 ≤ f i`
for all `i`. If for a truncation length `N` the smallness condition
`K * ∑ n < N, r ^ n / (n !) ^ 2 * a n ≤ 1 / 2` holds, then
`size r N (envelope K a f) ≤ 2 * K * size r N f`, where
`size r N x = ∑ n < N, r ^ n / (n !) ^ 2 * x n`. This is `absorb` applied to the fixed-point
equation `envelope_eq`; it turns a Gevrey bound on the data into one on the common majorant. -/
theorem envelope_bound (hr : 0 ≤ r) (hk : 0 ≤ K) (zero : a 0=0)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i)
    (N : ℕ) (small : K * size r N a ≤ 1/2) :
    size r N (envelope K a f) ≤ 2*K*size r N f :=
  absorb hr ha (envelope_nn hk zero ha hf) hk small
    (fun i _ => (envelope_eq K zero f i).le)

end
end BoussinesqWholePlane.Gevrey
