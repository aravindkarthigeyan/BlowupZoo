/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Covector
/-!
# The returned wave in the clock of the next shear

This module sets up the rescaled covector system on the window that follows a return, and proves
that the rescaled covector hardly moves there. It formalizes the first step of the companion
subsection "How the returned wave becomes the next shear" (`local.tex`, companion page 46).

Normalization. Let `t₀` be the return time, `g` the new shear rate, `G = g²`, and `(δ, L)` the
new unit direction with `ρ = √L`. The covector `k` is divided by `K₀ = |k(t₀)|`, time is replaced
by the clock `x = δ ρ g (t - t₀)` with `x ∈ [0, 3]`, the amplitude `B` is divided by `B(t₀)`, the
companion scalar `A` is rescaled to `e A / g` where `e K₀ B(t₀) = G` (the companion writes `η`
for `e`, `ζ` for the clock and primes on the parameters of the new shear), and the buoyancy
coefficient `β` becomes the flux `β / (G K₀)`. The structure `Returned` records the resulting
system abstractly; it is instantiated from an actual trajectory by `Fiber.After.returned` in
`Proof/Transit.lean`.

## Main definitions

* `Returned`: the rescaled data `(X, Y, V, W, A, B)` on `[0, 3]` with its initial values,
  differential equations and smallness bounds.
* `Returned.p`: the squared length `X² + Y²` of the rescaled covector.

## Main results

* `Returned.pair_change`: `|X + δ| ≤ δ¹⁴` and `|Y + L| ≤ δ¹⁴` on `[0, 3]`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}

/-- Mean value bound on the window `[0, 3]`: if `f` has derivative `g x` at every `x ∈ [0, 3]` and
`|g x| ≤ C` there, with `0 ≤ C`, then `|f x - f 0| ≤ 3 C` for every `x ∈ [0, 3]`. This is
`window_variation` without the normalization `f 0 = 0`, hence Mathlib's mean value inequality
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` specialized to real functions on `Icc 0 3`. -/
lemma variation₃ {f g : ℝ → ℝ} {C : ℝ} (nn : 0 ≤ C)
    (d : ∀ x ∈ Icc 0 3, HasDerivAt f (g x) x)
    (b : ∀ x ∈ Icc 0 3, |g x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 3) : |f x-f 0| ≤ 3*C :=
  window_variation (f:=fun t => f t - f 0) nn
    (fun y h => (d y h).sub_const _) (sub_self _) b x hx

/-- The covector system after a return, rescaled to the clock of the next shear. The parameters
are the new unit direction `(δ, L)` (so `δ² + L² = 1`, with `0 < δ ≤ 1/1000` and `L ≥ 9/10`) and
`ρ = √L`. The data are the rescaled covector `(X, Y)` with its clock derivative `(V, W)`, the
rescaled scalar pair `(A, B)` and the rescaled buoyancy coefficient `flux`, as functions of the
clock time `t` (the companion's `ζ`); all functions are defined on `ℝ` but hypotheses are imposed
only at `0` or on `[0, 3]`. The system starts at `(X, Y) = -(δ, L)`, `A = 0`, `B = 1`, the
covector velocity is at most `δ¹⁵ (|X| + |Y|)` in each component, and `(A, B)` solves
`A' = X B / (δ ρ)`, `B' = flux · A / (δ ρ (X² + Y²))` with `|flux| ≤ δ¹⁶`. -/
structure Returned (δ L ρ : ℝ) where
  /-- First component of the rescaled covector, as a function of the clock time. -/
  X : ℝ → ℝ
  /-- Second component of the rescaled covector, as a function of the clock time. -/
  Y : ℝ → ℝ
  /-- Clock derivative of `X` (see `dx`). -/
  V : ℝ → ℝ
  /-- Clock derivative of `Y` (see `dy`). -/
  W : ℝ → ℝ
  /-- First member of the rescaled scalar pair, with `A' = X B / (δ ρ)` (see `da`) and
  `A 0 = 0`. -/
  A : ℝ → ℝ
  /-- Second member of the rescaled scalar pair, the amplitude divided by its value at the
  return, with `B' = flux · A / (δ ρ (X² + Y²))` (see `db`) and `B 0 = 1`. -/
  B : ℝ → ℝ
  /-- The rescaled buoyancy coefficient (the companion's `λ`), a constant. -/
  flux : ℝ
  /-- The small component of the new direction is positive: `0 < δ`. -/
  pos : 0 < δ
  /-- Smallness of the new angle: `δ ≤ 1/1000`. -/
  small : δ ≤ 1/1000
  /-- The large component of the new direction satisfies `L ≥ 9/10`. -/
  up : 9/10 ≤ L
  /-- The new direction `(δ, L)` is a unit vector: `δ² + L² = 1`. -/
  circle : δ^2+L^2=1
  /-- `ρ` is a square root of `L`: `ρ² = L`. -/
  root : ρ^2=L
  /-- `ρ` is the positive square root: `0 < ρ`. -/
  rt : 0 < ρ
  /-- Initial first component: `X 0 = -δ`. -/
  start : X 0 = -δ
  /-- Initial second component: `Y 0 = -L`. -/
  second : Y 0 = -L
  /-- The first member of the pair vanishes at the return: `A 0 = 0`. -/
  turn : A 0=0
  /-- The amplitude is normalized to one at the return: `B 0 = 1`. -/
  amp : B 0=1
  /-- The rescaled buoyancy coefficient is tiny: `|flux| ≤ δ¹⁶`. -/
  err : |flux| ≤ δ^16
  /-- At every `t ∈ [0, 3]`, `X` has derivative `V t`. -/
  dx : ∀ t ∈ Icc 0 3, HasDerivAt X (V t) t
  /-- At every `t ∈ [0, 3]`, `Y` has derivative `W t`. -/
  dy : ∀ t ∈ Icc 0 3, HasDerivAt Y (W t) t
  /-- Velocity bound for the first component: `|V t| ≤ δ¹⁵ (|X t| + |Y t|)` on `[0, 3]`. -/
  v : ∀ t ∈ Icc 0 3, |V t| ≤ δ^15*(|X t|+|Y t|)
  /-- Velocity bound for the second component: `|W t| ≤ δ¹⁵ (|X t| + |Y t|)` on `[0, 3]`. -/
  w : ∀ t ∈ Icc 0 3, |W t| ≤ δ^15*(|X t|+|Y t|)
  /-- At every `t ∈ [0, 3]`, `A` has derivative `X t · B t / (δ ρ)`. -/
  da : ∀ t ∈ Icc 0 3, HasDerivAt A (X t*B t/(δ*ρ)) t
  /-- At every `t ∈ [0, 3]`, `B` has derivative `flux · A t / (δ ρ (X t² + Y t²))`. -/
  db : ∀ t ∈ Icc 0 3, HasDerivAt B (flux*A t/(δ*ρ*(X t^2+Y t^2))) t

namespace Returned
variable (w : Returned δ L ρ)

/-- Squared Euclidean length `X t² + Y t²` of the rescaled covector at clock time `t`. -/
def p (t : ℝ) := w.X t^2+w.Y t^2

include w
/-- For returned data with parameters `(δ, L, ρ)`, `0 < L` (from `L ≥ 9/10`). -/
lemma lp : 0 < L := by linarith [w.up]
/-- For returned data with parameters `(δ, L, ρ)`, `L ≤ 1` (from `δ² + L² = 1`). -/
lemma lu : L ≤ 1 := by nlinarith [w.circle,sq_nonneg δ]
/-- For returned data with parameters `(δ, L, ρ)`, `ρ ≥ 9/10` (from `ρ² = L ≥ 9/10` and
`ρ > 0`). -/
lemma rl : 9/10 ≤ ρ := by nlinarith [w.up,w.rt,w.root]
/-- For returned data with parameters `(δ, L, ρ)`, `δ ≤ 1` (from `δ ≤ 1/1000`). -/
lemma du : δ ≤ 1 := by linarith [w.small]

/-- The rescaled covector stays within `δ¹⁴` of its initial value `-(δ, L)` throughout the new
window: for returned data `w` and every `t ∈ [0, 3]`, `|X t + δ| ≤ δ¹⁴` and `|Y t + L| ≤ δ¹⁴`.
The proof integrates the velocity bound `δ¹⁵ (|X| + |Y|)` over the window in terms of the maximum
`M` of `|X| + |Y|` on `[0, 3]`, deduces `M ≤ 4`, and concludes with `3 · δ¹⁵ · 4 ≤ δ¹⁴`. It is
the input for the estimate of `X² + Y²` in `Proof/PostMass.lean` and for the amplitude estimates
in `Proof/PostAmplitude.lean`; it is also used in `Proof/PostReturn.lean` and in
`After.gust_near` and `After.temp_near` in `Proof/Transit.lean`. -/
lemma pair_change (t : ℝ) (ht : t ∈ Icc 0 3) :
    |w.X t+δ| ≤ δ^14 ∧ |w.Y t+L| ≤ δ^14 := by
  have p := w.pos
  have u : ContinuousOn w.X (Icc 0 3) := fun s h => (w.dx _ h).continuousAt.continuousWithinAt
  have v : ContinuousOn w.Y (Icc 0 3) := fun s h => (w.dy _ h).continuousAt.continuousWithinAt
  obtain ⟨r,hr,b⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 3)) (u.abs.add v.abs)
  let M := |w.X r|+|w.Y r|
  have m : 0 ≤ M := by unfold M; positivity
  have g : 0 ≤ δ^15*M := by positivity
  have f (s : ℝ) (hs : s ∈ Icc 0 3) :
      |w.X s+δ| ≤ 3*(δ^15*M) ∧ |w.Y s+L| ≤ 3*(δ^15*M) := by
    have h₁ := variation₃ g w.dx
      (fun x hx => (w.v _ hx).trans (mul_le_mul_of_nonneg_left (b hx) (by positivity))) s hs
    have h₂ := variation₃ g w.dy
      (fun x hx => (w.w _ hx).trans (mul_le_mul_of_nonneg_left (b hx) (by positivity))) s hs
    rw [w.start,sub_neg_eq_add] at h₁
    rw [w.second,sub_neg_eq_add] at h₂
    exact ⟨h₁,h₂⟩
  have j : M ≤ 4 := by
    have a := abs_sub_abs_le_abs_sub (w.X r) (-δ)
    have c := abs_sub_abs_le_abs_sub (w.Y r) (-L)
    rw [sub_neg_eq_add,abs_neg,abs_of_pos p] at a
    rw [sub_neg_eq_add,abs_neg,abs_of_pos w.lp] at c
    have d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le w.small 15) m
    have z : M = |w.X r|+|w.Y r| := rfl
    linarith only [d,z,a,c,(f _ hr).1,(f _ hr).2,w.du,w.lu]
  have l : 3*(δ^15*M) ≤ δ^14 := by
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ δ^15),
      mul_le_mul_of_nonneg_right w.small (by positivity : 0 ≤ δ^14),
      show 0 ≤ δ^14 by positivity]
  exact ⟨(f _ ht).1.trans l,(f _ ht).2.trans l⟩

end Returned

end
end BoussinesqWholePlane.Return
