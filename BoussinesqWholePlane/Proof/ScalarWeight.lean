/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarSlope

/-!
# Weights for the transverse scalar equation

The transverse scalar equation `(p y')' = q y + f` on `[0, T]` is solved in `ScalarMode` by
factoring through a positive homogeneous solution `b` (a `Mode`): with `j = 1/(p b²)` and
`H₁(t) = ∫₀ᵗ b f` (`Mode.first`), the solution is `y = b x` with `x' = j (H₁ - c)`. This module
fixes the hypotheses under which that formula is estimated in a weighted sup norm: a weight
`w ≥ 0` on `[0, T]` and a single comparison constant `K ≥ 1` controlling the coefficient `p`, the
flux `u = p b'`, and the growth of `b`, `w` and `w/b`. It then proves the first weighted bound,
on `H₁`.

## Main definitions

* `Weight m K w`: the comparison hypotheses on the mode `m`, the constant `K` and the weight `w`.
* `budget T K A = T K³ A`: the constant in the bound for `H₁` when `|f| ≤ A w`.

## Main results

* `Weight.jac`: `j b² ≤ K` on `[0, T]`.
* `Weight.first_estimate`: if `|f| ≤ A w` on `[0, T]` then `b(t) j(t) |H₁(s)| ≤ budget T K A * w(t)`
  for `0 ≤ s ≤ t ≤ T`.

`Weight.first_estimate` formalizes the estimate for `s ≤ t` displayed after the definition of `D`
in the companion subsection "Bounding the endpoint adjustment" (Whole-plane-Boussinesq.pdf,
p. 28), where `b` is written `B`, `K` is `K₀`, `T` is `S`, `w` is `λ`, `A` is `A₀` and `budget` is
`D = S K₀³ A₀`. It is used by `Weight.comparison` in `ScalarOffset` and `Weight.derivative` in
`ScalarEstimate`.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}

/-- `Weight m K w` packages the comparison hypotheses, all with the one constant `K`, under which
the factored solution formula for the mode `m` on `[0, T]` is estimated in the sup norm weighted
by `w`: `K ≥ 1`, `w ≥ 0`, `p ≥ 1/K`, `|u| ≤ K b`, and `b`, `w` almost increasing and `w/b` almost
decreasing up to the factor `K`. The comparisons `growing` and `increasing` apply going forward
in time. The last, `ratio`, used for the endpoint problem, bounds `w/b` when integrating
backwards. -/
structure Weight (m : Mode T) (K : ℝ) (w : ℝ → ℝ) : Prop where
  /-- The comparison constant is at least `1`. -/
  one : 1 ≤ K
  /-- The weight `w` is nonnegative on `[0, T]`. -/
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t
  /-- The coefficient `p` is bounded below by `1/K` on `[0, T]`, stated as `1 ≤ K p(t)`. -/
  pinv : ∀ t ∈ Icc 0 T, 1 ≤ K * m.p t
  /-- The flux `u = p b'` of the homogeneous solution satisfies `|u(t)| ≤ K b(t)` on `[0, T]`. -/
  amp : ∀ t ∈ Icc 0 T, |m.u t| ≤ K * m.b t
  /-- The homogeneous solution is almost increasing: `b(s) ≤ K b(t)` for `0 ≤ s ≤ t ≤ T`. -/
  growing : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → m.b s ≤ K * m.b t
  /-- The weight is almost increasing: `w(s) ≤ K w(t)` for `0 ≤ s ≤ t ≤ T`. -/
  increasing : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → w s ≤ K * w t
  /-- The quotient `w/b` is almost decreasing: `b(t) w(s) ≤ K b(s) w(t)` for `0 ≤ t ≤ s ≤ T`,
  that is, `w(s)/b(s) ≤ K w(t)/b(t)` at the later time `s`. -/
  ratio : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, t ≤ s → m.b t*w s ≤ K * (m.b s*w t)

/-- The constant `budget T K A = T K³ A`: for forcing with `|f| ≤ A w` on `[0, T]`, `A ≥ 0`, and
a weight satisfying `Weight m K w`, one has `b(t) j(t) |∫₀ˢ b f| ≤ budget T K A * w(t)` for
`0 ≤ s ≤ t ≤ T` (`Weight.first_estimate`). It is the quantity `D = S K₀³ A₀` of the companion. -/
def budget (T K A : ℝ) := T*K^3*A

namespace Weight
variable (e : Weight m K w)
include e

/-- Under `Weight m K w` the comparison constant is positive: `0 < K` (since `1 ≤ K`). -/
theorem pos : 0 < K := zero_lt_one.trans_le e.one

/-- Under `Weight m K w`, for `t ∈ [0, T]` the density `j = 1/(p b²)` satisfies
`j(t) b(t)² ≤ K`; this is the lower bound `p ≥ 1/K` rewritten. -/
lemma jac (t : ℝ) (ht : t ∈ Icc 0 T) : m.j t * m.b t^2 ≤ K := by
  rw [m.factor _ ht,div_mul_eq_mul_div]
  have hb := m.bp _ ht
  have hp := m.pp _ ht
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right (e.pinv _ ht) (sq_nonneg (m.b t))]

/-- Under `Weight m K w`, if `A ≥ 0` and `|f| ≤ A w` on `[0, T]`, then for `0 ≤ s ≤ t ≤ T` the
integrand of `Mode.first` at the earlier time is bounded by its size at the later time:
`|b(s) f(s)| ≤ K² b(t) A w(t)`. -/
lemma earlier (a : 0 ≤ A) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (st : s ≤ t) :
    |m.b s*f s| ≤ K^2 * m.b t * A * w t := by
  have hk := e.pos
  have hb := m.bp _ ht
  have hw := e.nonneg _ ht
  rw [abs_mul, abs_of_pos (m.bp s hs)]
  have l := (hf s hs).trans (mul_le_mul_of_nonneg_left (e.increasing _ hs _ ht st) a)
  exact (mul_le_mul (e.growing _ hs _ ht st) l (abs_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

/-- Weighted bound for the first integral `H₁(s) = ∫₀ˢ b f` (`Mode.first`): under `Weight m K w`,
if `A ≥ 0` and `|f| ≤ A w` on `[0, T]`, then for `0 ≤ s ≤ t ≤ T`,
`b(t) j(t) |H₁(s)| ≤ budget T K A * w(t) = T K³ A w(t)`. It is the input for the pointwise
comparison `Weight.comparison` in `ScalarOffset` (leading to the bound on the endpoint constant)
and, at `s = t`, for the bound `Weight.derivative` on the reduced derivative in
`ScalarEstimate`. -/
lemma first_estimate (a : 0 ≤ A) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (st : s ≤ t) :
    m.b t * m.j t * |m.first f s| ≤ budget T K A * w t := by
  have hk := e.pos
  have hb := m.bp _ ht
  have hj := m.jp _ ht
  have hw := e.nonneg _ ht
  have g : |m.first f s| ≤ K^2*m.b t*A*w t*T := by
    rw [Mode.first,← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun x => m.b x*f x) (C:=K^2*m.b t*A*w t) (a:=0) (b:=s) ?_).trans
    · rw [sub_zero,abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
    · rw [uIoc_of_le hs.1]
      intro x h
      exact e.earlier a hf x ⟨h.1.le,h.2.trans hs.2⟩ _ ht (h.2.trans st)
  apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ m.b t * m.j t)).trans
  unfold budget
  have tp := m.time
  linarith only [mul_le_mul_of_nonneg_right (e.jac _ ht) (by positivity : 0 ≤ K^2*A*w t*T)]

end Weight

end
end BoussinesqWholePlane.Transverse
