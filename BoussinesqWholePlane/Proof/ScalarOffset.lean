/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarWeight

/-! # Bounding the endpoint offset of the transverse scalar equation

For a mode `m : Mode T` (a positive homogeneous solution `b` of `(p y')' = q y` on `[0,T]`, with
integrating factor `j = 1/(p b²)`), the two-point problem with forcing `f` is solved by
subtracting from `H₁(t) = ∫₀ᵗ b f` (`Mode.first`) the constant
`c = (∫₀ᵀ j H₁) / (∫₀ᵀ j)` (`Mode.offset`), which makes the solution vanish at `t = T`. This
module bounds that constant: if `|f| ≤ A w` on `[0,T]` for a weight `w` satisfying the comparison
hypotheses `Weight m K w`, and `j` has logarithmic slope at most `K`, then
`b(t) j(t) |c| ≤ [1 + K(1 + T K)] · T K³ A · w(t)` for every `t ∈ [0,T]`.

## Main definitions

* `regular`: the logarithmic-slope hypothesis `|j'| ≤ K j` on `[0,T]`.
* `penalty`: the constant `1 + K(1 + T K)`.

## Main results

* `Weight.comparison`: the pointwise bound on `b(t) j(t) |j(s) H₁(s)|` before integrating in `s`.
* `Weight.offset_bound`: the bound on the offset `c` stated above.

This formalizes, in the companion subsection "Bounding the endpoint adjustment" (page 28), the
combined estimate `B j |j(s) H₁(s)| ≤ (j(s) + K₀ j(t)) D λ(t)` and its consequence
`B j |c| ≤ [1 + K₀(1 + S K₀)] D λ`; there `T, K, A, w, b` are written `S, K₀, A₀, λ, B` and the
product `T K³ A` (`budget`) is written `D`. The density estimate `T j(t) ≤ (1 + T K) ∫₀ᵀ j` used
in the last step is `factor_density` in `ScalarSlope`. -/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}

/-- The integrating factor `m.j` of the mode `m` has logarithmic slope at most `K` on `[0,T]`:
there is a function `J`, continuous on `ℝ`, that is the (two-sided) derivative of `m.j` at every
point of `[0,T]` and satisfies `|J s| ≤ K * m.j s` there. In the
companion this is the bound `|j'| ≤ K₀ j`. -/
def regular (m : Mode T) (K : ℝ) :=
  ∃ J : ℝ → ℝ, Continuous J ∧
    (∀ s ∈ Icc 0 T, HasDerivAt m.j (J s) s) ∧
    ∀ s ∈ Icc 0 T, |J s| ≤ K * m.j s

/-- The constant `penalty T K = 1 + K(1 + T K)`, the factor multiplying `budget T K A * w t` in
the bound `Weight.offset_bound` for the endpoint offset. In that proof `∫₀ᵀ (j(s) + K j(t)) ds`
is divided by `∫₀ᵀ j`: the term `j(s)` contributes `1`, and `K T j(t) ≤ K(1 + T K) ∫₀ᵀ j`
(`factor_density`) contributes `K(1 + T K)`. -/
def penalty (T K : ℝ) := 1 + K*(1+T*K)

namespace Weight
variable (e : Weight m K w)
include e

/-- Pointwise comparison behind the offset bound. Let `w` be a weight for the mode `m` with
constant `K` (`e : Weight m K w`), let `A ≥ 0` and `|f s| ≤ A * w s` on `[0,T]`, and write
`H₁ = m.first f`, i.e. `H₁(s) = ∫₀ˢ b f`. Then for all `s, t ∈ [0,T]`, in either order,
`b(t) j(t) |j(s) H₁(s)| ≤ (j(s) + K j(t)) · budget T K A · w(t)`, where `budget T K A = T K³ A`.
For `s ≤ t` this is `Weight.first_estimate` at `(s,t)`; for `t ≤ s` it is that estimate at
`(s,s)` combined with the backward comparison `Weight.ratio` of `w/b`. -/
lemma comparison (a : 0 ≤ A) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    m.b t * m.j t * |m.j s * m.first f s| ≤
    (m.j s + K*m.j t) * (budget T K A * w t) := by
  have pk := e.pos
  have hb := m.bp _ ht
  have jb := m.jp _ ht
  have js := m.jp _ hs
  have g : 0 ≤ budget T K A := by have := m.time; unfold budget; positivity
  have u := mul_nonneg g (e.nonneg _ ht)
  rw [abs_mul,abs_of_pos js]
  rcases le_total s t with l|l
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ K*m.j t) (a:=m.j s)) u)
    linarith only [mul_le_mul_of_nonneg_left (e.first_estimate a hf _ hs _ ht l) js.le]
  · apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left js.le (a:=K*m.j t)) u)
    apply le_of_mul_le_mul_left _ (m.bp s hs)
    linarith only [mul_le_mul_of_nonneg_left
      (e.first_estimate a hf _ hs _ hs le_rfl)
      (by positivity : 0 ≤ m.b t * m.j t),
      mul_le_mul_of_nonneg_left (e.ratio s hs t ht l) (mul_nonneg jb.le g)]

/-- Bound on the endpoint offset. Let `w` be a weight for the mode `m` with constant `K`
(`e : Weight m K w`), let the integrating factor `m.j` have logarithmic slope at most `K`
(`regular m K`), and let `f` be continuous with `|f s| ≤ A * w s` on `[0,T]`, `A ≥ 0`. Then the
offset `c = m.offset f = (∫₀ᵀ j H₁) / (∫₀ᵀ j)`, `H₁(s) = ∫₀ˢ b f`, satisfies
`b(t) j(t) |c| ≤ penalty T K · budget T K A · w(t)` for every `t ∈ [0,T]`, that is
`b j |c| ≤ [1 + K(1 + T K)] T K³ A w`. It is obtained by integrating `Weight.comparison` in `s`
over `[0,T]` and applying `factor_density`; `Weight.endpoints` in `ScalarBoundary` uses it to
bound the solution of the two-point problem `y(0) = y(T) = 0`. -/
theorem offset_bound (r : regular m K) (a : 0 ≤ A)
    (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    m.b t*m.j t*|m.offset f| ≤ penalty T K*(budget T K A*w t) := by
  have pk := e.pos
  have tp := m.time
  have b := m.bp _ ht
  have j := m.jp _ ht
  have v := e.nonneg _ ht
  have u : 0 ≤ budget T K A * w t := by unfold budget; positivity
  obtain ⟨J,cJ,dJ,js⟩ := r
  have slope := factor_density m.time m.cj cJ dJ js _ ht
  rw [Mode.offset,abs_div,abs_of_pos m.total,←mul_div_assoc,div_le_iff₀ m.total]
  have e1 := intervalIntegral.integral_mono_on (μ:=volume) m.time.le
    ((continuous_const.mul (m.cj.mul (m.first_c cf)).abs).intervalIntegrable _ _)
    (((m.cj.add continuous_const).mul continuous_const).intervalIntegrable _ _)
    (fun s hs => e.comparison a hf _ hs _ ht)
  simp only [Pi.mul_apply,Pi.add_apply] at e1
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (m.cj.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e1
  apply (mul_le_mul_of_nonneg_left
    (intervalIntegral.abs_integral_le_integral_abs m.time.le) (by positivity)).trans
  apply e1.trans
  unfold penalty Mode.length
  linarith only [mul_le_mul_of_nonneg_right slope (mul_nonneg pk.le u)]

end Weight

end
end BoussinesqWholePlane.Transverse
