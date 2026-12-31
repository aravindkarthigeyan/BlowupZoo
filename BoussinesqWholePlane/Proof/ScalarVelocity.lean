/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarEstimate

/-!
# Velocity and acceleration estimates for the scalar equation

For a `Mode` `m` on `[0,T]` (coefficients `p > 0`, `q`, positive homogeneous solution `b` with
flux `u`), the transverse scalar system is `y' = z/p`, `z' = q y + f` (`Mode.Equation`). The module
`ScalarEstimate` bounds the position `y = m.value f c` by `T K charge(T,K,A) w(t)` when the forcing
satisfies `|f| ≤ A w` for a weight `w` with comparison constant `K` (`Weight m K w`). This module
adds the corresponding weighted bounds for the velocity `z/p` and for its time derivative, with
explicit constants that are polynomials in `T`, `K` and linear in `A`.

## Main definitions

* `velCost T K A`: the constant in the velocity bound `|z/p| ≤ velCost T K A * w`.
* `accCost T K A`: the constant in the acceleration bound `|(z/p)'| ≤ accCost T K A * w`.

## Main results

* `Weight.div_control`: `|x / p t| ≤ K |x|` on `[0,T]`.
* `Weight.velocity`: `|m.flux f c t / m.p t| ≤ velCost T K A * w t` on `[0,T]`.
* `Weight.acceleration`: for any solution `(y,z)` of the system, bounds on `y`, `z/p`, `f`, `q`
  and `p'` at a time `t` give `|(z/p)'(t)| ≤ accCost T K A * w t`.

The three bounds are assembled into `Bounds` by `Weight.bounds` in `ScalarBoundary`, and the
constants are absorbed into `price` in `ScalarControl`.

Companion: the end of the subsection "Bounding the endpoint adjustment" (Whole-plane-Boussinesq.pdf,
p. 28), where the product rule and the scalar equation give `|y'| ≤ V₁ λ` and `|y''| ≤ V₂ λ` with
`Y = S K₀ C₀`, `V₁ = K₀² Y + C₀` and `V₂ = K₀ (K₀ Y + A₀ + K₀ V₁)`. Here `T`, `K`, `A`, `w` are the
companion's `S`, `K₀`, `A₀`, `λ`, `charge T K A` is `C₀`, `velCost` is `V₁` and `accCost` is `V₂`.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}

/-- The constant in the weighted velocity bound `Weight.velocity`:
`velCost T K A = K² · (T K · charge T K A) + charge T K A`, where `T K · charge T K A` is the
constant of the position bound `Weight.position` and `charge T K A` that of `Weight.derivative`.
The factor `K²` pays for `|u| ≤ K b` and `1/p ≤ K`. It is linear in the forcing size `A`, and is
the constant `V₁ = K₀² Y + C₀` of the companion. -/
def velCost (T K A : ℝ) := K^2 * (T*K*charge T K A) + charge T K A

/-- The constant in the weighted acceleration bound `Weight.acceleration`:
`accCost T K A = K · (K · (T K · charge T K A) + A + K · velCost T K A)`. The three summands bound
`q y`, the forcing `f` and `p' · (z/p)` respectively (using `|q| ≤ K` and `|p'| ≤ K`), and the
outer factor `K` bounds `1/p`. It is the constant `V₂ = K₀ (K₀ Y + A₀ + K₀ V₁)` of the companion. -/
def accCost (T K A : ℝ) := K * (K * (T*K*charge T K A) + A + K * velCost T K A)

namespace Weight
variable (e : Weight m K w)
include e

variable {c : ℝ}

/-- If `w` is a weight for the mode `m` with constant `K` (only `1 ≤ K p` on `[0,T]` is used), then
dividing by `p` costs at most a factor `K`: `|x / p(t)| ≤ K |x|` for every `t ∈ [0,T]` and real
`x`. -/
lemma div_control (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : |x / m.p t| ≤ K*|x| := by
  rw [abs_div,abs_of_pos (m.pp _ ht),div_le_iff₀ (m.pp _ ht)]
  linarith only [mul_le_mul_of_nonneg_right (e.pinv _ ht) (abs_nonneg x)]

/-- Weighted velocity bound for the constructed solution. Let `w` be a weight for `m` with
constant `K`, let `f` be continuous with `|f s| ≤ A w(s)` on `[0,T]` and `A ≥ 0`, and let the
constant `c` be `acceptable` (`b j |c| ≤ penalty T K · budget T K A · w` on `[0,T]`) and `anchored`
(every `t ∈ [0,T]` has a zero `u ∈ [0,T]` of `m.reduced f c` with `b(t) w(s) ≤ K b(s) w(t)` for all
`s` between `t` and `u`). Then the flux `z = m.flux f c` of the solution `y = m.value f c`
satisfies `|z(t) / p(t)| ≤ velCost T K A · w(t)` for all `t ∈ [0,T]`; by `Mode.equation`,
`z/p` is the derivative `y'` there. -/
lemma velocity (a : 0 ≤ A) (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (hc : acceptable m K w A c) (u : anchored m K w f c)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |m.flux f c t/m.p t| ≤ velCost T K A * w t := by
  have b := m.bp _ ht
  have p := m.pp _ ht
  have l := e.position a cf hf hc u _ ht
  rw [Mode.value,abs_mul,abs_of_pos b] at l
  have g : m.flux f c t/m.p t = m.u t * m.reduced f c t/m.p t +
      m.b t * (m.j t * (m.first f t-c)) := by
    rw [Mode.flux,add_div,m.factor _ ht]
    field_simp
  rw [g]
  apply (abs_add_le _ _).trans
  rw [abs_mul (m.b t),abs_of_pos b]
  apply (add_le_add (e.div_control _ ht _) (e.derivative a hf hc _ ht)).trans
  rw [abs_mul]
  unfold velCost
  have pk := e.pos
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (e.amp t ht) (abs_nonneg (m.reduced f c t))) pk.le,
    mul_le_mul_of_nonneg_left l (sq_nonneg K)]

/-- Weighted acceleration bound at a single time. Let `w` be a weight for `m` with constant `K`
and let `(y,z)` solve `y' = z/p`, `z' = q y + f` on `[0,T]`. Fix `t ∈ [0,T]` and suppose `p` has
derivative `dp` at `t` with `|dp| ≤ K`, `|q(t)| ≤ K`, `|f(t)| ≤ A w(t)`,
`|y(t)| ≤ T K · charge T K A · w(t)` and `|z(t)/p(t)| ≤ velCost T K A · w(t)`. Then `z/p` is
differentiable at `t` and its derivative there has absolute value at most `accCost T K A · w(t)`
(the proof uses the value `(q y + f - dp · (z/p))/p` at `t`). -/
lemma acceleration {y z : ℝ → ℝ} (eq : m.Equation f y z)
    (t : ℝ) (ht : t ∈ Icc 0 T) (dp : ℝ) (d : HasDerivAt m.p dp t)
    (pd : |dp| ≤ K) (q : |m.q t| ≤ K) (h : |f t| ≤ A*w t)
    (l : |y t| ≤ T*K*charge T K A * w t) (v : |z t/m.p t| ≤ velCost T K A*w t) :
    ∃ x, HasDerivAt (z/m.p) x t ∧ |x| ≤ accCost T K A * w t := by
  have p := m.pp _ ht
  have k := e.pos
  refine ⟨(m.q t*y t + f t - dp*(z t/m.p t))/m.p t,?_,?_⟩
  · convert (eq t ht).2.div d p.ne' using 1
    field_simp
  apply (e.div_control _ ht _).trans
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) k.le).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (abs_add_le _ _) _) k.le).trans
  rw [abs_mul,abs_mul]
  unfold accCost
  have l' := mul_le_mul q l (abs_nonneg _) k.le
  have v' := mul_le_mul pd v (abs_nonneg _) k.le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (add_le_add l' h) v') k.le]

end Weight

end
end BoussinesqWholePlane.Transverse
