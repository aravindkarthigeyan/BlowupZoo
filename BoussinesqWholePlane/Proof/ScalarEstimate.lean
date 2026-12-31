/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarOffset

/-! # Derivative and position estimates for the scalar equation

For a `Mode` `m` on `[0,T]` (a positive homogeneous solution `b` of the transverse scalar system
`y' = z/p`, `z' = q*y + f`, with `j = 1/(p*b²)`), the solution with `y 0 = 0` and free constant `c`
is `m.value f c t = b t * R t`, where `R = m.reduced f c` has derivative
`R' t = j t * (m.first f t - c)` and `m.first f t = ∫_0^t b*f`.

This module bounds `R'` and then `y` pointwise by a time weight `w`, assuming `|f| ≤ A*w` on
`[0,T]` and the comparison hypotheses `Weight m K w`. The constant `c` enters only through the
two conditions `acceptable` (the size of `c` is paid for by the weight) and `anchored` (`R`
vanishes at some time reachable with controlled loss in `w/b`); they are instantiated in
`Proof/ScalarBoundary.lean` by `c = 0` (initial-value problem) and `c = m.offset f` (two-point
problem).

## Main definitions

* `charge`: the constant `(1 + penalty T K) * budget T K A` in the bound `b*|R'| ≤ charge * w`.
* `acceptable`: the weighted smallness condition on the constant `c`.
* `anchored`: the existence, for each time, of a zero of `m.reduced f c` to integrate from.

## Main results

* `Weight.derivative`: `b t * |j t * (m.first f t - c)| ≤ charge T K A * w t` on `[0,T]`.
* `Weight.position`: `|m.value f c t| ≤ T * K * charge T K A * w t` on `[0,T]`.

These formalize two steps of the companion subsection "Bounding the endpoint adjustment"
(Whole-plane-Boussinesq.pdf, p. 28), where `T, K, A, w, b, R` are written `S, K₀, A₀, λ, B, x`:
the bound `B|x'| ≤ C₀ λ` with `C₀ = [2 + K₀(1 + S K₀)] D`, `D = S K₀³ A₀` (so `C₀` is `charge`
and `D` is `budget`), and the bound `|y| ≤ Y λ` with `Y = S K₀ C₀`.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}

/-- The constant `(1 + penalty T K) * budget T K A`, where `penalty T K = 1 + K*(1 + T*K)` and
`budget T K A = T*K³*A`; explicitly `charge T K A = (2 + K*(1 + T*K)) * T*K³*A`, the constant
`C₀` of the companion. It is the constant in `b*|R'| ≤ charge T K A * w` for `R = m.reduced f c`
when the forcing satisfies `|f| ≤ A*w` and `c` is `acceptable` (see `Weight.derivative`): one
`budget` for the term `m.first f` and `penalty` budgets for the constant `c`. -/
def charge (T K A : ℝ) := (1+penalty T K)*budget T K A

/-- The constant `c` is acceptable for the mode `m`, weight `w` and forcing size `A` if
`b t * j t * |c| ≤ penalty T K * (budget T K A * w t)` for every `t ∈ [0,T]`. Under `Weight m K w`
and `0 ≤ A` this holds for `c = 0` (the right-hand side is nonnegative), and, if moreover
`regular m K` holds and `f` is continuous with `|f| ≤ A*w` on `[0,T]`, for `c = m.offset f` by
`Weight.offset_bound`. -/
def acceptable (m : Mode T) (K : ℝ) (w : ℝ → ℝ) (A c : ℝ) :=
  ∀ t ∈ Icc 0 T, m.b t*m.j t*|c| ≤ penalty T K*(budget T K A*w t)

/-- The pair `(f, c)` is anchored if for every `t ∈ [0,T]` there is a time `u ∈ [0,T]` at which
`m.reduced f c` vanishes and such that `b t * w s ≤ K * (b s * w t)` for all `s` between `t` and
`u` (in either order), i.e. `w/b` at intermediate times is at most `K` times its value at `t`.
The time `u` is the endpoint from which `m.reduced f c` is integrated to reach `t`. -/
def anchored (m : Mode T) (K : ℝ) (w f : ℝ → ℝ) (c : ℝ) :=
  ∀ t ∈ Icc 0 T, ∃ u ∈ Icc 0 T, m.reduced f c u=0 ∧
    ∀ s ∈ uIcc t u, m.b t*w s ≤ K*(m.b s*w t)

namespace Weight
variable (e : Weight m K w)
include e

variable {c : ℝ}

/-- Weighted bound on the derivative of `m.reduced f c`. Assume `Weight m K w`, `0 ≤ A`,
`|f s| ≤ A * w s` on `[0,T]` and that `c` is `acceptable`. Then for every `t ∈ [0,T]`,
`b t * |j t * (m.first f t - c)| ≤ charge T K A * w t`, where `m.first f t = ∫_0^t b*f` and, for
continuous `f`, `j t * (m.first f t - c)` is the derivative of `m.reduced f c` at `t`
(`Mode.reduced_d`). -/
lemma derivative (a : 0 ≤ A) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (hc : acceptable m K w A c) (t : ℝ) (ht : t ∈ Icc 0 T) :
    m.b t * |m.j t * (m.first f t - c)| ≤ charge T K A * w t := by
  have b := m.bp _ ht
  have j := m.jp _ ht
  rw [abs_mul,abs_of_pos j,← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (by positivity : 0 ≤ m.b t*m.j t)).trans
  unfold charge
  linarith only [e.first_estimate a hf _ ht _ ht le_rfl,hc _ ht]

/-- Weighted bound on the solution `y = m.value f c = b * m.reduced f c`. Assume `Weight m K w`,
`0 ≤ A`, `f` continuous with `|f s| ≤ A * w s` on `[0,T]`, `c` `acceptable` and `(f, c)`
`anchored`. Then `|m.value f c t| ≤ T * K * charge T K A * w t` for every `t ∈ [0,T]`. The proof
integrates the bound `Weight.derivative` from `t` to the anchoring zero of `m.reduced f c`, over
an interval of length at most `T`. -/
lemma position (a : 0 ≤ A) (cf : Continuous f) (hf : ∀ s ∈ Icc 0 T, |f s| ≤ A*w s)
    (hc : acceptable m K w A c) (u : anchored m K w f c)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |m.value f c t| ≤ T*K*charge T K A * w t := by
  obtain ⟨v,hv,z,d⟩ := u _ ht
  have pk := e.pos
  have tp := m.time
  have b := m.bp _ ht
  have hn := e.nonneg _ ht
  have h : 0 ≤ charge T K A := by unfold charge budget penalty; positivity
  have bound (s : ℝ) (hs : s ∈ uIcc t v) :
      |m.j s * (m.first f s-c)| ≤ K*charge T K A * w t / m.b t := by
    have hs' : s ∈ Icc 0 T := uIcc_subset_Icc ht hv hs
    apply (le_div_iff₀ b).mpr
    apply le_of_mul_le_mul_left _ (m.bp s hs')
    linarith only [mul_le_mul_of_nonneg_left (e.derivative a hf hc _ hs') b.le,
      mul_le_mul_of_nonneg_left (d s hs) h]
  have r : (∫ s in t..v, m.j s * (m.first f s-c)) = -m.reduced f c t := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => m.reduced_d cf c s)
      ((m.cj.mul ((m.first_c cf).sub continuous_const)).intervalIntegrable _ _), z,zero_sub]
  have q := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s => m.j s * (m.first f s-c)) (a:=t) (b:=v)
    (C:=K*charge T K A * w t / m.b t) (fun s hs => bound s (uIoc_subset_uIcc hs))
  rw [r,norm_neg,Real.norm_eq_abs] at q
  have len : |v-t| ≤ T := abs_le.mpr ⟨by linarith [hv.1,ht.2],by linarith [hv.2,ht.1]⟩
  rw [Mode.value,abs_mul,abs_of_pos b]
  have g := q.trans (mul_le_mul_of_nonneg_left len (by positivity))
  apply (mul_le_mul_of_nonneg_left g b.le).trans
  exact le_of_eq (by field_simp)

end Weight

end
end BoussinesqWholePlane.Transverse
