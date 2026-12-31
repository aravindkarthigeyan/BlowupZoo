/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Inlet

/-!
# Exponential gain and a single simple return for the amplitude pair

In the rescaled variable `x` of one return, two amplitudes `A`, `B` with `B > 0` solve the
linear system `A' = Q B`, `B' = A / P` on `[0, 3]`. Their ratio `R = A / B` then solves the
Riccati equation `R' = Q - R² / P`, so the results on the initial layer (`Inlet`,
`Proof/Inlet.lean`) and on the return window (`Window`, `Proof/Riccati.lean`,
`Proof/Return.lean`) apply to it. This module packages the hypotheses on the coefficients and
on the pair as `Amplitude`, and transfers the conclusions about the ratio back to `A` and `B`:
`B` grows by the factor `exp ((b - a) / (8 a))` on the short interval `[a, b]`, and `A` has
exactly one zero on `[a, 3]`, which is simple, descending and lies in `(19/10, 21/10)`.

## Main definitions

* `Amplitude`: scales `0 < a ≤ b ≤ 1`, `a ≤ t ≤ 10⁻⁹`, the lower bound `a²/2 ≤ P` on `[0, 3]`,
  further bounds on the coefficients `P`, `Q` on `[0, b]` and on `[a, 3]`, and the linear
  system for `A`, `B` with `B > 0` on `[0, 3]` and incident ratio `A 0 / B 0 ≥ -a/10`.

## Main results

* `Amplitude.ode`: the ratio `A / B` solves `R' = Q - R² / P` on `[0, 3]`.
* `Amplitude.inlet`, `Amplitude.window`: the ratio satisfies the hypotheses `Inlet` on `[0, b]`
  and `Window` on `[a, 3]`.
* `Amplitude.gain`: `exp ((b - a) / (8 a)) · B a ≤ B b`.
* `Amplitude.gain_and_return`: the unique simple zero of `A` in `[a, 3]`, with the gain
  carried up to that zero.

This formalizes the last step of the companion subsection "The gain during the short initial
interval" (page 38, estimate (9.9), where `x` is `ξ`, `b` is `b₀`, `t` is `λ₀`, `Q` is `Q₀`) and the
passage from the ratio to `A` at the end of "The ratio follows a cubic until the return"
(page 39).
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- The hypotheses on one return of the amplitude pair `(A, B)` in the rescaled variable
`x ∈ [0, 3]`. The scales satisfy `0 < a ≤ b ≤ 1` and `a ≤ t ≤ 10⁻⁹`: `[0, a]` is the initial
layer, `[a, b]` the short interval on which `B` gains an exponential factor, and `t` the small
scale measuring the distance of the coefficients from their limits. The coefficient `P` is
comparable to `a²` on `[0, b]` and close to `x⁴/4` on `[a, 3]`, the coefficient `Q` lies in
`[1/2, 2]` on `[0, b]` and is close to `1 - x²/2` on `[a, 3]`, and the pair solves the linear
system `A' = Q B`, `B' = A / P` on `[0, 3]` with `B > 0` and incident ratio
`A 0 / B 0 ≥ -a/10`. These hypotheses, stated for the pair instead of the ratio, imply
`Inlet a b P Q (A / B)` and `Window a t P Q (A / B)` (see `Amplitude.inlet`,
`Amplitude.window`); the entry bound `a/4 ≤ (A / B) a ≤ 8a` required by `Window` is not
assumed here but derived from the initial layer. -/
structure Amplitude (a b t : ℝ) (P Q A B : ℝ → ℝ) : Prop where
  /-- The end `a` of the initial layer is positive. -/
  apos : 0 < a
  /-- The gain interval `[a, b]` is nonempty: `a ≤ b`. -/
  width : a ≤ b
  /-- The right end `b` of the gain interval is at most `1`. -/
  short : b ≤ 1
  /-- The point `a` is at most the small scale `t`. -/
  order : a ≤ t
  /-- The scale `t` is at most `10⁻⁹`. -/
  small : t ≤ 1/1000000000
  /-- Lower bound `a²/2 ≤ P x` on all of `[0, 3]`; with `apos` it makes `P` positive there. -/
  mass : ∀ x ∈ Icc 0 3, a^2/2 ≤ P x
  /-- Upper bound `P x ≤ 2a²` on `[0, b]`. -/
  upper : ∀ x ∈ Icc 0 b, P x ≤ 2*a^2
  /-- Two-sided bound `1/2 ≤ Q x ≤ 2` on `[0, b]`. -/
  source : ∀ x ∈ Icc 0 b, 1/2 ≤ Q x ∧ Q x ≤ 2
  /-- Lower bound `x⁴/8 ≤ P x` on `[a, 3]`, half of the limiting value `x⁴/4`. -/
  main : ∀ x ∈ Icc a 3, x^4/8 ≤ P x
  /-- `P` is within `16 t⁶` of its limit `x⁴/4` on `[a, 3]`. -/
  perr : ∀ x ∈ Icc a 3, |P x - x^4/4| ≤ 16 * t^6
  /-- `Q` is within `t²` of its limit `1 - x²/2` on `[a, 3]`. -/
  qerr : ∀ x ∈ Icc a 3, |Q x - (1 - x^2/2)| ≤ t^2
  /-- The amplitude `B` is strictly positive on `[0, 3]`. -/
  pos : ∀ x ∈ Icc 0 3, 0 < B x
  /-- The incident ratio at `x = 0` satisfies `A 0 / B 0 ≥ -a/10`; no upper bound is assumed. -/
  incident : -a/10 ≤ A 0 / B 0
  /-- First amplitude equation: `A` has derivative `Q x * B x` at every `x ∈ [0, 3]`. -/
  flux : ∀ x ∈ Icc 0 3, HasDerivAt A (Q x * B x) x
  /-- Second amplitude equation: `B` has derivative `A x / P x` at every `x ∈ [0, 3]`. -/
  growth : ∀ x ∈ Icc 0 3, HasDerivAt B (A x / P x) x

namespace Amplitude
variable {a b t : ℝ} {P Q A B : ℝ → ℝ} (w : Amplitude a b t P Q A B)
include w

/-- Under `Amplitude a b t P Q A B`, the coefficient `P` is strictly positive on `[0, 3]`, by the
lower bound `a²/2 ≤ P` and `0 < a`. -/
theorem pp (x : ℝ) (hx : x ∈ Icc 0 3) : 0 < P x :=
  lt_of_lt_of_le (by have := w.apos; positivity) (w.mass x hx)

/-- Under `Amplitude a b t P Q A B`, the ratio `R = A / B` satisfies the Riccati equation
`R' = Q - R² / P` at every point `x ∈ [0, 3]`. This follows from `A' = Q B`, `B' = A / P` and
`B > 0` by the quotient rule. -/
theorem ode (x : ℝ) (hx : x ∈ Icc 0 3) :
    HasDerivAt (A / B) (Q x - (A / B) x ^ 2/P x) x := by
  apply ((w.flux x hx).div (w.growth x hx) (w.pos x hx).ne').congr_deriv
  have := w.pp x hx
  have := w.pos x hx
  rw [Pi.div_apply]
  field_simp

/-- Under `Amplitude a b t P Q A B`, the ratio `A / B` satisfies the initial-layer hypotheses
`Inlet a b P Q (A / B)` on `[0, b]`: `a²/2 ≤ P ≤ 2a²`, `1/2 ≤ Q ≤ 2`, incoming value at least
`-a/10` at `0`, and the Riccati equation. -/
theorem inlet : Inlet a b P Q (A/B) := by
  have h : Icc (0:ℝ) b ⊆ Icc 0 3 := Icc_subset_Icc_right (by linarith [w.short])
  exact ⟨w.apos,w.width,fun x hx => ⟨w.mass x (h hx),w.upper x hx⟩,w.source,
    w.incident,fun x hx => w.ode x (h hx)⟩

/-- Under `Amplitude a b t P Q A B`, the ratio `A / B` satisfies the return-window hypotheses
`Window a t P Q (A / B)` on `[a, 3]`. The coefficient bounds and the Riccati equation are
restrictions of the hypotheses, and the required initial bound `a/4 ≤ (A / B) a ≤ 8a` is the
output of the initial layer (`Inlet.initial_lower`, `Inlet.initial_upper`). -/
theorem window : Window a t P Q (A/B) := by
  have h : Icc a 3 ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc_left w.apos.le
  exact ⟨w.apos,w.order,w.small,fun x hx => w.mass x (h hx),w.main,w.perr,w.qerr,
    ⟨w.inlet.initial_lower,w.inlet.initial_upper⟩,fun x hx => w.ode x (h hx)⟩

/-- Exponential gain on the short interval `[a, b]` (companion estimate (9.9)): under
`Amplitude a b t P Q A B`, `exp ((b - a) / (8 a)) · B a ≤ B b`. Indeed on `[a, b]` the ratio
satisfies `A / B ≥ a/4` (`Inlet.sustained`) and `P ≤ 2a²`, so
`(log B)' = (A / B) / P ≥ 1 / (8 a)`. -/
theorem gain : Real.exp ((b-a)/(8*a)) * B a ≤ B b := by
  have sub : Icc a b ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc w.apos.le (by linarith [w.short])
  let f := fun x => Real.log (B x) - x/(8*a)
  have d (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt f ((A x/P x)/B x - 1/(8*a)) x :=
    ((w.growth x (sub hx)).log (w.pos x (sub hx)).ne').fun_sub
      ((hasDerivAt_id' x).div_const (8*a))
  have m : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    rw [(d x h).deriv,div_right_comm,sub_nonneg]
    apply (le_div_iff₀ (w.pp x (sub h))).mpr
    apply le_trans _ (w.inlet.sustained x h)
    have q := w.apos
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [w.upper x ⟨q.le.trans h.1,h.2⟩]
  have la : a ∈ Icc a b := ⟨le_rfl,w.width⟩
  have lb : b ∈ Icc a b := ⟨w.width,le_rfl⟩
  have step := m la lb w.width
  have p : (b-a)/(8*a)+Real.log (B a) ≤ Real.log (B b) := by
    unfold f at step
    rw [sub_div]
    linarith
  simpa only [Real.exp_add,Real.exp_log (w.pos a (sub la)),Real.exp_log (w.pos b (sub lb))]
    using Real.exp_le_exp.mpr p

/-- A single simple return after the initial layer. Under `Amplitude a b t P Q A B` there is
a point `x` with `19/10 < x < 21/10` such that `A x = 0`, `deriv A x < 0`, `A > 0` on `[a, x)`
and `A < 0` on `(x, 3]`; in particular `x` is the only zero of `A` in `[a, 3]`. Moreover the
amplitude `B` at the return exceeds its value at `a` by an exponential factor:
`exp ((b - a) / (8 a)) · B a ≤ B x`, since `B` is nondecreasing on `[b, x]`. -/
theorem gain_and_return :
    ∃ x ∈ Ioo (19/10:ℝ) (21/10), A x = 0 ∧ deriv A x < 0 ∧
      (∀ s ∈ Ico a x, 0 < A s) ∧ (∀ s ∈ Ioc x 3, A s < 0) ∧
      Real.exp ((b-a)/(8*a)) * B a ≤ B x := by
  obtain ⟨x,hx,e,_,before,after⟩ := w.window.unique_return
  have xp : x ∈ Icc (0:ℝ) 3 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have za : A x = 0 := (div_eq_zero_iff.mp e).resolve_right (w.pos x xp).ne'
  have bp (s : ℝ) (hs : s ∈ Ico a x) : 0 < A s := by
    have pos := w.pos s ⟨w.apos.le.trans hs.1,hs.2.le.trans xp.2⟩
    simpa using (lt_div_iff₀ pos).mp (before s hs)
  refine ⟨x,hx,za,?_,bp,?_,w.gain.trans ?_⟩
  · rw [(w.flux x xp).deriv]
    apply mul_neg_of_neg_of_pos _ (w.pos x xp)
    have h : x ∈ Icc a 3 := ⟨by linarith [hx.1,w.width,w.short],xp.2⟩
    nlinarith [(abs_le.mp (w.qerr x h)).2,w.window.tet,w.window.unit,hx.1]
  · intro s hs
    have p := w.pos s ⟨xp.1.trans hs.1.le,hs.2⟩
    simpa using (div_lt_iff₀ p).mp (after s hs)
  · have h : b ≤ x := by linarith [w.short,hx.1]
    have su : Icc b x ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc (w.apos.le.trans w.width) xp.2
    have m : MonotoneOn B (Icc b x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (w.growth s (su hs)).continuousAt.continuousWithinAt)
        (fun s hs =>
          (w.growth s (su (interior_subset hs))).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(w.growth s (su (interior_subset hs))).deriv]
      rw [interior_Icc] at hs
      exact div_nonneg (bp s ⟨w.width.trans hs.1.le,hs.2⟩).le
        (w.pp s (su ⟨hs.1.le,hs.2.le⟩)).le
    exact m ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

end Amplitude
end
end BoussinesqWholePlane.Return
