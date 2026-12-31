/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Return

/-!
# Entry into the return window: the short initial interval

The return analysis studies the quotient `R = A/B` of the two linear amplitudes, which solves
the scalar Riccati equation `R' = Q - R²/P` in the rescaled time `ξ` (written `x` here). This
module treats the short initial interval `[0, b]`, on which the mass coefficient `P` is of size
`a²` and the source `Q` is of size one. The only assumption on the incoming value
`R 0` of the ratio is the one-sided bound `-a/10 ≤ R 0`: it may be an arbitrary positive number
or a small negative one, and no upper bound on `R 0` is used.

Whenever `|R| ≤ a/4` the equation gives `R' > 7/20`. Hence the line `-a/10 + (7/20) x` is a
lower barrier on `[0, a]` and the constant `a/4` is a lower barrier on `[a, b]`; an upper
barrier `8a²` for `x * R x` on `[0, a]` gives the complementary bound at `x = a`.

## Main definitions

* `Inlet a b P Q R`: the hypotheses on `[0, b]` (two-sided bounds on `P` and `Q`, the incoming
  bound on `R 0` and the Riccati equation).

## Main results

* `Inlet.initial_lower`, `Inlet.initial_upper`: `a/4 ≤ R a ≤ 8a`, the entry condition
  (field `initial`) of the return window `Window` of `Proof/Riccati.lean`, supplied to it in
  `Amplitude.window` (`Proof/Gain.lean`).
* `Inlet.sustained`: `a/4 ≤ R` on `[a, b]`, the input of the amplitude gain `Amplitude.gain`
  (`Proof/Gain.lean`).

Companion: Section "The gain during the short initial interval" of the return chapter
(`return.tex`, page 38 of the PDF).
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- Hypotheses on the short initial interval `[0, b]` of the return analysis, for a scale
`0 < a ≤ b`, a mass coefficient `P`, a source `Q` and a ratio `R` (in the
application `R = A/B` is the quotient of the two linear amplitudes, see `Amplitude.inlet`):
on `[0, b]` one has `a²/2 ≤ P ≤ 2a²` and `1/2 ≤ Q ≤ 2`, the incoming value satisfies
`-a/10 ≤ R 0` (no upper bound is assumed), and `R` solves the Riccati equation
`R' = Q - R²/P` at every point of `[0, b]`. -/
structure Inlet (a b : ℝ) (P Q R : ℝ → ℝ) : Prop where
  /-- The scale `a` is positive. -/
  apos : 0 < a
  /-- The interval `[0, b]` reaches at least to `a`: `a ≤ b`. -/
  order : a ≤ b
  /-- The mass coefficient is comparable to `a²` on `[0, b]`: `a²/2 ≤ P x ≤ 2a²`. -/
  mass : ∀ x ∈ Icc 0 b, a^2/2 ≤ P x ∧ P x ≤ 2*a^2
  /-- The source is of size one on `[0, b]`: `1/2 ≤ Q x ≤ 2`. -/
  source : ∀ x ∈ Icc 0 b, 1/2 ≤ Q x ∧ Q x ≤ 2
  /-- The incoming value of the ratio is not too negative: `-a/10 ≤ R 0`. No upper bound. -/
  incoming : -a/10 ≤ R 0
  /-- Riccati equation: at every `x ∈ [0, b]` the function `R` is differentiable (as a function
  on `ℝ`, two-sidedly also at the endpoints) with derivative `Q x - (R x)²/P x`. -/
  ode : ∀ x ∈ Icc 0 b, HasDerivAt R (Q x - R x^2/P x) x

namespace Inlet
variable {a b : ℝ} {P Q R : ℝ → ℝ} (w : Inlet a b P Q R)
include w

/-- Under `Inlet a b P Q R`, the mass coefficient is positive on the initial interval:
`0 < P x` for `x ∈ [0, b]` (from `a²/2 ≤ P x` and `0 < a`). -/
theorem pp (x : ℝ) (hx : x ∈ Icc 0 b) : 0 < P x :=
  lt_of_lt_of_le (by have := w.apos; positivity) (w.mass x hx).1

/-- Under `Inlet a b P Q R`, at a point `x ∈ [0, b]` where the ratio is small, `|R x| ≤ a/4`,
the right-hand side of the Riccati equation is bounded below: `7/20 < Q x - (R x)²/P x`
(since `(R x)²/P x ≤ 1/8` and `Q x ≥ 1/2`). This is the barrier inequality behind
`initial_lower` and `sustained`. -/
theorem advance (x : ℝ) (hx : x ∈ Icc 0 b) (r : |R x| ≤ a/4) :
    7/20 < Q x - R x^2/P x := by
  have f : R x ^ 2 / P x ≤ 1/8 := by
    rw [div_le_iff₀ (w.pp x hx)]
    have e := pow_le_pow_left₀ (abs_nonneg _) r 2
    rw [sq_abs] at e
    linarith [(w.mass x hx).1]
  linarith [(w.source x hx).1]

/-- Under `Inlet a b P Q R`, the ratio at `x = a` satisfies `a/4 ≤ R a`: the line
`-a/10 + (7/20) x` is a lower barrier for `R` on `[0, a]`, starting from `-a/10 ≤ R 0`.
This is the lower half of the entry condition of the return window (`Amplitude.window`). -/
theorem initial_lower : a/4 ≤ R a := by
  have sub : Icc (0:ℝ) a ⊆ Icc 0 b := Icc_subset_Icc_right w.order
  have c : ContinuousOn R (Icc 0 a) :=
    fun x hx => (w.ode x (sub hx)).continuousAt.continuousWithinAt
  have lower : -R a ≤ a/10 - 7/20*a := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f:=fun x => -R x) (f':=fun x => -(Q x - R x^2/P x)) c.neg
      (fun x hx => (w.ode x (sub (Ico_subset_Icc_self hx))).neg.hasDerivWithinAt)
      (B:=fun x => a/10 - 7/20*x) (B':=fun _ => -(7/20))
      (by linarith [w.incoming]) ?_ ?_ (show a ∈ Icc 0 a from ⟨w.apos.le,le_rfl⟩)
    · intro x
      simpa using (((hasDerivAt_id' x).const_mul (7/20)).const_sub (a/10))
    · intro x hx eq
      have s : |R x| ≤ a/4 := abs_le.mpr ⟨by linarith [hx.1,w.apos],by linarith [hx.2]⟩
      linarith [w.advance x (sub (Ico_subset_Icc_self hx)) s]
  linarith

/-- Under `Inlet a b P Q R`, the ratio at `x = a` satisfies `R a ≤ 8a`, with no upper bound
assumed on `R 0`: the constant `8a²` is an upper barrier for `x * R x` on `[0, a]`, which
starts at zero. This is the upper half of the entry condition of the return window
(`Amplitude.window`). -/
theorem initial_upper : R a ≤ 8*a := by
  have sub : Icc (0:ℝ) a ⊆ Icc (0:ℝ) b := Icc_subset_Icc_right w.order
  have d (x : ℝ) (hx : x ∈ Icc 0 a) :
      HasDerivAt (fun u => u * R u) (R x + x * (Q x - R x^2/P x)) x := by
    simpa using (hasDerivAt_id' x).fun_mul (w.ode x (sub hx))
  have high : a*R a ≤ 8*a^2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f:=fun x => x*R x) (f':=fun x => R x + x*(Q x - R x^2/P x))
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (B:=fun _ => 8*a^2) (B':=fun _ => 0) (by simp only [zero_mul]; positivity)
      (fun _ => hasDerivAt_const _ _) ?_ (show a ∈ Icc 0 a from ⟨w.apos.le,le_rfl⟩)
    intro x hx eq
    have h := sub (Ico_subset_Icc_self hx)
    have p := w.pp x h
    have xpos : 0 < x := by
      by_contra! hn
      have z := le_antisymm hn hx.1
      rw [z,zero_mul] at eq
      nlinarith [w.apos]
    have big : 8*a ≤ R x := by
      apply le_of_mul_le_mul_left _ xpos
      linarith [mul_le_mul_of_nonneg_left hx.2.le w.apos.le]
    have hp : 4*P x ≤ x*R x := by linarith [(w.mass _ h).2]
    have hq : x*Q x ≤ 2*x := by nlinarith [(w.source x h).2]
    have pr : 0 < R x := by linarith [w.apos]
    have k : 4*R x ≤ x*(R x^2/P x) := by
      rw [← mul_div_assoc,le_div_iff₀ p]
      linarith [mul_le_mul_of_nonneg_right hp pr.le]
    linarith [hx.2,w.apos]
  apply le_of_mul_le_mul_left _ w.apos
  linarith

/-- Under `Inlet a b P Q R`, the lower bound persists after `a`: `a/4 ≤ R x` for all
`x ∈ [a, b]`, the constant `a/4` being a lower barrier there. It gives the growth rate
`R/P ≥ 1/(8a)` of the amplitude used in `Amplitude.gain`. -/
theorem sustained (x : ℝ) (hx : x ∈ Icc a b) : a/4 ≤ R x := by
  have sub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left w.apos.le
  have c : ContinuousOn R (Icc a b) :=
    fun s hs => (w.ode s (sub hs)).continuousAt.continuousWithinAt
  have z : -R x ≤ -(a/4) := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f:=fun s => -R s) (f':=fun s => -(Q s - R s^2/P s)) c.neg
      (fun s hs => (w.ode s (sub (Ico_subset_Icc_self hs))).neg.hasDerivWithinAt)
      (B:=fun _ => -(a/4)) (B':=fun _ => 0)
      (neg_le_neg w.initial_lower) (fun _ => hasDerivAt_const _ _) ?_ hx
    intro s hs e
    have hr : |R s| ≤ a/4 := abs_le.mpr ⟨by linarith [w.apos],by linarith⟩
    linarith [w.advance s (sub (Ico_subset_Icc_self hs)) hr]
  linarith

end Inlet
end
end BoussinesqWholePlane.Return
