/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Turn

/-!
# The pressure sign and the angle at the return

For the two amplitude equations `A' = Q B`, `B' = A / P` of a single return in the rescaled
variable `x ∈ [0, 3]`, under the hypotheses `Shear δ a b t P Q A B` of `Proof/Turn.lean`
(`δ = t³`, `0 < t ≤ 10⁻⁹`, `(9/10)δ² ≤ a² ≤ δ²`, `P` within `δ²/10` of `x⁴/4 + δ²(1 - x²)`, `Q`
within `δ` of `1 - x²/2`, `B > 0`), this module derives the two conclusions about the return
that are used for the incident wave on a local shear (`Proof/IncidentScale.lean`,
`Proof/IncidentReturn.lean`).

## Main results

* `Shear.pressure`: at every `x ∈ [a, 3]` the combination `B x k₂ - m δ A x / P x` is
  nonpositive, for any real `0 ≤ m ≤ 32` and `k₂ ≤ 0` such that `k₂ ≤ -1` if `x ≥ 19/10`. This
  is the abstract form of the pressure sign through the entire late interval (companion
  page 40); it is applied in `Proof/IncidentScale.lean` (`LocalShear.Incident.late_pressure`).
* `Shear.return_with_angle`: the amplitude `A` has a simple zero `x ∈ (19/10, 21/10)`, with
  `A > 0` on `[a, x)` and `A < 0` on `(x, 3]`; there `B x ≥ exp ((b - a)/(8a)) B a`, and the
  inclination `-k(x) δ / √(P x)` lies in `[2δ/5, 3δ/5]` for any function `k` within `1/100` of
  `1 - x²/2` on `[19/10, 21/10]`. It is applied in `Proof/IncidentReturn.lean`
  (`LocalShear.Incident.occurrence`).
-/

namespace BoussinesqWholePlane.Return.Shear
open Set
noncomputable section

variable {δ a b t : ℝ} {P Q A B : ℝ → ℝ} (w : Shear δ a b t P Q A B)
include w

/-- Sign of the pressure combination on the whole interval `[a, 3]`. Assume
`Shear δ a b t P Q A B`, let `x ∈ [a, 3]` and let the real numbers `m`, `k₂` satisfy
`0 ≤ m ≤ 32`, `k₂ ≤ 0`, and `k₂ ≤ -1` if `x ≥ 19/10`. Then `B x * k₂ - m δ A x / P x ≤ 0`.
In the application (`LocalShear.Incident.late_pressure`) `A` is the rescaled amplitude, `k₂`
the vertical component of the rescaled covector and `m` its pressure multiplier, so that the
left side is the pressure coefficient (`LocalShear.Incident.pressure_eq`). Where `A x ≥ 0` both
terms are nonpositive; `A x < 0` forces `x ≥ 19/10`, and there `A x / B x ≥ -3` (the ratio is
within `1/100` of the cubic `model`) and `P x ≥ 1 ≥ 3 m δ`, so `B x * k₂ ≤ -B x` dominates. -/
theorem pressure (x m k₂ : ℝ) (hx : x ∈ Icc a 3)
    (hm : 0 ≤ m) (h : m ≤ 32) (hk : k₂ ≤ 0) (late : 19/10 ≤ x → k₂ ≤ -1) :
    B x * k₂ - m*δ*A x / P x ≤ 0 := by
  have u : x ∈ Icc (0:ℝ) 3 := ⟨w.start.le.trans hx.1,hx.2⟩
  have b' := w.pos x u
  have p' := w.toAmplitude.pp x u
  have e := mul_nonneg hm w.dpos.le
  by_cases ha : 0 ≤ A x
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos b'.le hk).trans
      (div_nonneg (mul_nonneg e ha) p'.le))
  have y : 19/10 ≤ x := by
    by_contra! p
    have k := w.toAmplitude.window.before x ⟨hx.1,p.le⟩
    exact ha (by simpa using ((lt_div_iff₀ b').mp k).le)
  have z : x ∈ Icc (1:ℝ) 3 := ⟨by linarith,hx.2⟩
  have k := (abs_le.mp ((w.toAmplitude.window.tail_bound x z).trans
    (w.toAmplitude.window.barrier_small x z))).1
  rw [Pi.div_apply] at k
  have l : -3 ≤ model x - 1/100 := by
    unfold model
    have q := pow_le_pow_left₀ u.1 u.2 2
    linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr u.2)]
  have d : -3 * B x ≤ A x := (le_div_iff₀ b').mp (by linarith)
  have r : 1 ≤ P x := by
    linarith [w.toAmplitude.main x hx,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/10) y 4]
  have s : 3*(m*δ) ≤ P x := by linarith [mul_le_mul h w.dsmall w.dpos.le (by norm_num)]
  rw [sub_nonpos,le_div_iff₀ p']
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (late y) b'.le) p'.le,
    mul_le_mul_of_nonneg_left d e,mul_le_mul_of_nonneg_right s b'.le]

/-- The simple return together with its angle. Assume `Shear δ a b t P Q A B` and let
`k : ℝ → ℝ` satisfy `|k x - (1 - x²/2)| ≤ 1/100` on `[19/10, 21/10]`. Then there is a point
`x ∈ (19/10, 21/10)` with `A x = 0` and `deriv A x < 0`, such that `A > 0` on `[a, x)` and
`A < 0` on `(x, 3]`, the amplitude `B` has grown: `exp ((b - a)/(8a)) * B a ≤ B x`, and the
inclination satisfies `2δ/5 ≤ -k x * δ / √(P x) ≤ 3δ/5`. This combines
`Amplitude.gain_and_return` with `Shear.inclination` at the return point. -/
theorem return_with_angle (k : ℝ → ℝ)
    (hk : ∀ x ∈ Icc (19/10:ℝ) (21/10), |k x - (1-x^2/2)| ≤ 1/100) :
    ∃ x ∈ Ioo (19/10:ℝ) (21/10), A x = 0 ∧ deriv A x < 0 ∧
      (∀ s ∈ Ico a x, 0 < A s) ∧ (∀ s ∈ Ioc x 3, A s < 0) ∧
      Real.exp ((b-a)/(8*a)) * B a ≤ B x ∧
      2/5 * δ ≤ -k x * δ / Real.sqrt (P x) ∧
      -k x * δ / Real.sqrt (P x) ≤ 3/5 * δ := by
  obtain ⟨x,hx,z,d,l,r,g⟩ := w.toAmplitude.gain_and_return
  have e := Ioo_subset_Icc_self hx
  exact ⟨x,hx,z,d,l,r,g,w.inclination x (k x) e (hk x e)⟩

end
end BoussinesqWholePlane.Return.Shear
