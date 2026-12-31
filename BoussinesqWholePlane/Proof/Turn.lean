/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Gain

/-!
# The turn of the shear amplitude system and the inclination at the return

Robustness of the angular change for the normalized shear polynomial.
The assumptions below are finite pointwise errors, not asymptotic
notation.

The module studies, on the interval `0 ≤ x ≤ 3`, a pair of real amplitudes `A`, `B` solving the
linear system `A' = Q B`, `B' = A / P`, whose coefficients are explicit perturbations of the
normalized shear profiles: `P x` is within `δ²/10` of `x⁴/4 + δ²(1 - x²)` and `Q x` is within `δ`
of `1 - x²/2`. Here `δ > 0` is the small shear parameter, tied to an auxiliary parameter `t` by
`δ = t³` with `0 < t ≤ 10⁻⁹`. These hypotheses are packaged in the structure `Shear`.

## Main definitions

* `Shear δ a b t P Q A B`: the hypotheses above together with the endpoints `a` (of size `δ`,
  with `(9/10)δ² ≤ a² ≤ δ²`) and `b = √δ/2` of the initial layer, positivity of `B` and the
  incoming bound `A 0 / B 0 ≥ -a/10`.

## Main results

* `Shear.main_bound`, `Shear.poly_error`: the bounds `x⁴/8 + δ²/2 ≤ P x` and
  `|P x - x⁴/4| ≤ 16δ²` on `[0,3]`.
* `Shear.toAmplitude`: a `Shear` datum satisfies all hypotheses of the structure `Amplitude` of
  `Proof/Gain.lean`, so the gain and simple-return results proved there apply to it.
* `Shear.inclination`: for `19/10 ≤ x ≤ 21/10` and any `k` within `1/100` of `1 - x²/2`, the
  quantity `-k δ / √(P x)` (the inclination) lies between `(2/5)δ` and `(3/5)δ`. It is combined with
  `Amplitude.gain_and_return` in `Shear.return_with_angle` (`Proof/ReturnPressure.lean`).

In the library the structure is instantiated by `LocalShear.Incident.shear`
(`Proof/Incident.lean`), with the fields `pmain` and `qmain` supplied from
`Proof/CovectorMain.lean`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- Hypotheses on a perturbed shear amplitude system on `0 ≤ x ≤ 3`. The real parameters are
the shear size `δ`, the positive endpoints `a`, `b` of the initial layer (with `a² ≈ δ²` and
`b² = δ/4`; the order `a ≤ b` is not assumed but follows, see `Shear.width`) and an auxiliary
small parameter `t` with `δ = t³`, `0 < t ≤ 10⁻⁹`; the functions are the coefficients `P`, `Q`
and the amplitudes `A`, `B`, which solve `A' = Q B`, `B' = A / P` on `[0,3]` with `B > 0` there
and `A 0 / B 0 ≥ -a/10`. The coefficients are quantitatively close to the model profiles
`x⁴/4 + δ²(1 - x²)` and `1 - x²/2`. All bounds are explicit pointwise inequalities. These
hypotheses imply those of `Amplitude` (see `Shear.toAmplitude`). -/
structure Shear (δ a b t : ℝ) (P Q A B : ℝ → ℝ) : Prop where
  /-- The auxiliary parameter `t` is positive. -/
  positive : 0 < t
  /-- The auxiliary parameter is small: `t ≤ 10⁻⁹`. -/
  small : t ≤ 1/1000000000
  /-- The shear size is the cube of the auxiliary parameter: `δ = t³` (so, with the two
  previous fields, `0 < δ ≤ 10⁻²⁷`). -/
  scale : δ = t^3
  /-- The left endpoint `a` of the initial layer is positive. -/
  start : 0 < a
  /-- The left endpoint is comparable to `δ`: `(9/10)δ² ≤ a² ≤ δ²`. -/
  start_sq : 9/10 * δ^2 ≤ a^2 ∧ a^2 ≤ δ^2
  /-- The right endpoint `b` of the initial layer is positive. -/
  finish : 0 < b
  /-- The right endpoint satisfies `b² = δ/4`, that is `b = √δ/2`. -/
  end_sq : b^2 = δ/4
  /-- On `[0,3]` the coefficient `P` is within `δ²/10` of the model `x⁴/4 + δ²(1 - x²)`. -/
  pmain : ∀ x ∈ Icc 0 3, |P x - (x^4/4+δ^2*(1-x^2))| ≤ δ^2/10
  /-- On `[0,3]` the coefficient `Q` is within `δ` of the model `1 - x²/2`. -/
  qmain : ∀ x ∈ Icc 0 3, |Q x - (1-x^2/2)| ≤ δ
  /-- The amplitude `B` is positive on `[0,3]`. -/
  pos : ∀ x ∈ Icc 0 3, 0 < B x
  /-- Incoming condition at `x = 0`: the ratio `A 0 / B 0` is at least `-a/10`. -/
  incoming : -a/10 ≤ A 0 / B 0
  /-- First amplitude equation: `A' x = Q x * B x` at every `x ∈ [0,3]`. -/
  flux : ∀ x ∈ Icc 0 3, HasDerivAt A (Q x * B x) x
  /-- Second amplitude equation: `B' x = A x / P x` at every `x ∈ [0,3]`. -/
  growth : ∀ x ∈ Icc 0 3, HasDerivAt B (A x / P x) x

namespace Shear
variable {δ a b t : ℝ} {P Q A B : ℝ → ℝ} (w : Shear δ a b t P Q A B)
include w

/-- Under `Shear δ a b t P Q A B`, the shear size is positive: `0 < δ` (since `δ = t³`, `t > 0`). -/
theorem dpos : 0 < δ := w.scale.symm ▸ pow_pos w.positive 3

/-- Under `Shear δ a b t P Q A B`, the shear size is small: `δ ≤ 1/1000` (from `δ = t³` and
`t ≤ 10⁻⁹`; this is a deliberately weak consequence of `δ ≤ 10⁻²⁷`). -/
theorem dsmall : δ ≤ 1/1000 := by
  rw [w.scale]
  exact (pow_le_pow_left₀ w.positive.le w.small 3).trans (by norm_num)

/-- Under `Shear δ a b t P Q A B`, the endpoints of the initial layer are ordered: `a ≤ b`
(because `a² ≤ δ²`, `b² = δ/4` and `δ ≤ 1/1000`). -/
theorem width : a ≤ b := by
  nlinarith [w.start_sq.2,w.end_sq,w.finish,w.start,
    mul_le_mul_of_nonneg_right w.dsmall w.dpos.le,w.dpos]

/-- Under `Shear δ a b t P Q A B`, the right endpoint of the initial layer satisfies `b ≤ 1`. -/
theorem short : b ≤ 1 := by nlinarith [w.end_sq,w.dsmall]

/-- Lower bound for the coefficient `P` under `Shear δ a b t P Q A B`: for every `x ∈ [0,3]`,
`x⁴/8 + δ²/2 ≤ P x`. In particular `P` is positive on `[0,3]`. -/
theorem main_bound (x : ℝ) (hx : x ∈ Icc 0 3) :
    x^4/8 + δ^2/2 ≤ P x := by
  have l := (abs_le.mp (w.pmain x hx)).1
  have z := pow_le_pow_left₀ w.dpos.le w.dsmall 2
  linarith [sq_nonneg (x^2 - 4*δ^2),mul_le_mul_of_nonneg_right z (sq_nonneg δ),
    sq_nonneg δ]

/-- Under `Shear δ a b t P Q A B`, the coefficient `P` is close to the pure quartic: for every
`x ∈ [0,3]`, `|P x - x⁴/4| ≤ 16 δ²`. -/
theorem poly_error (x : ℝ) (hx : x ∈ Icc 0 3) :
    |P x - x^4/4| ≤ 16*δ^2 := by
  have e := abs_le.mp (w.pmain x hx)
  have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg δ)
  exact abs_le.mpr ⟨by linarith [e.1,sq_nonneg δ],
    by linarith [e.2,mul_nonneg (sq_nonneg δ) (sq_nonneg x),sq_nonneg δ]⟩

/-- A `Shear δ a b t P Q A B` datum satisfies the hypotheses `Amplitude a b t P Q A B` of
`Proof/Gain.lean` (the parameter `δ` is eliminated using `δ = t³`, which gives `δ² = t⁶` and
`δ ≤ t²`): `0 < a ≤ b ≤ 1`, `a ≤ t ≤ 10⁻⁹`,
`a²/2 ≤ P` on `[0,3]`, `P ≤ 2a²` and `1/2 ≤ Q ≤ 2` on `[0,b]`, and on `[a,3]` the bounds
`x⁴/8 ≤ P x`, `|P x - x⁴/4| ≤ 16 t⁶`, `|Q x - (1 - x²/2)| ≤ t²`; positivity of `B`, the incoming
bound and the two differential equations are carried over unchanged. This makes the gain and
simple-return results for `Amplitude` available for shear data. -/
theorem toAmplitude : Amplitude a b t P Q A B := by
  have p := w.dpos
  have small := w.dsmall
  have h : δ ≤ t^2 := by
    rw [w.scale]
    nlinarith [mul_le_mul_of_nonneg_right w.small (sq_nonneg t)]
  have o : a ≤ t := by
    have u : a ≤ δ := by nlinarith [w.start_sq.2,w.start]
    exact u.trans (h.trans (by nlinarith [w.positive,w.small]))
  have sub : Icc (0:ℝ) b ⊆ Icc 0 3 := Icc_subset_Icc_right (by linarith [w.short])
  have su : Icc a 3 ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc_left w.start.le
  refine ⟨w.start,w.width,w.short,o,w.small,?_,?_,?_,?_,?_,?_,w.pos,w.incoming,w.flux,w.growth⟩
  · intro x hx
    linarith [w.main_bound x hx,w.start_sq.2,show 0 ≤ x^4 by positivity]
  · intro x hx
    have u : x^2 ≤ δ/4 := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq w.end_sq
    have z := pow_le_pow_left₀ (sq_nonneg _) u 2
    linarith [(abs_le.mp (w.pmain x (sub hx))).2,w.start_sq.1,
      mul_nonneg (sq_nonneg δ) (sq_nonneg x),sq_nonneg δ]
  · intro x hx
    have u : x^2 ≤ δ/4 := (pow_le_pow_left₀ hx.1 hx.2 2).trans_eq w.end_sq
    obtain ⟨h₁,h₂⟩ := abs_le.mp (w.qmain x (sub hx))
    constructor <;> linarith [sq_nonneg x]
  · intro x hx
    linarith [w.main_bound x (su hx),sq_nonneg δ]
  · intro x hx
    convert w.poly_error x (su hx) using 1
    rw [w.scale]; ring
  · exact fun x hx => (w.qmain _ (su hx)).trans h

/-- Two-sided bound for the quantity `-k δ / √(P x)` near `x = 2`, under
`Shear δ a b t P Q A B`: if `19/10 ≤ x ≤ 21/10` and the real number `k` satisfies
`|k - (1 - x²/2)| ≤ 1/100`, then `(2/5) δ ≤ -k δ / √(P x) ≤ (3/5) δ`. (There `-k` is within
`1/100` of `x²/2 - 1` and `√(P x)` is within `1/100` of `x²/2`.) Applied at the zero of `A`
with `k` a function value, it gives the last conclusion of `Shear.return_with_angle`
(`Proof/ReturnPressure.lean`); downstream (`Proof/IncidentScale.lean`) this quantity, with `k`
the horizontal component of the covector, is called the inclination. -/
theorem inclination (x k : ℝ) (hx : x ∈ Icc (19/10:ℝ) (21/10))
    (hk : |k - (1-x^2/2)| ≤ 1/100) :
    2/5 * δ ≤ -k * δ / Real.sqrt (P x) ∧ -k * δ / Real.sqrt (P x) ≤ 3/5 * δ := by
  have h : x ∈ Icc (0:ℝ) 3 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have l := pow_le_pow_left₀ (show (0:ℝ) ≤ 19/10 by norm_num) hx.1 2
  have u := pow_le_pow_left₀ h.1 hx.2 2
  have z := pow_le_pow_left₀ w.dpos.le w.dsmall 2
  obtain ⟨e₁,e₂⟩ := abs_le.mp (w.poly_error x h)
  have pp := w.toAmplitude.pp x h
  have m := Real.sq_sqrt pp.le
  have ps := Real.sqrt_pos.mpr pp
  have sm : Real.sqrt (P x) ≤ x^2/2+1/100 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith⟩
  have lg : x^2/2-1/100 ≤ Real.sqrt (P x) := by
    by_contra! hu
    linarith [pow_lt_pow_left₀ hu ps.le (show 2 ≠ 0 by decide)]
  have e := abs_le.mp hk
  rw [le_div_iff₀ ps,div_le_iff₀ ps]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show 2/5 * Real.sqrt (P x) ≤ -k by linarith) w.dpos.le]
  · linarith [mul_le_mul_of_nonneg_right (show -k ≤ 3/5 * Real.sqrt (P x) by linarith) w.dpos.le]

end Shear
end
end BoussinesqWholePlane.Return
