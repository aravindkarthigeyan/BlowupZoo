/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Incident

/-!
# Converting angles and gain to shear coordinates

An incident profile `LocalShear.Incident` on a return window is stated in the physical
normalization: window variable `x ∈ [0, 3]`, covector `(v, w)`, angular amplitude `A` and
gradient amplitude `B`. The return analysis of `Turn.lean`, `Gain.lean` and `ReturnPressure.lean`
is stated for the abstract structure `Shear δ a b t P Q A B`. This module fixes the parameters of
that structure, namely gain interval `[a, b]` with `a = δ ρ` and `b = √δ/2`, and auxiliary
parameter `t = δ^(1/3)`, and translates three of its outputs back to the physical variables.
The resulting `Shear` system is used in `IncidentSize.lean`, `IncidentReturn.lean` and
`WindowReturn.lean`.

## Main results

* `LocalShear.Incident.to_shear`: an incident profile with `δ ≤ (10⁻⁹)³` gives a `Shear` system
  for `P = δ² (v² + w²)`, `Q = (β/L) v` and the rescaled amplitude `(δ β/ρ) A`.
* `LocalShear.Incident.singular_gain`: the gain exponent `(b - a)/(8 a)` of `Amplitude.gain` is
  at least `1/(32 √δ)` for these `a`, `b`.
* `LocalShear.Incident.late_pressure`: the pressure amplitude `B w - 2 A · work/(v² + w²)` is
  nonpositive on `[δ ρ, 3]`.
* `LocalShear.Incident.angle_convert`: the inclination `-horizontal · δ/√P` in shear coordinates
  is `-v/√(v² + w²)`.

`singular_gain` and `late_pressure` belong to the companion steps "The gain during the short
initial interval" (page 38) and "The pressure sign through the entire late interval" (page 40).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace LocalShear.Incident
variable {h : LocalShear δ L ρ} {β : ℝ} {A B : ℝ → ℝ}
variable (e : h.Incident β A B)

include e

/-- An incident profile is a `Shear` system in the normalization of `Turn.lean`. Let `h` be a
`LocalShear δ L ρ` and `e : h.Incident β A B`, and assume `δ ≤ (10⁻⁹)³`. Then
`Shear δ a b t P Q Ã B` holds with `a = δ ρ`, `b = √δ/2`, `t = δ^(1/3)`,
`P = δ² (v² + w²)` (`h.cov.P`), `Q = (β/L) v` (`h.cov.Q β`) and the rescaled angular amplitude
`Ã = (δ β/ρ) A` (`resc δ β ρ A`). In particular `Ã' = Q B` and `B' = Ã/P` on `[0, 3]`, with
`b² = δ/4` and `δ = t³`. This is `Incident.shear` with the parameters `b` and `t` chosen. -/
lemma to_shear (small : δ ≤ (1/1000000000:ℝ)^3) :
    Shear δ (δ*ρ) (Real.sqrt δ/2) (δ^((↑(3:ℕ):ℝ)⁻¹))
      h.cov.P (h.cov.Q β) (resc δ β ρ A) B := by
  have p := h.pos
  have q := Real.rpow_inv_natCast_pow p.le (by decide : (3:ℕ) ≠ 0)
  apply e.shear (by positivity) _ q.symm (by positivity)
  · rw [div_pow,Real.sq_sqrt p.le]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  exact q.trans_le small

omit e in
include h in
/-- Lower bound for the gain exponent: `1/(32 √δ) ≤ (√δ/2 - δ ρ)/(8 δ ρ)`. The only hypothesis
is the existence of a `LocalShear δ L ρ`, through `0 < δ ≤ 1/1000` and `0 < ρ ≤ 1`. The right
side is the exponent `(b - a)/(8 a)` of `Amplitude.gain` for `a = δ ρ` and `b = √δ/2`, so that
gain factor is at least `exp (1/(32 √δ))`; this is how `Incident.occurrence` obtains the gain
`exp (1/(32 √δ))` of its `Event`. -/
lemma singular_gain : 1/(32*Real.sqrt δ) ≤ (Real.sqrt δ/2-δ*ρ)/(8*(δ*ρ)) := by
  have n := h.pos
  have r := h.rt
  have l : Real.sqrt δ ≤ 1/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,h.small.trans (by norm_num)⟩
  have u := mul_le_mul_of_nonneg_left h.cov.ru n.le
  have v := mul_le_mul l u (mul_pos n r).le (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [u,v,Real.sq_sqrt n.le]

/-- Sign of the pressure after the initial layer: for `e : h.Incident β A B` with
`δ ≤ (10⁻⁹)³` and every `x ∈ [δ ρ, 3]`, the pressure amplitude
`pressure h A B x = B x · w x - 2 A x · work x/(v x² + w x²)` is nonpositive. The proof rewrites
it in shear coordinates by `Incident.pressure_eq` and applies `Shear.pressure` with the
multiplier and vertical-component bounds of `Covector.sign` and `Covector.vertical_sign`. -/
lemma late_pressure (small : δ ≤ (1/1000000000:ℝ)^3)
    (x : ℝ) (hx : x ∈ Icc (δ*ρ) 3) : pressure h A B x ≤ 0 := by
  have s := h.cov.sign e.near _ hx
  have v := h.cov.vertical_sign _ hx
  rw [e.pressure_eq]
  exact (e.to_shear small).pressure _ _ _ hx s.1 s.2 v.1.le v.2

omit e in
/-- Inclination of the covector in the two normalizations: for a `LocalShear δ L ρ` (only
`δ > 0` is used) and every real `x`,
`-(h.cov.horizontal x) · δ/√(h.cov.P x) = -v x/√(v x² + w x²)`,
since `h.cov.horizontal = v` and `h.cov.P = δ² (v² + w²)`. No incident profile is needed. -/
lemma angle_convert (x : ℝ) :
    -h.cov.horizontal x * δ / Real.sqrt (h.cov.P x) =
    -h.v x / Real.sqrt (h.v x^2+h.w x^2) := by
  have p := h.pos
  rw [h.first,h.size,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq p.le,mul_comm (-h.v x)]
  exact mul_div_mul_left _ _ p.ne'

end LocalShear.Incident

end
end BoussinesqWholePlane.Return
