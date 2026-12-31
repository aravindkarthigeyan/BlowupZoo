/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.LocalShear
import BoussinesqWholePlane.Proof.ReturnPressure

/-! # Rescaling an incident profile and its pressure

A wave arriving at a return window is described, in the window variable `x ∈ [0, 3]`, by an
angular amplitude `A` and a positive amplitude `B` driven by the components `(v, w)` of the
incident covector of a `LocalShear δ L ρ` (velocity-gradient entries within `δ^10` of an
explicit nilpotent shear, `δ² + L² = 1`, `ρ = √L`). This module packages that description as
`LocalShear.Incident`, rescales `A` by the factor `δ β / ρ` (the variable `U` of the
companion), and shows that the rescaled pair satisfies the normalized turning system `Shear`
of `Proof/Turn.lean`, whose coefficients are `P = δ² (v² + w²)` and `Q β = (β / L) v`, built
from the rescaled covector `h.cov = δ (v, w)`. It also rewrites the pressure coefficient of
the wave in the rescaled variables.

## Main definitions

* `LocalShear.Incident`: the amplitude system of an incident wave on `[0, 3]`, with `β` within
  `δ^10` of `L` and a lower bound on the incoming data at `x = 0`.
* `LocalShear.resc`: the rescaled angular amplitude `x ↦ (δ β / ρ) A x`.
* `LocalShear.Incident.pressure`: the pressure coefficient `B w - 2 A · work / (v² + w²)`.

## Main results

* `LocalShear.Incident.lower`: the incoming ratio satisfies `-(δ ρ)/10 ≤ resc A 0 / B 0`.
* `LocalShear.Incident.shear`: the rescaled pair `(resc A, B)` is a `Shear` system whose
  initial layer has left endpoint `δ ρ`.
* `LocalShear.Incident.pressure_eq`: the pressure coefficient expressed through the vertical
  component, the pressure multiplier and the squared length of `h.cov`.

Companion: the part "The first return on an accelerating shear", subsections "Rescaling a wave
with a past history" (page 36), "The gain during the short initial interval" (page 38) and
"The pressure sign through the entire late interval" (page 40).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace LocalShear
variable (h : LocalShear δ L ρ)
variable {β t b : ℝ} {A B : ℝ → ℝ}

/-- The amplitude system of a wave incident on the local shear `h : LocalShear δ L ρ`, in the
window variable `x ∈ [0, 3]`: `A' = v B / (δ ρ)` and `B' = β A / (δ ρ (v² + w²))`, where
`(v, w)` is the incident covector of `h`, with `B > 0`, with `β` within `δ^10` of `L`, and
with a one-sided bound on the data at `x = 0`.
In the companion's notation, with `G = g²` the scale of the stage, the input `A` is the
physical angular amplitude multiplied by `g = √G`, and `β` denotes the physical coefficient
divided by `G`. The field `incoming` is the lower bound on the initial logarithmic slope of
`|k| B`, `k = (v, w)`, after scaling. -/
structure Incident (β : ℝ) (A B : ℝ → ℝ) : Prop where
  /-- The coefficient `β` is within `δ^10` of the large shear component `L`. -/
  near : |β-L| ≤ δ^10
  /-- For every `x ∈ [0, 3]`, `A` is differentiable at `x` with `A' x = v x * B x / (δ ρ)`. -/
  angle : ∀ x ∈ Icc 0 3, HasDerivAt A (h.v x*B x/(δ*ρ)) x
  /-- For every `x ∈ [0, 3]`, `B` is differentiable at `x` with
  `B' x = β * A x / (δ ρ (v x ^ 2 + w x ^ 2))`. -/
  growth : ∀ x ∈ Icc 0 3, HasDerivAt B (β*A x/(δ*ρ*(h.v x^2+h.w x^2))) x
  /-- The amplitude `B` is strictly positive on `[0, 3]`. -/
  pos : ∀ x ∈ Icc 0 3, 0 < B x
  /-- Incoming bound at `x = 0`: `-2 δ B 0 ≤ β A 0 - a 0 * B 0`, where `a` is the first entry
  of the normalized velocity gradient of `h`. -/
  incoming : -2*δ*B 0 ≤ β*A 0 - h.a 0*B 0

/-- The rescaled angular amplitude `x ↦ (δ β / ρ) * A x`. With this normalization an
`Incident` pair `(A, B)` becomes a `Shear` pair `(resc δ β ρ A, B)`; see `Incident.shear`. -/
def resc (δ β ρ : ℝ) (A : ℝ → ℝ) (x : ℝ) := δ*β/ρ*A x

variable {h}

namespace Incident
variable (e : h.Incident β A B)
include e

/-- For an incident wave `e : h.Incident β A B` on a local shear `h : LocalShear δ L ρ`, the
rescaled incoming ratio is bounded below: `-(δ ρ)/10 ≤ (δ β / ρ) A 0 / B 0`. This is the
`incoming` hypothesis of the `Shear` system with initial scale `δ ρ`. -/
lemma lower : -(δ*ρ)/10 ≤ resc δ β ρ A 0 / B 0 := by
  have z : (0:ℝ) ∈ Icc 0 3 := ⟨le_rfl,by norm_num⟩
  have p := h.pos
  have r := h.rt
  have v := e.pos 0 z
  have s : |h.a 0| ≤ δ^10 := by simpa using h.A _ z
  have q : -δ ≤ h.a 0 :=
    (neg_le_neg (show δ^10 ≤ δ from by simpa using h.cov.weight (by decide : 1 ≤ 10))).trans
      (abs_le.mp s).1
  have g : -3*δ*B 0 ≤ β*A 0 := by
    linarith only [e.incoming,mul_le_mul_of_nonneg_right q v.le]
  rw [le_div_iff₀ v,resc,div_mul_eq_mul_div (δ*β),le_div_iff₀ r]
  linarith only [mul_le_mul_of_nonneg_left g p.le,
    mul_le_mul_of_nonneg_right h.small (by positivity : 0 ≤ δ*B 0),
    mul_le_mul_of_nonneg_right (show 9/10 ≤ ρ^2 by linarith [h.root,h.up])
      (by positivity : 0 ≤ δ*B 0),show 0 ≤ δ*B 0 by positivity]

/-- Let `e : h.Incident β A B` be an incident wave on `h : LocalShear δ L ρ`. If
`0 < t ≤ 10⁻⁹`, `δ = t³`, `0 < b` and `b² = δ/4`, then the rescaled pair
`(resc δ β ρ A, B)` is a `Shear` system with shear size `δ`, initial-layer endpoints `δ ρ`
and `b`, and auxiliary parameter `t`, whose coefficients are `P = δ² (v² + w²)`, the squared
length of the rescaled covector `h.cov`, and `Q β = (β / L) v`: on `[0, 3]`,
`(resc A)' = Q β * B` and `B' = resc A / P`, with `B > 0`, `-(δ ρ)/10 ≤ resc A 0 / B 0`, and
`P`, `Q β` within `δ²/10` and `δ` of the models `x⁴/4 + δ² (1 - x²)` and `1 - x²/2`. This is
the instance of `Shear` (`Proof/Turn.lean`) used in `Proof/IncidentScale.lean`. -/
theorem shear (ht : 0 < t) (ts : t ≤ 1/1000000000)
    (dt : δ=t^3) (hb : 0 < b) (bs : b^2=δ/4) :
    Shear δ (δ*ρ) b t h.cov.P (h.cov.Q β) (resc δ β ρ A) B := by
  have p := h.pos
  have r := h.rt
  have l := h.cov.lp
  refine ⟨ht,ts,dt,mul_pos p r,?_,hb,bs,h.cov.pmain,h.cov.qmain e.near,e.pos,e.lower,?_,?_⟩
  · rw [mul_pow,h.root]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h.up (sq_nonneg δ)]
    · linarith only [mul_le_mul_of_nonneg_left h.cov.lu (sq_nonneg δ)]
  · intro x hx
    apply ((e.angle _ hx).const_mul (δ*β/ρ)).congr_deriv
    rw [Covector.Q,h.first]
    field_simp
    ring_nf
    rw [h.root]
  · intro x hx
    apply (e.growth x hx).congr_deriv
    rw [h.size,resc]
    field_simp

/-- The pressure coefficient of the wave `(A, B)` on the local shear `h` at window time `x`:
`B x * w x - 2 * A x * work x / (v x ^ 2 + w x ^ 2)`, where `k = (v, w)` is the incident
covector and `h.work = k · M k^⊥`, with `M = [[a, b], [c, d]]` the normalized velocity gradient
of `h` and `k^⊥ = (-w, v)`. In the companion this is `B k₂ - 2 g A W / |k|²`, called the
uncut pressure coefficient. Only the data of `h` enter; no `Incident` hypothesis is assumed. -/
def pressure (h : LocalShear δ L ρ) (A B : ℝ → ℝ) (x : ℝ) :=
  B x*h.w x-2*A x*h.work x/(h.v x^2+h.w x^2)

/-- For an incident wave `e : h.Incident β A B` on `h : LocalShear δ L ρ` and every real `x`,
the pressure coefficient in rescaled variables is
`pressure h A B x = B x * vertical x - multiplier β x * δ * resc δ β ρ A x / P x`, where, for
the rescaled covector `h.cov = δ (v, w)`, `vertical = w`, `P = δ² (v² + w²)` and
`multiplier β = 2 ρ · work / β` is the pressure multiplier. The incidence hypothesis is
used only through `|β - L| ≤ δ^10`, which gives `β > 0`. -/
theorem pressure_eq (x : ℝ) :
    pressure h A B x = B x*h.cov.vertical x -
      h.cov.multiplier β x * δ * resc δ β ρ A x / h.cov.P x := by
  have n := h.pos
  have r := h.rt
  have p : 0 < β := by linarith [h.cov.beta_lower e.near]
  rw [pressure,h.second,Covector.multiplier,h.stress,h.size,resc]
  field_simp

end Incident
end LocalShear

end
end BoussinesqWholePlane.Return
