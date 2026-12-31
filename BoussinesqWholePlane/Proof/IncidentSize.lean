/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.IncidentScale

/-!
# Radius and gradient bounds for the incident profile

For a `LocalShear δ L ρ` on a return window (window variable `x ∈ [0, 3]`, incident covector
`k = (v, w)` with `k(0) = (1, 0)`) this module introduces the covector length
`radius = |k| = √(v² + w²)` and, for an amplitude `B`, the product `gradient = |k| B`. It records
the size of `δ |k|` along the window: at most `12` on `[0, 3]` (for every local shear) and, for
an incident profile `h.Incident β A B` with `δ ≤ (10⁻⁹)³`, at least `1` on the late part
`[19/10, 3]`, together with `|k| ≤ 2` at the end `x = δ ρ` of the short initial layer. Under the
same hypotheses it shows that the amplitude `B` is nonincreasing on `[x, 3]` whenever
`x ∈ [19/10, 3]` and the angular amplitude `A` is negative on `(x, 3]`. These bounds are the
size and monotonicity inputs of the return theorem `LocalShear.Incident.occurrence` in
`IncidentReturn.lean`, where `|k| B` is the amplitude of the temperature gradient.

## Main definitions

* `LocalShear.Incident.radius`: the Euclidean length `√(v x ² + w x ²)` of the incident covector.
* `LocalShear.Incident.gradient`: the product `radius h x * B x`.

## Main results

* `LocalShear.Incident.square`: `(δ · radius)² = cov.P`.
* `LocalShear.Incident.upper`: `δ · radius ≤ 12` on `[0, 3]`.
* `LocalShear.Incident.start_size`: `radius ≤ 2` at `x = δ ρ`, if `δ ≤ (10⁻⁹)³`.
* `LocalShear.Incident.late_size`: `1 ≤ δ · radius` on `[19/10, 3]`, if `δ ≤ (10⁻⁹)³`.
* `LocalShear.Incident.decreasing`: if `δ ≤ (10⁻⁹)³` and `x ∈ [19/10, 3]`, then `B` is antitone
  on `[x, 3]` when `A < 0` on `(x, 3]`.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace LocalShear.Incident
variable {h : LocalShear δ L ρ} {β : ℝ} {A B : ℝ → ℝ}
variable (e : h.Incident β A B)

/-- The Euclidean length `√(v x ² + w x ²)` of the incident covector `(v, w)` of the local shear
`h` at window time `x` (so `radius h 0 = 1`, since the covector starts at `(1, 0)`). -/
def radius (h : LocalShear δ L ρ) (x : ℝ) := Real.sqrt (h.v x^2+h.w x^2)

/-- The covector length times the amplitude: `gradient h B x = radius h x * B x`, for an arbitrary
function `B : ℝ → ℝ`. In `IncidentReturn.lean` it is applied to the amplitude `B` of an incident
profile, and the gain and later bounds of `Incident.Event` are stated for this product. -/
def gradient (h : LocalShear δ L ρ) (B : ℝ → ℝ) (x : ℝ) := radius h x * B x

/-- For every real `x`, `(δ · radius h x)² = h.cov.P x`, where `P = X² + Y²` is the squared
length of the rescaled covector `(X, Y) = δ (v, w)` of the system `h.cov`. -/
lemma square (h : LocalShear δ L ρ) (x : ℝ) :
    (δ*radius h x)^2=h.cov.P x := by
  rw [mul_pow,radius,Real.sq_sqrt (by positivity),h.size]

/-- The covector length is nonnegative: `0 ≤ radius h x` for every local shear `h` and every
real `x`. -/
lemma nonneg (h : LocalShear δ L ρ) (x : ℝ) : 0 ≤ radius h x :=
  Real.sqrt_nonneg _

/-- For every local shear `h : LocalShear δ L ρ` and every `x ∈ [0, 3]`, the rescaled covector
length satisfies `δ · radius h x ≤ 12`. This follows from the bound `|X x| + |Y x| ≤ 12` of
`Covector.bounded` for `h.cov`; no incident profile is needed. -/
lemma upper (h : LocalShear δ L ρ) (x : ℝ) (hx : x ∈ Icc 0 3) :
    δ * radius h x ≤ 12 := by
  have g := pow_le_pow_left₀ (add_nonneg (abs_nonneg (h.cov.X x)) (abs_nonneg (h.cov.Y x)))
    (h.cov.bounded _ hx) 2
  have u := square h x
  unfold Covector.P at u
  rw [add_sq,sq_abs,sq_abs] at g
  nlinarith only [g,u,mul_nonneg (abs_nonneg (h.cov.X x)) (abs_nonneg (h.cov.Y x))]

include e
/-- Let `e` be an incident profile for the local shear `h` and assume `δ ≤ (10⁻⁹)³`. Then at
the window time `x = δ ρ` (the end of the initial layer of the associated `Shear` system) the
covector length satisfies `radius h (δ ρ) ≤ 2`, because `P ≤ 2 (δ ρ)²` there and `(δ ρ)² ≤ δ²`. -/
lemma start_size (small : δ ≤ (1/1000000000:ℝ)^3) : radius h (δ*ρ) ≤ 2 := by
  have p := h.pos
  have a := (e.to_shear small).toAmplitude
  have i := a.upper _ ⟨a.apos.le,a.width⟩
  have u := (e.to_shear small).start_sq.2
  have l : (δ*radius h (δ*ρ))^2 ≤ (2*δ)^2 := by
    rw [square]
    linarith only [u,i,sq_nonneg δ]
  apply le_of_mul_le_mul_left _ p
  nlinarith only [l,p]

/-- Let `e` be an incident profile for the local shear `h` and assume `δ ≤ (10⁻⁹)³`. Then for
every `x ∈ [19/10, 3]` the rescaled covector length satisfies `1 ≤ δ · radius h x`, by the lower
bound `x⁴/8 + δ²/2 ≤ P x` of `Shear.main_bound` and `(19/10)⁴/8 ≥ 1`. -/
lemma late_size (small : δ ≤ (1/1000000000:ℝ)^3)
    (x : ℝ) (hx : x ∈ Icc (19/10:ℝ) 3) : 1 ≤ δ*radius h x := by
  have p := h.pos
  have q : 0 ≤ δ*radius h x := mul_nonneg p.le (nonneg h x)
  have b := (e.to_shear small).main_bound x ⟨by linarith [hx.1],hx.2⟩
  have y : 1 ≤ (δ*radius h x)^2 := by
    rw [square]
    linarith only [b,sq_nonneg δ,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/10) hx.1 4]
  nlinarith only [q,y]

/-- Let `e : h.Incident β A B` be an incident profile for the local shear `h`, and assume
`δ ≤ (10⁻⁹)³`. If `x ∈ [19/10, 3]` and `A s < 0` for all `s ∈ (x, 3]`, then `B` is antitone
(nonincreasing) on `[x, 3]`: on `[0, 3]` one has `B' = (δ β/ρ) A/P` with `P = h.cov.P > 0` and
`β > 0`, which is `≤ 0` on `(x, 3)`. -/
lemma decreasing (small : δ ≤ (1/1000000000:ℝ)^3)
    (x : ℝ) (hx : x ∈ Icc (19/10:ℝ) 3) (z : ∀ s ∈ Ioc x 3, A s < 0) :
    AntitoneOn B (Icc x 3) := by
  have hβ : 0 < β := by linarith [h.cov.beta_lower e.near]
  have amp := (e.to_shear small).toAmplitude
  have sub : Icc x 3 ⊆ Icc (0:ℝ) 3 := Icc_subset_Icc_left (by linarith [hx.1])
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun s r => (amp.growth s (sub r)).continuousAt.continuousWithinAt)
    (fun s r => (amp.growth s (sub (interior_subset r))).differentiableAt.differentiableWithinAt)
  intro s r
  have d := sub (interior_subset r)
  rw [(amp.growth _ d).deriv, resc]
  rw [interior_Icc] at r
  have p := h.pos
  have b := h.rt
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (z _ ⟨r.1,r.2.le⟩).le) (amp.pp _ d).le
end LocalShear.Incident

end
end BoussinesqWholePlane.Return
