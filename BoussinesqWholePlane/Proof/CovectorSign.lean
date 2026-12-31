/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.CovectorMain

/-!
# Stress error and the sign of the pressure term

For a covector system `k : Covector δ L ρ` (the rescaled incident covector `(X, Y) = δ k` in a
nearly nilpotent shear on the window `ξ ∈ [0, 3]`, see `Covector`), this module bounds the
normalized stress `δ² W = (ξ/ρ) J² + (E Y - F X)`, where `J = -L X + δ Y` is `Covector.rot`, and
deduces that the multiplier `𝔪 = 2 ρ W / β` of the pressure coefficient lies in `[0, 32]` on the
late interval `δ ρ ≤ ξ ≤ 3`, for every `β` with `|β - L| ≤ δ^10`. It also records that the
vertical covector component `Y/δ` is negative there. These two facts are the inputs with which
`Incident.late_pressure` shows that the pressure coefficient, rewritten by `Incident.pressure_eq`
as `B · (Y/δ) - 𝔪 δ U / P`, is nonpositive on the late interval.

## Main definitions

* `Covector.cross`: the remainder contribution `E Y - F X` to the stress.
* `Covector.stress`: `(ξ/ρ) J² + (E Y - F X)`, which equals `δ² W`.
* `Covector.multiplier`: `𝔪 = 2 ρ · stress / (β δ²)`.

## Main results

* `Covector.vertical_sign`: `Y/δ < 0` on `[δ ρ, 3]`, and `Y/δ ≤ -1` for `ξ ≥ 19/10`.
* `Covector.axial`: `δ²/2 ≤ J² ≤ 2 δ²` on `[0, 3]`.
* `Covector.stress_error`: `|ρ (E Y - F X)| ≤ δ³/10` on `[0, 3]`.
* `Covector.sign`: `0 ≤ 𝔪 ≤ 32` on `[δ ρ, 3]`.

This formalizes the end of the subsection "Controlling the covector without exponential loss"
(page 37) and the multiplier bound of the subsection "The pressure sign through the entire late
interval" (page 40) of the companion.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Covector
variable (k : Covector δ L ρ)

/-- The remainder contribution `E x * Y x - F x * X x` to the stress: the pairing of the
remainder vector `(E, F)` with the rotated covector `(Y, -X)`. -/
def cross (x : ℝ) := k.E x*k.Y x - k.F x*k.X x
/-- The normalized stress `(x/ρ) J(x)² + (E x * Y x - F x * X x)` of the covector system at the
window variable `x`, where `J = -L X + δ Y` is `Covector.rot`. In the companion this is `δ² W`,
where `W = k · M k^⊥` is the quadratic form of the normalized velocity gradient `M` on the
unrescaled covector `k`; for the system built from actual shear data this identity is
`LocalShear.stress`. -/
def stress (x : ℝ) := x/ρ * (k.rot x)^2 + k.cross x
/-- The pressure multiplier `𝔪(β, x) = 2 ρ · stress(x) / (β δ²)`, that is `2 ρ W / β` in the
notation of the companion (by `stress`); `β` is a free real parameter, taken within `δ^10` of
`L` in `sign`. No hypothesis `β ≠ 0` is built in: division is Lean's total division. -/
def multiplier (β x : ℝ) := 2*ρ*k.stress x/(β*δ^2)

include k

/-- For a `Covector δ L ρ` system (so `0 < δ ≤ 1/1000` and `L ≥ 9/10`), every `β` with
`|β - L| ≤ δ^10` satisfies `β ≥ 4/5`. -/
theorem beta_lower {β : ℝ} (h : |β-L| ≤ δ^10) : 4/5 ≤ β := by
  have u := pow_le_pow_left₀ k.pos.le k.small 10
  linarith only [(abs_le.mp h).1,k.up,u]

/-- Sign of the vertical covector component on the late interval: for a `Covector δ L ρ` system
and `x ∈ [δ ρ, 3]`, the component `Y x / δ` is negative, and it is at most `-1` as soon as
`x ≥ 19/10`. This follows from the approximation of `Y` by the model `-L x²/2`
(`Covector.stable`). -/
theorem vertical_sign (x : ℝ) (hx : x ∈ Icc (δ*ρ) 3) :
    k.vertical x < 0 ∧ (19/10 ≤ x → k.vertical x ≤ -1) := by
  have a := mul_pos k.pos k.rt
  have h : x ∈ Icc (0:ℝ) 3 := ⟨a.le.trans hx.1,hx.2⟩
  have b := (abs_le.mp (k.stable _ h).2).2
  unfold modelY at b
  have z := mul_le_mul_of_nonneg_right k.up (sq_nonneg x)
  have t := mul_le_mul_of_nonneg_left k.rl k.pos.le
  have s := pow_le_pow_left₀ (mul_nonneg k.pos.le (by norm_num : (0:ℝ) ≤ 9/10))
    (t.trans hx.1) 2
  rw [vertical,div_lt_iff₀ k.pos]
  constructor
  · linarith only [z,b,s,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.pos.le k.small 4)
      (sq_nonneg δ),sq_pos_of_pos k.pos]
  intro y
  rw [div_le_iff₀ k.pos]
  linarith only [b,z,k.small,pow_le_pow_left₀ k.pos.le k.small 6,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19/10) y 2]

/-- Two-sided bound for the cross product `J = -L X + δ Y` of a `Covector δ L ρ` system: for
`x ∈ [0, 3]`, `δ²/2 ≤ J(x)² ≤ 2 δ²`. It holds because `J` stays within `δ/10` of its initial
value `-L δ`. -/
lemma axial (x : ℝ) (hx : x ∈ Icc 0 3) :
    δ^2/2 ≤ k.rot x^2 ∧ k.rot x^2 ≤ 2*δ^2 := by
  have z : |k.rot x+L*δ| ≤ δ/10 := by
    apply (k.direction (by norm_num) k.bounded x hx).trans
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.pos.le k.small 8)
      k.pos.le,k.pos]
  obtain ⟨p,q⟩ := abs_le.mp z
  have hi : -k.rot x ≤ 11/10*δ := by
    linarith only [p,mul_le_mul_of_nonneg_right k.lu k.pos.le]
  have lo : 4/5*δ ≤ -k.rot x := by
    linarith only [q,mul_le_mul_of_nonneg_right k.up k.pos.le]
  have h := mul_nonneg (by norm_num : (0:ℝ) ≤ 4/5) k.pos.le
  constructor
  · linarith only [pow_le_pow_left₀ h lo 2,sq_nonneg δ]
  linarith only [pow_le_pow_left₀ (h.trans lo) hi 2,sq_nonneg δ]

/-- The remainder part of the stress is negligible: for a `Covector δ L ρ` system and
`x ∈ [0, 3]`, `|ρ (E x * Y x - F x * X x)| ≤ δ³/10`. It uses the remainder bounds
`|E|, |F| ≤ δ^10 (|X| + |Y|)` and the bound on the size `|X| + |Y|` from `Covector.bounded`. -/
lemma stress_error (x : ℝ) (h : x ∈ Icc 0 3) : |ρ*k.cross x| ≤ δ^3/10 := by
  have s : 0 ≤ k.size x := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have u : |k.cross x| ≤ δ^10*k.size x^2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have i := mul_le_mul_of_nonneg_right (k.err₁ _ h) (abs_nonneg (k.Y x))
    have j := mul_le_mul_of_nonneg_right (k.err₂ _ h) (abs_nonneg (k.X x))
    unfold size
    linarith only [i,j]
  have p := k.pos
  rw [abs_mul,abs_of_pos k.rt]
  apply (mul_le_mul k.ru u (abs_nonneg _) zero_le_one).trans
  have g := pow_le_pow_left₀ s (k.bounded _ h) 2
  linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ δ^10),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le k.small 7) (by positivity : 0 ≤ δ^3),
    show 0 ≤ δ^3 by positivity]

/-- Sign and size of the pressure multiplier on the late interval: for a `Covector δ L ρ`
system, `β` with `|β - L| ≤ δ^10`, and `x ∈ [δ ρ, 3]`, one has `0 ≤ 𝔪(β, x) ≤ 32`, where
`𝔪 = 2 ρ · stress / (β δ²)` is `Covector.multiplier`. Together with `vertical_sign` this is the
input of `Incident.late_pressure`, which proves that the pressure coefficient rewritten by
`Incident.pressure_eq` is nonpositive on `[δ ρ, 3]`. -/
theorem sign {β : ℝ} (u : |β-L| ≤ δ^10)
    (x : ℝ) (hx : x ∈ Icc (δ*ρ) 3) : 0 ≤ k.multiplier β x ∧ k.multiplier β x ≤ 32 := by
  have a := mul_pos k.pos k.rt
  have h : x ∈ Icc (0:ℝ) 3 := ⟨a.le.trans hx.1,hx.2⟩
  have b := k.beta_lower u
  have p : 0 < β := by linarith
  have q := k.pos
  have r := k.rt
  have e : 2*ρ*k.stress x = 2*(x*k.rot x^2 + ρ*k.cross x) := by
    unfold stress
    field_simp
  obtain ⟨l,v⟩ := abs_le.mp (k.stress_error _ h)
  obtain ⟨d,g⟩ := k.axial _ h
  rw [multiplier,e,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · have z := mul_le_mul_of_nonneg_left k.rl q.le
    linarith only [mul_le_mul (z.trans hx.1) d (by positivity) h.1,l,
      show 0 ≤ δ^3 by positivity]
  linarith only [mul_le_mul h.2 g (sq_nonneg _) (by norm_num),v,
    mul_le_mul_of_nonneg_right b (sq_nonneg δ),mul_le_mul_of_nonneg_right k.small (sq_nonneg δ),
    sq_nonneg δ]

end Covector

end
end BoussinesqWholePlane.Return
