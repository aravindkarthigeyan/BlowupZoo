/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Covector

/-!
# The angle and component rates of the covector

For a `Covector δ L ρ` system (the ODE on the window `[0, 3]` for the rescaled incident covector
`(X, Y)` in a nearly nilpotent shear of unit direction `(δ, L)`, see `Covector`), this module
shows that the cross product `J = -L X + δ Y` stays within `O(δ^9 M)` of its initial value
`-L δ`, where `M` is any bound for the size `|X| + |Y|` on the window, and deduces that the two
components move at almost the unperturbed rates: `X' ≈ -ξ δ` and `Y' ≈ -ξ L` up to `50 δ^8 M`.

## Main results

* `Covector.small_force`: a remainder of size `δ^10 M` divided by `δ ρ` is at most `2 δ^9 M`.
* `Covector.direction`: `|J x + L δ| ≤ 12 δ^9 M` on `[0, 3]`.
* `Covector.component_rate`: `|x r J x/(δ L) + e/(δ ρ) + x r| ≤ 50 δ^8 M` for `0 ≤ r ≤ 1`, which
  for `(r, e) = (δ, E x)` and `(L, F x)` bounds `X' + x δ` and `Y' + x L`.

These are steps of the subsection "Controlling the covector without exponential loss" of the
companion (page 37); they are used in `CovectorStability` and `CovectorSign`.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Covector
variable (k : Covector δ L ρ)

variable {M : ℝ}
include k

/-- For a `Covector δ L ρ` system and `M ≥ 0`: if `|e| ≤ δ^10 M` then `|e/(δ ρ)| ≤ 2 δ^9 M`
(using `δ > 0` and `ρ ≥ 9/10`). This converts the remainder bounds on `E`, `F` into bounds on
the forcing terms `E/(δ ρ)`, `F/(δ ρ)` of the system. -/
lemma small_force {e : ℝ} (pos : 0 ≤ M) (b : |e| ≤ δ^10*M) :
    |e/(δ*ρ)| ≤ 2*δ^9*M := by
  have p := k.pos
  have h := k.rt
  rw [abs_div,abs_of_pos (by positivity : 0 < δ*ρ),div_le_iff₀ (by positivity)]
  linarith only [b,mul_le_mul_of_nonneg_left k.rl (by positivity : 0 ≤ δ^10*M),
    show 0 ≤ δ^10*M by positivity]

/-- For a `Covector δ L ρ` system whose size `|X t| + |Y t|` is at most `M ≥ 0` for all
`t ∈ [0, 3]`, the cross product `J = -L X + δ Y` (`Covector.rot`) stays close to its initial
value `J 0 = -L δ`: `|J x + L δ| ≤ 12 δ^9 M` for every `x ∈ [0, 3]`. The proof integrates
`J' = (-L E + δ F)/(δ ρ)`, in which the shear term has cancelled. -/
lemma direction (pos : 0 ≤ M) (b : ∀ t ∈ Icc 0 3, k.size t ≤ M)
    (x : ℝ) (hx : x ∈ Icc 0 3) : |k.rot x+L*δ| ≤ 12*δ^9*M := by
  have p := k.pos
  rw [show 12*δ^9*M=3*(4*δ^9*M) by ring]
  apply window_variation (by positivity) k.rot_deriv _ _ x hx
  · rw [rot,k.start,k.zero]
    ring
  · intro s hs
    have q := mul_le_mul_of_nonneg_left (b s hs) (by positivity : 0 ≤ δ^10)
    have e := k.small_force pos ((k.err₁ s hs).trans q)
    have f := k.small_force pos ((k.err₂ s hs).trans q)
    rw [add_div,mul_div_assoc,mul_div_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos k.lp,abs_of_pos k.pos]
    have g := mul_le_mul k.lu e (abs_nonneg _) zero_le_one
    have h := mul_le_mul k.du f (abs_nonneg _) zero_le_one
    linarith only [g,h]

/-- For a `Covector δ L ρ` system whose size `|X t| + |Y t|` is at most `M ≥ 0` for all
`t ∈ [0, 3]`: if `x ∈ [0, 3]`, `0 ≤ r ≤ 1` and `|e| ≤ δ^10 (|X x| + |Y x|)`, then
`|x r J x/(δ L) + e/(δ ρ) + x r| ≤ 50 δ^8 M`, where `J = -L X + δ Y`. With `(r, e) = (δ, E x)`
this says `|X' x + x δ| ≤ 50 δ^8 M`, and with `(r, e) = (L, F x)` it says
`|Y' x + x L| ≤ 50 δ^8 M`: each component moves at the rate of the exact nilpotent shear up to
a small error. -/
lemma component_rate (pos : 0 ≤ M) (b : ∀ t ∈ Icc 0 3, k.size t ≤ M)
    (x r e : ℝ) (hx : x ∈ Icc 0 3) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (err : |e| ≤ δ^10*k.size x) :
    |x*r*k.rot x/(δ*L)+e/(δ*ρ)+x*r| ≤ 50*δ^8*M := by
  have p := k.pos
  have pl := k.lp
  have z := k.small_force pos
    (err.trans (mul_le_mul_of_nonneg_left (b _ hx) (by positivity)))
  have g : |x*r*(k.rot x+L*δ)/(δ*L)| ≤ 40*δ^8*M := by
    rw [abs_div,abs_of_pos (by positivity : 0 < δ*L),div_le_iff₀ (by positivity),
      abs_mul,abs_mul,abs_of_nonneg hx.1,abs_of_nonneg r0]
    have h := mul_le_mul (mul_le_mul hx.2 r1 r0 (by norm_num))
      (k.direction pos b x hx) (abs_nonneg _) (by norm_num)
    linarith only [h,mul_le_mul_of_nonneg_left k.up (by positivity : 0 ≤ δ^9*M)]
  rw [show x*r*k.rot x/(δ*L)+e/(δ*ρ)+x*r =
      x*r*(k.rot x+L*δ)/(δ*L)+e/(δ*ρ) by field_simp; ring]
  apply (abs_add_le _ _).trans
  linarith only [g,z,mul_le_mul_of_nonneg_right (k.weight (by decide : 8 ≤ 9)) pos,
    show 0 ≤ δ^8*M by positivity]

end Covector

end
end BoussinesqWholePlane.Return
