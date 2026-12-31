/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.CovectorRotation

/-!
# Stability of the two covector components

For a `Covector δ L ρ` system (the linear ODE on the window `[0, 3]` satisfied by the rescaled
incident covector `(X, Y) = δ k` in a nearly nilpotent accelerating shear, see `Covector`), this
module compares `(X, Y)` with the explicit solution of the exactly nilpotent model,
`(δ (1 - t²/2), -L t²/2)`, and shows that the two stay within `δ^6` of each other on the whole
window. The argument is a bootstrap on the maximum `M` of the size `|X| + |Y|` over `[0, 3]`: the
component rates of `CovectorRotation` give a deviation of at most `150 δ^8 M` from the model, the
model has size at most `6`, and `δ ≤ 1/1000` then forces `M ≤ 12`. No Gronwall inequality is
used, so there is no exponential loss in the length of the window.

## Main definitions

* `Covector.modelX`, `Covector.modelY`: the model components `δ (1 - t²/2)` and `-L t²/2`.

## Main results

* `Covector.linearized`: if `|X| + |Y| ≤ M` on `[0, 3]` then `(X, Y)` is within `150 δ^8 M` of
  the model, componentwise, on `[0, 3]`.
* `Covector.bounded`: `|X| + |Y| ≤ 12` on `[0, 3]`.
* `Covector.stable`: `|X - modelX|, |Y - modelY| ≤ δ^6` on `[0, 3]`.

This formalizes part of the subsection "Controlling the covector without exponential loss" of
the companion (page 37).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Covector
variable (k : Covector δ L ρ)

/-- First component `δ (1 - t²/2)` of the model covector: the solution of `X' = -t δ`,
`X 0 = δ`, which is the first equation of the `Covector` system with the remainder dropped and
the cross product `-L X + δ Y` frozen at its initial value `-L δ`. -/
def modelX (δ t : ℝ) := δ*(1-t^2/2)
/-- Second component `-L t²/2` of the model covector: the solution of `Y' = -t L`, `Y 0 = 0`,
which is the second equation of the `Covector` system with the remainder dropped and the cross
product `-L X + δ Y` frozen at its initial value `-L δ`. -/
def modelY (L t : ℝ) := -L*t^2/2

/-- For real `u`, `r`, `t`, the function `x ↦ u - r x²/2` has derivative `-(t r)` at `t`. With
`(u, r) = (δ, δ)` and `(0, L)` this differentiates `modelX δ` and `modelY L`. -/
lemma model_d (u r t : ℝ) : HasDerivAt (fun x => u-r*x^2/2) (-(t*r)) t := by
  convert (hasDerivAt_const t u).sub ((((hasDerivAt_id' t).pow 2).const_mul r).div_const 2)
    using 1
  simp only [Nat.cast_ofNat]
  ring

include k
/-- Conditional comparison with the model. For a `Covector δ L ρ` system, if `M ≥ 0` bounds
the size `|X t| + |Y t|` for all `t ∈ [0, 3]`, then for every `x ∈ [0, 3]`
`|X x - δ (1 - x²/2)| ≤ 150 δ^8 M` and `|Y x + L x²/2| ≤ 150 δ^8 M`. This integrates the
derivative bound `50 δ^8 M` of `component_rate` over the window of length `3`. -/
lemma linearized {M : ℝ} (pos : 0 ≤ M) (b : ∀ t ∈ Icc 0 3, k.size t ≤ M)
    (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.X x-modelX δ x| ≤ 150*δ^8*M ∧ |k.Y x-modelY L x| ≤ 150*δ^8*M := by
  have p := k.pos
  rw [show 150*δ^8*M=3*(50*δ^8*M) by ring]
  constructor
  · have h := window_variation (C:=50*δ^8*M) (by positivity)
      (fun s hs => (k.dx s hs).sub (model_d δ δ s))
      (by simp [k.start])
      (fun t ht => by
        rw [sub_neg_eq_add]
        exact k.component_rate pos b t δ _ ht p.le k.du (k.err₁ _ ht)) x hx
    simpa only [Pi.sub_apply,show modelX δ x = δ-δ*x^2/2 by unfold modelX; ring] using h
  · have h := window_variation (C:=50*δ^8*M) (by positivity)
      (fun s hs => (k.dy s hs).sub (model_d 0 L s))
      (by simp [k.zero])
      (fun t ht => by
        rw [sub_neg_eq_add]
        exact k.component_rate pos b t L _ ht k.lp.le k.lu (k.err₂ _ ht)) x hx
    simpa only [Pi.sub_apply,show modelY L x = 0-L*x^2/2 by unfold modelY; ring] using h

/-- For a `Covector δ L ρ` system (so `0 < δ ≤ 1/1000` and `0 < L ≤ 1`) and `x ∈ [0, 3]`, the
model components satisfy `|δ (1 - x²/2)| ≤ 1` and `|L x²/2| ≤ 5`. -/
lemma size_model (x : ℝ) (hx : x ∈ Icc 0 3) :
    |modelX δ x| ≤ 1 ∧ |modelY L x| ≤ 5 := by
  have z := pow_le_pow_left₀ hx.1 hx.2 2
  have y := sq_nonneg x
  have u := k.pos
  have l := k.lp
  have q := k.small
  have b := k.lu
  unfold modelX modelY
  constructor
  · rw [abs_mul,abs_of_pos u]
    have j : |1-x^2/2| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul q j (abs_nonneg _) (by norm_num)]
  · rw [abs_div,abs_mul,abs_neg,abs_of_pos l,abs_of_nonneg y,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul b z y (by norm_num)]

/-- A priori bound without exponential loss: for a `Covector δ L ρ` system, the size
`|X x| + |Y x|` is at most `12` for every `x ∈ [0, 3]`. Proved by evaluating `linearized` and
`size_model` at a point where the size attains its maximum `M` over `[0, 3]`, which gives
`M ≤ 6 + 300 δ^8 M` and hence `M ≤ 12` since `δ ≤ 1/1000`. -/
theorem bounded (x : ℝ) (hx : x ∈ Icc 0 3) : k.size x ≤ 12 := by
  obtain ⟨M,p,b,t,ht,r⟩ := k.maximal
  apply (b _ hx).trans
  obtain ⟨l,g⟩ := k.linearized p b t ht
  obtain ⟨u,v⟩ := k.size_model t ht
  have i := pow_le_pow_left₀ k.pos.le k.small 8
  have z : δ^8*M ≤ M/600 := by
    have h : δ^8 ≤ 1/600 := i.trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h p]
  unfold size at r
  linarith only [r,z,l,g,u,v,abs_sub_abs_le_abs_sub (k.X t) (modelX δ t),
    abs_sub_abs_le_abs_sub (k.Y t) (modelY L t)]

/-- Stability of the covector: for a `Covector δ L ρ` system and every `x ∈ [0, 3]`, the
rescaled covector is within `δ^6` of the model in each component,
`|X x - δ (1 - x²/2)| ≤ δ^6` and `|Y x + L x²/2| ≤ δ^6`. This is `linearized` with the bound
`M = 12` of `bounded`, using `1800 δ^8 ≤ δ^6`; it is the input for the estimates of
`CovectorMain` and `CovectorSign`. -/
theorem stable (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.X x-modelX δ x| ≤ δ^6 ∧ |k.Y x-modelY L x| ≤ δ^6 := by
  have e := k.linearized (by norm_num) k.bounded x hx
  have z : 150*δ^8*12 ≤ δ^6 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.pos.le k.small 2)
      (by positivity : 0 ≤ δ^6),show 0 ≤ δ^6 by positivity]
  exact ⟨e.1.trans z,e.2.trans z⟩

end Covector

end
end BoussinesqWholePlane.Return
