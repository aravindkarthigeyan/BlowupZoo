/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.CovectorStability

/-! # Squared length and horizontal component of the covector on the window

Let `k : Covector δ L ρ` be a solution of the rescaled covector system on the window `[0, 3]`
(see `BoussinesqWholePlane.Proof.Covector`; the structure includes `0 < δ ≤ 1/1000`,
`L ≥ 9/10`, `δ² + L² = 1` and the initial values `(X, Y)(0) = (δ, 0)`). The stability estimate
`Covector.stable` says that `(X, Y)` stays within `δ^6` of the model
`(δ (1 - t²/2), -L t²/2)` on `[0, 3]`. This module converts that estimate into the explicit
forms consumed downstream: the squared length `P = X² + Y²` and the normalized horizontal
component `X/δ` (also with the weight `β/L`) are close to explicit polynomials in the window
variable. The bounds `pmain` and `qmain` are exactly the fields `pmain` and `qmain` of the
structure `Shear` (in `Proof/Turn.lean`), and are fed to it in `Proof/Incident.lean`;
`angle_input` is the hypothesis on the horizontal component passed to
`Shear.return_with_angle` in `Proof/IncidentReturn.lean`, and `horizontal_near` is used in
`Proof/Rate.lean`.

## Main definitions

* `Covector.P`: the squared Euclidean length `X² + Y²` of the rescaled covector.
* `Covector.horizontal`, `Covector.vertical`: the components `X/δ`, `Y/δ` of the incident
  covector itself, which equals `(1, 0)` at `t = 0`.
* `Covector.Q`: the weighted horizontal component `(β/L) X/δ`.

## Main results

* `Covector.pmain`: `|P t - (t⁴/4 + δ² (1 - t²))| ≤ δ²/10` on `[0, 3]`.
* `Covector.horizontal_near`, `Covector.angle_input`: `X/δ` is within `δ^5`, hence within
  `1/100`, of `1 - t²/2` on `[0, 3]`.
* `Covector.qmain`: if `|β - L| ≤ δ^10` then `|Q β t - (1 - t²/2)| ≤ δ` on `[0, 3]`.

Companion: section 9.2 "Controlling the covector without exponential loss" (page 37), where
`pmain` is estimate (9.5) and `horizontal_near` is the remark following (9.4); see also the
overview "A local model" (page 6).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Covector
variable (k : Covector δ L ρ)

/-- The squared Euclidean length `P t = X t ^ 2 + Y t ^ 2` of the rescaled covector `(X, Y)`
(that is, `δ²` times the squared length of the covector itself) at window time `t`. -/
def P (t : ℝ) := k.X t^2 + k.Y t^2
/-- The first (horizontal) component `X t / δ` of the incident covector itself (`X` is `δ`
times this component). Its value at `t = 0` is `1`, since `X 0 = δ` and `δ > 0`. -/
def horizontal (t : ℝ) := k.X t / δ
/-- The second (vertical) component `Y t / δ` of the incident covector itself (`Y` is `δ`
times this component). It vanishes at `t = 0`, since `Y 0 = 0`. -/
def vertical (t : ℝ) := k.Y t / δ
/-- The horizontal component weighted by a real parameter `β`: `Q β t = (β / L) * (X t / δ)`.
When `β` is close to `L` this is close to `horizontal`; see `qmain`. -/
def Q (β t : ℝ) := (β/L)*k.horizontal t

include k
/-- For a solution `k` of the covector system and `x ∈ [0, 3]`, the first component satisfies
`|X x| ≤ 12`; this is read off from the bound `|X x| + |Y x| ≤ 12` of `Covector.bounded`. -/
lemma size_X (x : ℝ) (h : x ∈ Icc 0 3) : |k.X x| ≤ 12 :=
  (le_add_of_nonneg_right (abs_nonneg (k.Y x))).trans (k.bounded _ h)

/-- For a solution `k` of the covector system and `x ∈ [0, 3]`, the second component satisfies
`|Y x| ≤ 12`; this is read off from the bound `|X x| + |Y x| ≤ 12` of `Covector.bounded`. -/
lemma size_Y (x : ℝ) (h : x ∈ Icc 0 3) : |k.Y x| ≤ 12 :=
  (le_add_of_nonneg_left (abs_nonneg (k.X x))).trans (k.bounded _ h)

omit k in
/-- For real numbers `x`, `y`, `δ` with `|x| ≤ 12`, `|y| ≤ 5` and `|x - y| ≤ δ^6`, the squares
satisfy `|x² - y²| ≤ 17 δ^6` (factor `x² - y² = (x + y)(x - y)`). No hypothesis on `δ` is
needed. -/
lemma square_near {x y : ℝ} (b : |x| ≤ 12) (a : |y| ≤ 5) (h : |x-y| ≤ δ^6) :
    |x^2-y^2| ≤ 17*δ^6 := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h (abs_nonneg _) (by norm_num)

/-- The squared length of the model covector is an explicit polynomial: for every real `x`,
`(δ (1 - x²/2))² + (-L x²/2)² = x⁴/4 + δ² (1 - x²)`. The only property of `k` used is that
`(δ, L)` is a unit vector, `δ² + L² = 1`. -/
lemma poly (x : ℝ) :
    modelX δ x ^ 2 + modelY L x ^ 2 = x^4/4+δ^2*(1-x^2) := by
  unfold modelX modelY
  linarith only [congrArg (fun a => x^4*a) k.circle]

/-- For a solution `k` of the covector system and `x ∈ [0, 3]`, the squared length
`P x = X x ^ 2 + Y x ^ 2` satisfies `|P x - (x⁴/4 + δ² (1 - x²))| ≤ δ²/10`. It follows from the
`δ^6`-closeness of `(X, Y)` to the model (`Covector.stable`) and `δ ≤ 1/1000`, and supplies the
field `pmain` of `Shear` in the theorem `shear` of `Proof/Incident.lean`. -/
theorem pmain (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.P x - (x^4/4+δ^2*(1-x^2))| ≤ δ^2/10 := by
  obtain ⟨u,v⟩ := k.size_model _ hx
  obtain ⟨a,b⟩ := k.stable _ hx
  rw [P,← k.poly,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (square_near (k.size_X _ hx) (u.trans (by norm_num)) a)
    (square_near (k.size_Y _ hx) v b)).trans
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k.pos.le k.small 4)
    (sq_nonneg δ),sq_nonneg δ]

/-- For a solution `k` of the covector system and `x ∈ [0, 3]`, the horizontal component
`X x / δ` satisfies `|X x / δ - (1 - x²/2)| ≤ δ^5`; this is the first bound of `Covector.stable`
divided by `δ > 0`. -/
lemma horizontal_near (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.horizontal x - (1-x^2/2)| ≤ δ^5 := by
  have z := (k.stable _ hx).1
  rw [horizontal,div_sub' k.pos.ne',abs_div,abs_of_pos k.pos,div_le_iff₀ k.pos]
  unfold modelX at z
  linarith only [z]

/-- For a solution `k` of the covector system and `x ∈ [0, 3]`, the horizontal component
satisfies `|X x / δ - (1 - x²/2)| ≤ 1/100`: the bound `δ^5` of `horizontal_near` weakened using
`δ ≤ 1/1000`. Restricted to `[19/10, 21/10]`, it is the hypothesis of `Shear.return_with_angle`
as applied in the theorem `occurrence` of `Proof/IncidentReturn.lean`. -/
theorem angle_input (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.horizontal x - (1-x^2/2)| ≤ 1/100 :=
  (k.horizontal_near _ hx).trans ((pow_le_pow_left₀ k.pos.le k.small 5).trans (by norm_num))

/-- For a solution `k` of the covector system, a real `β` with `|β - L| ≤ δ^10`, and
`x ∈ [0, 3]`, the weighted horizontal component `Q β x = (β / L) * (X x / δ)` satisfies
`|Q β x - (1 - x²/2)| ≤ δ`.
It supplies the field `qmain` of `Shear` in the theorem `shear` of `Proof/Incident.lean`. -/
theorem qmain {β : ℝ} (h : |β-L| ≤ δ^10) (x : ℝ) (hx : x ∈ Icc 0 3) :
    |k.Q β x - (1-x^2/2)| ≤ δ := by
  have z := pow_le_pow_left₀ hx.1 hx.2 2
  have b : |k.horizontal x| ≤ 5 := by
    have l : |1-x^2/2| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith [sq_nonneg x]⟩
    linarith [k.angle_input _ hx,abs_sub_abs_le_abs_sub (k.horizontal x) (1-x^2/2)]
  apply (abs_sub_le _ (k.horizontal x) _).trans
  have v : |k.Q β x-k.horizontal x| ≤ 6*δ^10 := by
    have p := k.lp
    rw [Q, show β/L*k.horizontal x-k.horizontal x =
      (β-L)*k.horizontal x/L by field_simp,
      abs_div,abs_mul,abs_of_pos p,div_le_iff₀ p]
    linarith only [mul_le_mul h b (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left k.up (by positivity : 0 ≤ δ^10),
      show 0 ≤ δ^10 by positivity]
  have u := mul_le_mul_of_nonneg_right k.small k.pos.le
  linarith only [v,k.horizontal_near _ hx,k.weight (by decide : 2≤5),
    k.weight (by decide : 2≤10),u,k.pos]

end Covector

end
end BoussinesqWholePlane.Return
