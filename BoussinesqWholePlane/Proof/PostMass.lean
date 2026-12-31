/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Post

/-! # Mass bounds after a return

For post-return data `w : Returned δ L ρ` (see `Proof/Post.lean`) the rescaled covector `(X, Y)`
starts at `(-δ, -L)` with `δ² + L² = 1`, `0 < δ ≤ 1/1000`, and by `Returned.pair_change` stays
within `δ¹⁴` of that point, coordinatewise, on the clock window `[0, 3]`. This module draws the
elementary consequences for its squared length `w.p = X² + Y²` (the "mass" of the file name): it
stays within `6 δ¹⁴` of `1`, hence in `[1/2, 2]`, on the whole window, and `|X| ≤ 2δ` there.

## Main results

* `Returned.small_error`: `|X| ≤ 2δ` on `[0, 3]`.
* `Returned.coord`, `Returned.product`: perturbation bounds for a coordinate and for a product
  of two coordinates that are `δ¹⁴`-close to the negatives of numbers in `[0, 1]`.
* `Returned.mass`: `|p - 1| ≤ 6 δ¹⁴` on `[0, 3]`.
* `Returned.lower`, `Returned.upper`: `1/2 ≤ p ≤ 2` on `[0, 3]`.

`small_error` and `lower` are used in the post-return amplitude estimates of
`Proof/PostAmplitude.lean`, and `coord`, `product`, `mass`, `lower` in the entry estimates of
`Proof/PostEntries.lean`; `upper` is not used by the other `Post*` modules. The module belongs to
the companion subsection "How the returned wave becomes the next shear" (companion page 46).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Returned
variable (w : Returned δ L ρ)

include w

/-- For post-return data `w : Returned δ L ρ`, the first coordinate stays of size `δ` on the
window: `|X x| ≤ 2δ` for every `x ∈ [0, 3]`. (It starts at `X 0 = -δ` and moves by at most
`δ¹⁴ ≤ δ`.) -/
lemma small_error (x : ℝ) (hx : x ∈ Icc 0 3) : |w.X x| ≤ 2*δ := by
  have h := abs_sub_abs_le_abs_sub (w.X x) (-δ)
  rw [sub_neg_eq_add,abs_neg,abs_of_pos w.pos] at h
  have r : δ^14 ≤ δ := by
    simpa using pow_le_pow_of_le_one w.pos.le w.du (by decide : 1 ≤ 14)
  linarith only [h,r,(w.pair_change _ hx).1]

/-- Given post-return data `w : Returned δ L ρ` (used only for `0 < δ ≤ 1/1000`): if
`|x + y| ≤ δ¹⁴` with `0 ≤ y ≤ 1`, then `|x| ≤ 2`. A crude size bound for a coordinate that is
`δ¹⁴`-close to `-y`. -/
lemma coord {x y : ℝ} (a : |x+y| ≤ δ^14) (ny : 0 ≤ y) (hy : y ≤ 1) : |x| ≤ 2 := by
  have h := abs_sub_abs_le_abs_sub x (-y)
  rw [sub_neg_eq_add,abs_neg,abs_of_nonneg ny] at h
  linarith only [h,a,hy,pow_le_pow_left₀ w.pos.le w.small 14]

/-- Given post-return data `w : Returned δ L ρ` (used only for `0 < δ ≤ 1/1000`): if
`|x + a| ≤ δ¹⁴` and `|y + b| ≤ δ¹⁴` with `a, b ∈ [0, 1]`, then `|x y - a b| ≤ 3 δ¹⁴`. That is, the
product of two numbers that are `δ¹⁴`-close to `-a` and `-b` is `3 δ¹⁴`-close to `a b`. -/
lemma product {x y a b : ℝ}
    (hx : |x+a| ≤ δ^14) (hy : |y+b| ≤ δ^14)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |x*y-a*b| ≤ 3*δ^14 := by
  rw [show x*y-a*b = (x+a)*y - a*(y+b) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha]
  have p := w.pos
  linarith only [mul_le_mul hx (w.coord hy hb hb') (abs_nonneg _) (by positivity),
    mul_le_mul ha' hy (abs_nonneg _) zero_le_one]

/-- For post-return data `w : Returned δ L ρ`, the squared length `w.p = X² + Y²` stays within
`6 δ¹⁴` of its initial value `δ² + L² = 1` on the window: `|w.p x - 1| ≤ 6 δ¹⁴` for every
`x ∈ [0, 3]`. -/
lemma mass (x : ℝ) (hx : x ∈ Icc 0 3) : |w.p x-1| ≤ 6*δ^14 := by
  obtain ⟨a,b⟩ := w.pair_change x hx
  have l := w.product a a w.pos.le w.du w.pos.le w.du
  have r := w.product b b w.lp.le w.lu w.lp.le w.lu
  rw [p,←w.circle,add_sub_add_comm]
  simp only [sq]
  exact (abs_add_le _ _).trans ((add_le_add l r).trans_eq (by ring))

/-- For post-return data `w : Returned δ L ρ`, the squared length `w.p = X² + Y²` is at least
`1/2` at every `x ∈ [0, 3]`. -/
lemma lower (x : ℝ) (hx : x ∈ Icc 0 3) : 1/2 ≤ w.p x := by
  linarith only [(abs_le.mp (w.mass x hx)).1,pow_le_pow_left₀ w.pos.le w.small 14]

/-- For post-return data `w : Returned δ L ρ`, the squared length `w.p = X² + Y²` is at most `2`
at every `x ∈ [0, 3]`. -/
lemma upper (x : ℝ) (hx : x ∈ Icc 0 3) : w.p x ≤ 2 := by
  linarith only [(abs_le.mp (w.mass x hx)).2,pow_le_pow_left₀ w.pos.le w.small 14]

end Returned

end
end BoussinesqWholePlane.Return
