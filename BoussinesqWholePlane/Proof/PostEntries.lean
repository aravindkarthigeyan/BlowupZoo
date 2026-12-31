/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.PostAmplitude

/-! # Perturbations of the entries at a return

For post-return data `w : Returned δ L ρ` (`Proof/Post.lean`: covector `(X, Y)` divided by its
length at the return, starting at `(-δ, -L)` with `δ² + L² = 1`, `ρ² = L`, `0 < δ ≤ 1/1000`;
rescaled scalar pair `(A, B)` with `A 0 = 0`, `B 0 = 1`; clock time `t ∈ [0, 3]`; squared length
`p = X² + Y²`), this module shows that the normalized velocity-gradient entries `A·x·y/p`
(`x, y ∈ {X, Y}`) built from the actual covector are within `δ¹¹` of the values `-(t/ρ)·a·b`
(`a, b ∈ {δ, L}`) obtained by replacing the covector by its return value `-(δ, L)`, `p` by `1`
and `A t` by `-t/ρ`. Up to the sign convention of each entry these values are the entries
`(t/ρ)·(Lδ, L², -δ², -δL)` of the principal shear required by `ShearWindow`
(`Proof/Window.lean`).

It formalizes the first paragraph of the companion subsection "Closing the central estimates
and starting from rest" (`local.tex`, companion page 47), where the normalized principal changes
`A X^⊥ ⊗ X / |X|²` of the velocity gradient and `B X` of the temperature gradient are shown to be
within `δ¹¹` of their targets, and two errors of size `δ¹¹` are absorbed into `δ¹⁰`.

## Main results

* `Returned.entry`: `|A t·x·y/p t + (t/ρ)·a·b| ≤ δ¹¹` for `t ∈ [0, 3]`, when `|x + a| ≤ δ¹⁴`,
  `|y + b| ≤ δ¹⁴` and `a, b ∈ [0, 1]`.
* `Returned.heat`: `|B t·x + a| ≤ δ¹¹` for `t ∈ [0, 3]`, when `|x + a| ≤ δ¹⁴` and `a ∈ [0, 1]`.
* `Returned.perturb`: `|u - v| ≤ δ¹¹` and `|v - c| ≤ δ¹¹` imply `|u - c| ≤ δ¹⁰`.

`entry` and `perturb` supply the four gradient-entry bounds of the shear window constructed in
`Returned.Update.window` (`Proof/PostReturn.lean`). -/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Returned
variable (w : Returned δ L ρ)

include w
/-- Comparison of a gradient entry with its principal-shear value. Let `w : Returned δ L ρ`,
`t ∈ [0, 3]`, and let `x, y` be real numbers with `|x + a| ≤ δ¹⁴` and `|y + b| ≤ δ¹⁴` for some
`a, b ∈ [0, 1]`. Then `|A t · x · y / p t + (t/ρ) · a · b| ≤ δ¹¹`, where `p t = X t² + Y t²`.
The proof combines `|A t + t/ρ| ≤ δ¹²` (`velocity`), `|p t - 1| ≤ 6δ¹⁴` (`mass`), `p t ≥ 1/2`
(`lower`), `ρ ≥ 9/10` and `δ ≤ 1/1000`. In `Returned.Update.window` it is applied with
`x, y ∈ {X t, Y t}` and `a, b ∈ {δ, L}`, the hypotheses coming from `pair_change`. -/
lemma entry {t x y a b : ℝ} (ht : t ∈ Icc 0 3)
    (hx : |x+a| ≤ δ^14) (hy : |y+b| ≤ δ^14)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |w.A t*x*y/w.p t+t/ρ*a*b| ≤ δ^11 := by
  have n := w.pos
  have r := w.rt
  have p : 0 < w.p t := by linarith [w.lower _ ht]
  have l : |t/ρ| ≤ 4 := by
    rw [abs_div,abs_of_pos r,abs_of_nonneg ht.1,div_le_iff₀ r]
    linarith [w.rl,ht.2]
  have i : |x*y| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (w.coord hx ha ha') (w.coord hy hb hb') (abs_nonneg _)
      (by norm_num)).trans_eq (by norm_num)
  have g : |x*y-a*b*w.p t| ≤ 9*δ^14 := by
    have g' : |a*b| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg ha hb)]
      exact (mul_le_mul ha' hb' hb zero_le_one).trans_eq (by norm_num)
    have u := abs_sub_le (x*y) (a*b) (a*b*w.p t)
    rw [show a*b-a*b*w.p t= -(a*b*(w.p t-1)) by ring,abs_neg,
      abs_mul (a*b)] at u
    linarith only [u,w.product hx hy ha ha' hb hb',
      mul_le_mul g' (w.mass t ht) (abs_nonneg _) zero_le_one]
  have k : w.A t*x*y/w.p t+t/ρ*a*b =
      ((w.A t+t/ρ)*(x*y) - t/ρ*(x*y-a*b*w.p t))/w.p t := by field_simp; ring
  rw [k,abs_div,abs_of_pos p,div_le_iff₀ p]
  apply (abs_sub _ _).trans
  rw [abs_mul (w.A t+_),abs_mul (t/ρ)]
  have j : δ^14 ≤ δ^12 := pow_le_pow_of_le_one n.le w.du (by decide)
  linarith only [mul_le_mul (w.velocity _ ht) i (abs_nonneg _) (by positivity),
    mul_le_mul l g (abs_nonneg _) (by norm_num), j,
    mul_le_mul_of_nonneg_left (w.lower _ ht) (by positivity : 0 ≤ δ^11),
    mul_le_mul_of_nonneg_right w.small (by positivity : 0 ≤ δ^11),
    show 0 ≤ δ^11 by positivity]

/-- Closeness of `B t · x` to `-a`: let `w : Returned δ L ρ`, `t ∈ [0, 3]`, and let `x` satisfy
`|x + a| ≤ δ¹⁴` for some `a ∈ [0, 1]`. Then `|B t · x + a| ≤ δ¹¹`; the proof uses
`|B t - 1| ≤ δ¹⁴` (`amplitude`), `|x| ≤ 2` (`coord`) and `δ ≤ 1/1000`. With `x ∈ {X t, Y t}` and
`a ∈ {δ, L}` this is the companion's bound on the normalized temperature change `B X` against
its target `-(δ, L)`. -/
lemma heat {t x a : ℝ} (ht : t ∈ Icc 0 3) (hx : |x+a| ≤ δ^14)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |w.B t*x+a| ≤ δ^11 := by
  have n := w.pos
  rw [show w.B t*x+a=(w.B t-1)*x+(x+a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  linarith only [hx,mul_le_mul (w.amplitude _ ht).1 (w.coord hx ha ha')
    (abs_nonneg _) (by positivity),mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ n.le w.small 3) (by positivity : 0 ≤ δ^11),
    show 0 ≤ δ^11 by positivity]

/-- Absorption of two `δ¹¹` errors: for `w : Returned δ L ρ` (only `0 < δ ≤ 1/1000` is used)
and real `u, v, c`, if `|u - v| ≤ δ¹¹` and `|v - c| ≤ δ¹¹` then `|u - c| ≤ δ¹⁰`. -/
lemma perturb {u v c : ℝ} (h : |u-v| ≤ δ^11) (g : |v-c| ≤ δ^11) :
    |u-c| ≤ δ^10 := by
  linarith only [abs_sub_le u v c,h,g,mul_le_mul_of_nonneg_right w.small
    (by positivity : 0 ≤ δ^10),show 0 ≤ δ^10 by positivity]

end Returned

end
end BoussinesqWholePlane.Return
