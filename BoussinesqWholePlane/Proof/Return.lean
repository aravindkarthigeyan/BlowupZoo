/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Barriers

/-!
# Existence and uniqueness of the descending return

In a `Window a t P Q R` (see `Proof/Riccati.lean`) the logarithmic flux `R` solves the Riccati
equation `R' = Q - R² / P` on `[a, 3]`, with `P` close to `x⁴ / 4` and `Q` close to `1 - x² / 2`.
This module shows that on `[1, 3]` the flux stays within the polynomial barrier `100 t x¹⁰` of the
limiting cubic `model x = x² (2 - x) / 4`, and deduces that `R` has exactly one zero in `[a, 3]`:
it lies strictly between `19/10` and `21/10`, near the zero `x = 2` of the cubic, and `R` crosses
it from positive to negative with negative derivative.

## Main definitions

* `barrier`: the comparison function `100 t x¹⁰`.

## Main results

* `Window.tail_bound`: `|R x - model x| ≤ 100 t x¹⁰` on `[1, 3]`.
* `Window.before`, `Window.after`, `Window.falling`: sign of `R` on `[a, 19/10]` and on
  `[21/10, 3]`, and sign of `R'` on `[19/10, 3]`.
* `Window.unique_return`: the unique, simple, descending zero of `R`.

This formalizes the companion subsection "The ratio follows a cubic until the return"
(page 39 of the companion PDF).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- The barrier `100 * t * x ^ 10`, as a function of the small scale `t` and the position `x`,
that bounds the distance `|R x - model x|` between the flux and the limiting cubic on `[1, 3]`
(`Window.tail_bound`). -/
def barrier (t x : ℝ) := 100*t*x^10

namespace Window
variable {a t : ℝ} {P Q R : ℝ → ℝ} (w : Window a t P Q R)
include w

/-- In a `Window a t P Q R` the barrier is uniformly small on `[1, 3]`: `100 t x¹⁰ ≤ 1/100` for
`1 ≤ x ≤ 3`. Only `0 < t ≤ 10⁻⁹` is used. -/
theorem barrier_small (x : ℝ) (hx : x ∈ Icc (1:ℝ) 3) : barrier t x ≤ 1/100 := by
  have u := pow_le_pow_left₀ (show 0 ≤ x by linarith [hx.1]) hx.2 10
  unfold barrier
  linarith [mul_le_mul_of_nonneg_left u w.tpos.le,w.small]

/-- In a `Window a t P Q R` the flux follows the limiting cubic up to the barrier on `[1, 3]`:
`|R x - model x| ≤ 100 t x¹⁰` for `1 ≤ x ≤ 3`, where `model x = x² (2 - x) / 4`. The proof applies
the two-sided barrier lemma `two_sided` to `R - model`, starting from the bound `24 t` at `x = 1`
(`Window.at_one`) and using `|defect P Q| ≤ t` on `[t, 3]` together with the lower bound
`loss P R x ≥ -8 / x` at any contact point `|R x - model x| = 100 t x¹⁰`. -/
theorem tail_bound (x : ℝ) (hx : x ∈ Icc (1:ℝ) 3) :
    |R x-model x| ≤ barrier t x := by
  have sub : Icc (1:ℝ) 3 ⊆ Icc a 3 := Icc_subset_Icc_left (w.order.trans w.unit)
  have tp := w.tpos
  refine two_sided (f:=fun y => R y-model y) (g:=defect P Q) (d:=loss P R)
    (B:=barrier t) (V:=fun y => 1000*t*y^9)
    (fun y hy => w.residual y (sub hy)) ?_ ?_ ?_ ?_ x hx
  · unfold barrier
    nlinarith [w.at_one]
  · intro y
    apply (((hasDerivAt_id' y).fun_pow 10).const_mul (100*t)).congr_deriv
    norm_num; ring
  · intro y hy e
    have hh := sub hy
    have yp : 0 < y := by linarith [hy.1]
    have y2 : 1 ≤ y^2 := one_le_pow₀ hy.1
    have lower : -(y^2) ≤ R y + model y := by
      have r := (abs_le.mp e.le).1
      have s := w.barrier_small y hy
      unfold model at *
      linarith [mul_nonneg (sub_nonneg.mpr hy.2) (sq_nonneg y)]
    have aux : -8/y ≤ loss P R y := by
      unfold loss
      rw [div_le_div_iff₀ yp (w.pp y hh)]
      linarith [w.main y hh,mul_le_mul_of_nonneg_right lower yp.le,
        mul_nonneg (show 0 ≤ y^3 by positivity) (sub_nonneg.mpr hy.1)]
    have small := w.away y ⟨w.unit.trans hy.1,hy.2⟩
    have p : 0 ≤ barrier t y := by unfold barrier; positivity
    have lg := mul_le_mul_of_nonneg_right aux p
    rw [show -8/y * barrier t y = -800*t*y^9 by unfold barrier; field_simp; ring] at lg
    have q : 1 ≤ y^9 := one_le_pow₀ hy.1
    linarith [mul_le_mul_of_nonneg_left q tp.le]
  · intro y _
    unfold barrier
    positivity

/-- In a `Window a t P Q R` the flux is positive up to `19/10`: `0 < R x` for `a ≤ x ≤ 19/10`. -/
theorem before (x : ℝ) (hx : x ∈ Icc a (19/10)) : 0 < R x := by
  rcases le_total x 1 with l|l
  · exact w.pos_early x ⟨hx.1,l⟩
  have h : x ∈ Icc (1:ℝ) 3 := ⟨l,by linarith [hx.2]⟩
  have m : 1/40 ≤ model x := by
    unfold model
    linarith [mul_le_mul (one_le_pow₀ (n:=2) l) (show 1/10 ≤ 2-x by linarith [hx.2])
      (by norm_num) (sq_nonneg x)]
  linarith [(abs_le.mp ((w.tail_bound x h).trans (w.barrier_small x h))).1]

/-- In a `Window a t P Q R` the flux is negative from `21/10` on: `R x < 0` for
`21/10 ≤ x ≤ 3`. -/
theorem after (x : ℝ) (hx : x ∈ Icc (21/10:ℝ) 3) : R x < 0 := by
  have h : x ∈ Icc (1:ℝ) 3 := ⟨by linarith [hx.1],hx.2⟩
  have m : model x ≤ -1/40 := by
    unfold model
    linarith [mul_le_mul (one_le_pow₀ (n:=2) h.1) (show 1/10 ≤ x-2 by linarith [hx.1])
      (by norm_num) (sq_nonneg x)]
  linarith [(abs_le.mp ((w.tail_bound x h).trans (w.barrier_small x h))).2]

/-- In a `Window a t P Q R` the flux is strictly decreasing near and after the return:
`deriv R x < 0` for `19/10 ≤ x ≤ 3`. This uses only the Riccati equation `R' = Q - R² / P`,
`P > 0` and the fact that `Q` is within `t²` of `1 - x² / 2`, which is negative there. -/
theorem falling (x : ℝ) (hx : x ∈ Icc (19/10:ℝ) 3) : deriv R x < 0 := by
  have h : x ∈ Icc a 3 := ⟨by linarith [hx.1,w.order,w.unit],hx.2⟩
  rw [(w.ode x h).deriv]
  nlinarith [(abs_le.mp (w.qerr x h)).2,w.tet,w.unit,hx.1,
    div_nonneg (sq_nonneg (R x)) (w.pp x h).le]

/-- In a `Window a t P Q R` the perturbed flux `R` has exactly one zero in the full window
`[a, 3]`: there is `x` with `19/10 < x < 21/10`, `R x = 0` and `deriv R x < 0` (the zero is
simple and descending), such that `R > 0` on `[a, x)` and `R < 0` on `(x, 3]`.
`Amplitude.gain_and_return` (`Proof/Gain.lean`) transfers it from the ratio `R = A / B` to `A`. -/
theorem unique_return :
    ∃ x ∈ Ioo (19/10:ℝ) (21/10), R x = 0 ∧ deriv R x < 0 ∧
      (∀ s ∈ Ico a x, 0 < R s) ∧ (∀ s ∈ Ioc x 3, R s < 0) := by
  have sub : Icc (19/10:ℝ) 3 ⊆ Icc a 3 :=
    Icc_subset_Icc_left (by linarith [w.order,w.unit])
  have c : ContinuousOn R (Icc (19/10:ℝ) 3) :=
    fun y hy => (w.ode y (sub hy)).continuousAt.continuousWithinAt
  have down : StrictAntiOn R (Icc (19/10:ℝ) 3) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) c (fun y hy => w.falling y (interior_subset hy))
  have l := w.before (19/10) ⟨by linarith [w.order,w.unit],le_rfl⟩
  have r := w.after (21/10) ⟨le_rfl,by norm_num⟩
  obtain ⟨x,hx,e⟩ := intermediate_value_Ioo' (show (19/10:ℝ) ≤ 21/10 by norm_num)
    (c.mono (Icc_subset_Icc_right (by norm_num)))
    (show (0:ℝ) ∈ Ioo (R (21/10)) (R (19/10)) from ⟨r,l⟩)
  have q : x ∈ Icc (19/10:ℝ) 3 := ⟨hx.1.le,by linarith [hx.2]⟩
  refine ⟨x,hx,e,w.falling x q,?_,?_⟩
  · intro s hs
    rcases le_total s (19/10) with k|k
    · exact w.before s ⟨hs.1,k⟩
    · rw [← e]; exact down ⟨k,hs.2.le.trans q.2⟩ q hs.2
  · intro s hs
    rw [← e]; exact down q ⟨hx.1.le.trans hs.1.le,hs.2⟩ hs.1

end Window
end
end BoussinesqWholePlane.Return
