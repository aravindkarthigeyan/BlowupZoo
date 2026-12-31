/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Riccati

/-!
# Two-sided barriers for the first return

The perturbed-return problem of `BoussinesqWholePlane.Proof.Riccati` concerns a logarithmic flux
`R` solving the Riccati equation `R' = Q - R²/P` on `[a, 3]`, where `P ≈ x⁴/4` and
`Q ≈ 1 - x²/2` (the hypotheses are packaged in `Window a t P Q R`, with `0 < a ≤ t ≤ 10⁻⁹`).
The limiting flux is the cubic `model x = x² (2 - x) / 4`, and the difference `R - model` solves
the damped linear equation `(R - model)' = defect P Q - loss P R * (R - model)`
(`Window.residual`). This module proves a barrier principle for such equations and uses it to
show that `R` is positive on `[a, 1]` and within `24 t` of the cubic at `x = 1`.

## Main results

* `two_sided`: a two-sided barrier `|f| ≤ B` for `f' = g - d f` on `[a, b]`, from a strict
  inequality that is only required at points where `|f|` touches `B`.
* `Window.pos_early`: `R > 0` on `[a, 1]`.
* `Window.linear`: a bound `|defect P Q| < m` on `[u, v] ⊆ [a, 1]` lets `|R - model|` grow at
  most linearly, at rate `m`.
* `Window.at_one`: `|R 1 - model 1| ≤ 24 t`, the starting bound for the tail estimate in
  `BoussinesqWholePlane.Proof.Return`.

Companion: "The ratio follows a cubic until the return" (page 39 of the proof companion).
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

/-- Two-sided barrier for a damped linear equation. Let `f` satisfy `f' = g - d f` at every point
of `[a, b]`, and let `B` be differentiable on `ℝ` with derivative `V` and nonnegative on `[a, b]`.
If `|f a| ≤ B a` and, at every point `x ∈ [a, b]` of contact `|f x| = B x`, the strict inequality
`|g x| < V x + d x * B x` holds, then `|f x| ≤ B x` on all of `[a, b]`. No sign condition on `d`
is assumed; the inequality is needed only at contact points, and it controls both signs of
`f`. -/
theorem two_sided {a b : ℝ} {f g d B V : ℝ → ℝ}
    (eq : ∀ x ∈ Icc a b, HasDerivAt f (g x - d x * f x) x)
    (init : |f a| ≤ B a)
    (db : ∀ x, HasDerivAt B (V x) x)
    (contact : ∀ x ∈ Icc a b, |f x| = B x → |g x| < V x + d x * B x)
    (hB : ∀ x ∈ Icc a b, 0 ≤ B x) :
    ∀ x ∈ Icc a b, |f x| ≤ B x := by
  have c : ContinuousOn f (Icc a b) := fun x hx => (eq x hx).continuousAt.continuousWithinAt
  intro x hx
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f:=fun t => -f t) (f':=fun t => -(g t - d t * f t)) c.neg
      (fun t ht => (eq t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt)
      (neg_le.mp (abs_le.mp init).1) db ?_ hx
    intro t ht e
    have h := Ico_subset_Icc_self ht
    have r : f t = -B t := by linarith
    have m := contact t h (by rw [r,abs_neg,abs_of_nonneg (hB t h)])
    rw [r]; linarith [neg_le_abs (g t)]
  · refine image_le_of_deriv_right_lt_deriv_boundary
      (f':=fun t => g t - d t * f t) c
      (fun t ht => (eq t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (abs_le.mp init).2 db ?_ hx
    intro t ht e
    have h := Ico_subset_Icc_self ht
    have m := contact t h (by rw [e,abs_of_nonneg (hB t h)])
    rw [e]; linarith [le_abs_self (g t)]

namespace Window
variable {a t : ℝ} {P Q R : ℝ → ℝ} (w : Window a t P Q R)
include w

/-- Under the window hypotheses `w : Window a t P Q R`, the flux `R` is strictly positive on
`[a, 1]`. (The proof shows `R ≥ a/8` there: at a point of `[a, 1)` where `R = a/8` one has
`Q ≥ 1/4` and `R²/P ≤ 1/8`, so `R' > 0`.) -/
theorem pos_early (x : ℝ) (hx : x ∈ Icc a 1) : 0 < R x := by
  have sub : Icc a (1:ℝ) ⊆ Icc a 3 := Icc_subset_Icc_right (by norm_num)
  have c : ContinuousOn R (Icc a 1) := fun y hy =>
    (w.ode y (sub hy)).continuousAt.continuousWithinAt
  have u : -R x ≤ -(a/8) := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f:=fun s => -R s) (f':=fun s => -(Q s - R s^2/P s)) c.neg
      (fun y hy => (w.ode y (sub (Ico_subset_Icc_self hy))).neg.hasDerivWithinAt)
      (show -R a ≤ -(a/8) by linarith [w.initial.1,w.apos])
      (B:=fun _ => -(a/8)) (B':=fun _ => 0) (fun _ => hasDerivAt_const _ _) ?_ hx
    intro y hy eq
    have h := sub (Ico_subset_Icc_self hy)
    have s : 1/4 ≤ Q y := by
      have l : y^2 ≤ 1^2 := pow_le_pow_left₀ (w.apos.le.trans hy.1) hy.2.le 2
      linarith [(abs_le.mp (w.qerr y h)).1,w.tet,w.unit]
    have f : R y^2 / P y ≤ 1/8 := by
      rw [div_le_iff₀ (w.pp y h),show R y = a/8 by linarith]
      nlinarith [w.mass y h]
    linarith
  linarith [w.apos]

/-- Linear growth of the distance to the cubic. Under `w : Window a t P Q R`, let
`a ≤ u` and `v ≤ 1`, and let `c, m ≥ 0`. If `|R u - model u| ≤ c` and `|defect P Q x| < m` for all
`x ∈ [u, v]`, then `|R x - model x| ≤ c + m (x - u)` for all `x ∈ [u, v]`. This is `two_sided`
with barrier `c + m (x - u)`, using that the damping coefficient `loss P R = (R + model)/P` is
nonnegative on `[a, 1]`. -/
theorem linear (u v c m : ℝ) (l : a ≤ u) (r : v ≤ 1)
    (ini : |R u-model u| ≤ c) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (bd : ∀ x ∈ Icc u v, |defect P Q x| < m) :
    ∀ x ∈ Icc u v, |R x-model x| ≤ c + m*(x-u) := by
  have sub : Icc u v ⊆ Icc a 3 := Icc_subset_Icc l (by linarith)
  have p (x : ℝ) (hx : x ∈ Icc u v) : 0 ≤ c + m*(x-u) :=
    add_nonneg hc (mul_nonneg hm (sub_nonneg.mpr hx.1))
  refine two_sided (f:=fun x => R x-model x) (g:=defect P Q) (d:=loss P R)
    (B:=fun x => c + m*(x-u)) (V:=fun _ => m)
    (fun x hx => w.residual x (sub hx)) (by simpa using ini) ?_ ?_ p
  · intro x
    simpa using (((hasDerivAt_id' x).sub_const u).const_mul m).const_add c
  · intro x hx _
    have s := sub hx
    have q := w.pos_early x ⟨s.1,hx.2.trans r⟩
    have e : 0 ≤ model x := by
      have : 0 ≤ 2 - x := by linarith [hx.2]
      unfold model
      positivity
    have h : 0 ≤ loss P R x := div_nonneg (add_nonneg q.le e) (w.pp x s).le
    exact (bd x hx).trans_le (le_add_of_nonneg_right (mul_nonneg h (p x hx)))

/-- Under `w : Window a t P Q R`, the flux is within `24 t` of the cubic at `x = 1`:
`|R 1 - model 1| ≤ 24 t`. It is obtained by applying `Window.linear` on `[a, t]` (where
`|defect P Q| ≤ 2`) and then on `[t, 1]` (where `|defect P Q| ≤ t`); it is the initial bound for
the barrier on `[1, 3]` in `Window.tail_bound`. -/
theorem at_one : |R 1 - model 1| ≤ 24*t := by
  have ht := w.tpos
  have a1 := w.order.trans w.unit
  have m : 0 ≤ model a := by
    have : 0 ≤ 2 - a := by linarith
    unfold model
    positivity
  have r : model a ≤ a := by
    unfold model
    nlinarith [w.apos,mul_nonneg (sq_nonneg a) w.apos.le]
  have ini : |R a-model a| ≤ 10*t :=
    abs_le.mpr ⟨by linarith [w.initial.1,w.apos,w.order],by linarith [w.initial.2,w.order]⟩
  have first := w.linear a t (10*t) 3 le_rfl w.unit ini (by positivity) (by norm_num)
    (fun x hx => (w.global x ⟨hx.1,by linarith [hx.2,w.unit]⟩).trans_lt (by norm_num))
    t ⟨w.order,le_rfl⟩
  have init2 : |R t - model t| ≤ 14*t := by linarith [w.apos]
  have second := w.linear t 1 (14*t) (2*t) w.order le_rfl init2 (by positivity)
    (by positivity) (fun x hx => (w.away x ⟨hx.1,by linarith [hx.2]⟩).trans_lt (by linarith))
    1 ⟨w.unit,le_rfl⟩
  nlinarith [sq_nonneg t]

end Window
end
end BoussinesqWholePlane.Return
