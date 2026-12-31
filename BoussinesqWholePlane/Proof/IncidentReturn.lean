/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.IncidentSize

/-!
# Gain and return for the perturbation of a two-dimensional shear

On a return window, in the window variable `x ∈ [0, 3]`, an incident oscillation over a nearly
nilpotent shear `h : LocalShear δ L ρ` has two amplitudes: the angular amplitude `A` (the
vorticity contribution) and the amplitude `B` of the temperature gradient, which solve
`A' = v B/(δ ρ)` and `B' = β A/(δ ρ |k|²)` with `k = (v, w)` the incident covector
(`LocalShear.Incident`). A *return* is a zero of `A` at which `A` crosses from positive to
negative. This module states the return estimate in the covector's own variables and proves
that a return occurs: it transfers `Shear.return_with_angle` (stated for the rescaled amplitude
`resc δ β ρ A = (δ β/ρ) A` and the rescaled covector `δ k`) back to `A`, `B` and `k`, and adds
the size, monotonicity and pressure-sign bounds of `IncidentSize.lean` and `IncidentScale.lean`.

## Main definitions

* `LocalShear.Incident.Event h A B x`: the window time `x ∈ (19/10, 21/10)` is a simple return
  of `A`, with the gain `exp (1/(32 √δ))` of `|k| B` relative to its value at `δ ρ` (the end
  of the short initial layer `[0, δ ρ]`), the later bound by `12`, the new inclination between
  `2δ/5` and `3δ/5`, the size `1 ≤ δ |k| ≤ 12`, and the nonpositivity of the pressure
  coefficient `pressure h A B` on `[δ ρ, 3]`.

## Main results

* `LocalShear.Incident.occurrence`: if `δ ≤ (10⁻⁹)³`, every incident oscillation over `h` has
  such an event.

This formalizes the return estimate of the companion, subsections "An incident oscillation"
(page 7) and "The new inclination and normalization" (page 41).
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace LocalShear.Incident
variable {h : LocalShear δ L ρ} {β : ℝ} {A B : ℝ → ℝ}
variable (e : h.Incident β A B)

/-- The return event of an incident oscillation at the window time `x`. Here `h` is the local
shear with incident covector `k = (v, w)`, `A` is the angular amplitude and `B` the amplitude of
the temperature gradient, all as functions of the window variable; `radius h = |k|` and
`gradient h B = |k| B`. The event says that `x ∈ (19/10, 21/10)` is a simple zero of `A` at
which `A` changes sign (positive on `[δ ρ, x)`, negative on `(x, 3]`), that `|k| B` at `x` is at
least `exp (1/(32 √δ))` times its value at `δ ρ`, the end of the short initial layer `[0, δ ρ]`,
and is on `[x, 3]` at most `12` times its value at `x`, that at `x` the covector has `w < 0`,
inclination `-v/|k|` between `2δ/5` and `3δ/5` and size `1 ≤ δ |k| ≤ 12`, and that the pressure
coefficient `pressure h A B` of `Incident.lean` is nonpositive on `[δ ρ, 3]`. No incidence
hypothesis is part of the structure: `A` and `B` are arbitrary functions here. -/
structure Event (h : LocalShear δ L ρ) (A B : ℝ → ℝ) (x : ℝ) : Prop where
  /-- The return time lies in the open interval `(19/10, 21/10)` of the window variable. -/
  time : x ∈ Ioo (19/10:ℝ) (21/10)
  /-- The angular amplitude vanishes at the return: `A x = 0`. -/
  root : A x=0
  /-- The zero is simple and `A` is decreasing through it: `deriv A x < 0`. -/
  simple : deriv A x < 0
  /-- `A` is positive on `[δ ρ, x)`, from the end of the initial layer up to the return. -/
  before : ∀ y ∈ Ico (δ*ρ) x, 0 < A y
  /-- `A` is negative on `(x, 3]`, after the return. -/
  after : ∀ y ∈ Ioc x 3, A y < 0
  /-- Gain: `exp (1/(32 √δ)) * (|k| B)(δ ρ) ≤ (|k| B)(x)`, comparing the gradient amplitude at
  the return with its value at the window time `δ ρ`, the end of the initial layer. -/
  gain : Real.exp (1/(32*Real.sqrt δ)) * gradient h B (δ*ρ) ≤ gradient h B x
  /-- After the return the gradient amplitude stays bounded: `(|k| B)(y) ≤ 12 (|k| B)(x)` for
  every `y ∈ [x, 3]`. -/
  later : ∀ y ∈ Icc x 3, gradient h B y ≤ 12 * gradient h B x
  /-- The second component of the covector is negative at the return: `w x < 0` (in the
  companion, the new large component `L' = -k₂/|k|` is positive). -/
  upward : h.w x < 0
  /-- New inclination: `2δ/5 ≤ -v x/|k x| ≤ 3δ/5`. -/
  inclination : 2/5*δ ≤ -h.v x/radius h x ∧ -h.v x/radius h x ≤ 3/5*δ
  /-- Size of the covector at the return: `1 ≤ δ |k x| ≤ 12`. -/
  size : 1 ≤ δ*radius h x ∧ δ*radius h x ≤ 12
  /-- The pressure coefficient `pressure h A B y = B y * w y - 2 * A y * work y/|k y|²` is
  nonpositive for every `y ∈ [δ ρ, 3]`. -/
  sign : ∀ y ∈ Icc (δ*ρ) 3, pressure h A B y ≤ 0

include e
/-- Existence of the return. Let `h : LocalShear δ L ρ` and let `A`, `B` be an incident
oscillation over `h` with coefficient `β` (`e : h.Incident β A B`). If `δ ≤ (10⁻⁹)³`, there is
a window time `x` at which `Event h A B x` holds: a simple sign-changing zero of `A` in
`(19/10, 21/10)` with the gain `exp (1/(32 √δ))` of `|k| B` over its value at `δ ρ`, the bound
by `12` on `[x, 3]`, `w x < 0`, the new inclination in `[2δ/5, 3δ/5]`, the size
`1 ≤ δ |k| ≤ 12` and the nonpositive pressure coefficient on `[δ ρ, 3]`. It is the input of the
normalized return `ShearWindow.next` in `WindowReturn.lean`. -/
theorem occurrence (small : δ ≤ (1/1000000000:ℝ)^3) :
    ∃ x, Event h A B x := by
  have s := e.to_shear small
  obtain ⟨x,hx,z,d,l,r,g,f,i⟩ := s.return_with_angle h.cov.horizontal
    (fun y hy => h.cov.angle_input y ⟨by linarith [hy.1],by linarith [hy.2]⟩)
  have p := h.pos
  have q := h.rt
  have b : 0 < β := by linarith [h.cov.beta_lower e.near]
  have t : 0 < δ*β/ρ := by positivity
  have u : x ∈ Icc (19/10:ℝ) 3 := ⟨hx.1.le,by linarith [hx.2]⟩
  have v : x ∈ Icc (0:ℝ) 3 := ⟨by linarith [hx.1],u.2⟩
  have w : x ∈ Icc (δ*ρ) 3 :=
    ⟨by linarith [hx.1,s.toAmplitude.width,s.toAmplitude.short],u.2⟩
  have late := e.late_size small _ u
  have neg (y) (hy : y ∈ Ioc x 3) : A y < 0 := by
    have k := r y hy
    unfold resc at k
    exact neg_of_mul_neg_right k t.le
  rw [angle_convert] at f i
  refine ⟨x,⟨hx,(mul_eq_zero.mp z).resolve_left t.ne',?_,?_,neg,?_,?_,?_,⟨f,i⟩,
    ⟨late,upper h _ v⟩,e.late_pressure small⟩⟩
  · have eq : deriv (resc δ β ρ A) x = δ*β/ρ * deriv A x := by
      rw [(show HasDerivAt (resc δ β ρ A) _ x from
        (e.angle _ v).const_mul (δ*β/ρ)).deriv,(e.angle _ v).deriv]
    rw [eq] at d
    exact neg_of_mul_neg_right d t.le
  · intro y hy
    have k := l y hy
    unfold resc at k
    exact pos_of_mul_pos_right k t.le
  · have m := e.pos (δ*ρ) ⟨s.start.le,by linarith [s.toAmplitude.width,s.toAmplitude.short]⟩
    have eg := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (singular_gain (h:=h))) m.le).trans g
    have le : radius h (δ*ρ) ≤ radius h x := by
      apply (e.start_size small).trans
      apply le_of_mul_le_mul_left _ p
      linarith only [late,h.small]
    unfold gradient
    rw [mul_left_comm]
    exact mul_le_mul le eg (mul_nonneg (Real.exp_pos _).le m.le) (nonneg _ _)
  · intro y hy
    have k : y ∈ Icc (0:ℝ) 3 := ⟨v.1.trans hy.1,hy.2⟩
    have d' := e.decreasing small x u neg ⟨le_rfl,u.2⟩ hy hy.1
    have q' : radius h y ≤ 12*radius h x := by
      apply le_of_mul_le_mul_left _ p
      linarith only [upper h y k,late]
    unfold gradient
    rw [←mul_assoc]
    exact mul_le_mul q' d' (e.pos y k).le (mul_nonneg (by norm_num) (nonneg _ _))
  · simpa only [h.second] using (h.cov.vertical_sign x w).1

end LocalShear.Incident

end
end BoussinesqWholePlane.Return
