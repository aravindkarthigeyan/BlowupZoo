/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Euler

/-!
# Localizing the wave and recovering the bounds for the next solution

This module carries out the spatial localization of one insertion step. The wave of amplitude
`e` is multiplied by a mask `f` supported in a small neighborhood `S` of the period set, on which
the amplitude, pitch, gain and pressure coefficient of the beam are comparable to their values at
the central label `0`. From this it derives uniform bounds on the principal changes of the
velocity gradient `M`, the pressure tensor `Q`, the temperature gradient `g` and the frame `F`,
checks the hypotheses of the insertion theorem (`Signal.Flight.insert`), and converts the
resulting spatial bounds back into multiplier and energy bounds for the next exact solution.

Conventions: fields are functions on a label space `P` with values in `C([0,T],ℝ)`; norms of
plane vectors and of `2 × 2` matrices are sup norms of the entries; a `Scene` collects the
material coefficients at one label and time, and a `Kick` the wave values there.

## Main definitions

* `Sway`: comparison of a field at a label `p` with the central label, from a Gevrey bound.
* `Beam.torque`, `Beam.gain`: the pressure coefficient `q⁰` and the gradient scale `ηd`.
* `Zone`, `Width`, `Centered`, `Mask`: the zone estimates, the width condition and the cutoff.
* `Safety`, `Slope`, `pressureCost`: pointwise bounds on the wave values and the slope.
* `Material`: an exact material solution with the bounds needed for the next step.
* `Sprout`, `Sprout.Terms`, `Sprout.StepMade`: the data, conditions and outcome of one step.
* `Scene.RealSize`, `Scene.rebuilt`, `Signal.added`, `Sprout.StepMade.nextF`,
  `Sprout.StepMade.nextW`: the bounds carried to the next solution.

## Main results

* `Width.zone`: the zone estimates hold on a narrow neighborhood of the periods.
* `Slope.one_sided`, `Safety.lower`: the one-sided bound giving the pressure lower bound.
* `Sprout.flight`, `Sprout.advance`: the localized wave is admissible and the step can be made.
* `Sprout.StepMade.change`, `pressure`, `initial`, `central`, `real`: changes after the step.
* `Scene.RealSize.recover`, `Band.reset`, `Signal.Arrival.material`: the new solution is again
  `Material`.

This formalizes the companion sections "A small neighborhood in all variables", "Uniform costs
after the correction" and "Recovering bounds for the next solution" (pages 42, 44 and 45).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

/-- `Sway p r A f`: a first-order comparison of a field `f : P → C([0,T],ℝ)` between the label
`p` and the central label `0`, with radius `r > 0` and size `A`. The sup norms in time of `f p`
and `f 0` are at most `A`, and `‖f p - f 0‖ ≤ A·‖p‖/r`. It is the consequence of a Gevrey bound
of radius `r` in the independent material labels that the localization uses. -/
structure Sway (p : P) (r A : ℝ) (f : Field P T) : Prop where
  /-- The radius `r` is positive. -/
  pos : 0 < r
  /-- The sup norm in time of `f` at the label `p` is at most `A`. -/
  here : ‖f p‖ ≤ A
  /-- The sup norm in time of `f` at the central label `0` is at most `A`. -/
  ctr : ‖f 0‖ ≤ A
  /-- The difference between the label `p` and the centre is at most `A·‖p‖/r` in sup norm. -/
  diff : ‖f p - f 0‖ ≤ A * (‖p‖/r)

namespace Sway
omit [NormedSpace ℝ P]

/-- The size `A` in an estimate `Sway p r A f` is nonnegative. -/
lemma nn (a : Sway p r A f) : 0≤A := (norm_nonneg _).trans a.here

/-- An estimate `Sway p r A f` remains true for every larger size `B ≥ A`. -/
lemma mono (a : Sway p r A f) (i : A≤B) : Sway p r B f :=
  ⟨a.pos,a.here.trans i,a.ctr.trans i,
    a.diff.trans (mul_le_mul_of_nonneg_right i (div_nonneg (norm_nonneg _) a.pos.le))⟩

/-- `Sway` estimates add: sizes `A` for `f` and `B` for `g`, at the same label `p` and radius
`r`, give size `A + B` for `f + g`. -/
lemma add (a : Sway p r A f) (b : Sway p r B g) : Sway p r (A+B) (f+g) := by
  refine ⟨a.pos,(norm_add_le _ _).trans (add_le_add a.here b.here),
    (norm_add_le _ _).trans (add_le_add a.ctr b.ctr),?_⟩
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add a.diff b.diff)

/-- If `Sway p r A f` then `Sway p r A (-f)`. -/
lemma neg (a : Sway p r A f) : Sway p r A (-f) := by
  refine ⟨a.pos,?_,?_,?_⟩
  · simpa using a.here
  · simpa using a.ctr
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
  exact a.diff

/-- `Sway` estimates subtract with added sizes: `Sway p r A f` and `Sway p r B g` give
`Sway p r (A + B) (f - g)`. -/
lemma sub (a : Sway p r A f) (b : Sway p r B g) : Sway p r (A+B) (f-g) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

/-- A constant multiple scales the size: `Sway p r A f` gives `Sway p r (|c|·A) (c • f)` for
real `c`. -/
lemma scale (a : Sway p r A f) (c : ℝ) : Sway p r (|c| *A) (c • f) := by
  refine ⟨a.pos,?_,?_,?_⟩
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs];gcongr;exact a.here
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs];gcongr;exact a.ctr
  rw [Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left a.diff (abs_nonneg _)

/-- The pointwise product of fields satisfying `Sway p r A f` and `Sway p r B g` satisfies
`Sway p r (2·A·B) (f * g)`. -/
lemma mul (a : Sway p r A f) (b : Sway p r B g) : Sway p r (2*A*B) (f*g) := by
  have i := a.nn
  have j := b.nn
  have l : A*B ≤ 2*A*B := by nlinarith
  refine ⟨a.pos,(norm_mul_le _ _).trans ((mul_le_mul a.here b.here (norm_nonneg _) i).trans l),
    (norm_mul_le _ _).trans ((mul_le_mul a.ctr b.ctr (norm_nonneg _) i).trans l),?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,show f p*g p-f 0*g 0 =
    (f p-f 0)*g p+f 0*(g p-g 0) from by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  have h := a.pos
  calc
    _ ≤ A*(‖p‖/r)*B + A*(B*(‖p‖/r)) :=
      add_le_add (mul_le_mul a.diff b.here (norm_nonneg _) (by positivity))
        (mul_le_mul a.ctr b.diff (norm_nonneg _) i)
    _ = _ := by ring

/-- Pointwise in time: `Sway p r A f` gives `|f p t - f 0 t| ≤ A·‖p‖/r` for every `t ∈ [0,T]`. -/
lemma point (a : Sway p r A f) (t : Time T) :
    |f p t-f 0 t| ≤ A*(‖p‖/r) := ((f p-f 0).norm_coe_le_norm _).trans a.diff

end Sway

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

/-- A Gevrey bound `Bound r A f` (derivatives of order `n` weighted by `rⁿ/(n!)²`) bounds the
first derivative: `‖Df(p)‖ ≤ A/r` at every point `p`. -/
lemma Bound.first (a : Bound r A f) (p : P) :
    ‖fderiv ℝ f p‖ ≤ A/r := by
  rw [le_div_iff₀ a.rad,mul_comm]
  simpa only [norm_iteratedFDeriv_one,Gevrey.weight,Nat.factorial_one,Nat.cast_one,pow_one,
    one_pow,div_one] using a.nth p 1

/-- A global Gevrey bound `Bound r A f` on a field gives `Sway p r A f` at every label `p`, by
the mean value inequality with `‖Df‖ ≤ A/r`. -/
lemma Bound.sway (a : Bound r A f) (p : P) : Sway p r A f := by
  refine ⟨a.rad,a.value p,a.value 0,?_⟩
  rw [←mul_div_assoc]
  have b := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => a.smooth.differentiable (by simp) x) (fun x _ => a.first x) (mem_univ 0)
    (mem_univ p)
  simpa only [sub_zero,div_mul_eq_mul_div] using b

/-- Order zero of a weighted bound: if `Weighted ρ₁ r A f`, then at every label `p` the function
`f p` divided by the clock weight `(ρ₁ p).w` has sup norm in time at most `A`. -/
lemma Weighted.value (a : Weighted ρ₁ r A f) (p : P) :
    ‖unweight (ρ₁ p) f p‖ ≤ A := by
  simpa only [norm_iteratedFDeriv_zero,Gevrey.weight,Nat.factorial_zero,Nat.cast_one,pow_zero,
    one_pow,div_one,one_mul] using a.nth p 0

/-- The size `A` of a weighted bound `Weighted ρ₁ r A f` is nonnegative. -/
lemma Weighted.nn (a : Weighted ρ₁ r A f) : 0≤A := (norm_nonneg _).trans (a.value 0)

/-- From a weighted bound to an unweighted comparison with the centre: if `Weighted ρ₁ r A f`
and, for a real `e`, the scaled clock weights satisfy `‖e • (ρ₁ q).w‖ ≤ B` at every label `q`
with `‖q‖ ≤ ‖p‖`, then `Sway p r (B·A) (e • f)`. -/
lemma Weighted.sway (a : Weighted ρ₁ r A f) (e : ℝ)
    (b : ∀ q : P, ‖q‖ ≤ ‖p‖ → ‖e • (ρ₁ q).w‖ ≤ B) :
    Sway p r (B*A) (e • f) := by
  let L (q : P) := ContinuousLinearMap.mul ℝ (Line T) (e • (ρ₁ q).w)
  have k : 0 ≤ B := (norm_nonneg _).trans (b _ le_rfl)
  have l (q : P) (i : ‖q‖ ≤ ‖p‖) : ‖L q‖ ≤ B := mul_norm_line (b q i)
  have u (q : P) : e • f = L q ∘ unweight (ρ₁ q) f := by
    funext x
    change e • f x = (e • (ρ₁ q).w) * (ρ₁ q).input (f x)
    rw [smul_mul_assoc,(ρ₁ q).undo_input]
  have c (q : P) (i : ‖q‖ ≤ ‖p‖) : ‖(e • f) q‖ ≤ B*A := by
    rw [u q]
    exact ((L q).le_opNorm _).trans (mul_le_mul (l q i) (a.value q) (norm_nonneg _) k)
  refine ⟨a.rad,c p le_rfl,c 0 (by simp),?_⟩
  have g : Differentiable ℝ (e • f) := (a.reg.differentiable (by simp)).const_smul _
  have d (q : P) (m : q ∈ closedBall (0:P) ‖p‖) : ‖fderiv ℝ (e • f) q‖ ≤ B*(A/r) := by
    have w : Reg (unweight (ρ₁ q) f) := (ρ₁ q).input.contDiff.comp a.reg
    rw [u q,fderiv_comp q (L q).differentiableAt (w.differentiable (by simp) q),
      (L q).fderiv]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (l q (mem_closedBall_zero_iff.mp m))
      (a.first q) (norm_nonneg _) k)
  have z := (convex_closedBall (0:P) ‖p‖).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => g q) d (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [sub_zero] at z
  exact z.trans (le_of_eq (by ring))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

open Transverse.Positive

namespace Beam

/-- The amplitude jet `(c, c', c'')` of the beam for the constant cutoff `h = 1`, with the datum
normalised by `e = 1`: `d.hit zero_lt_one 1`, the solution with `c(0) = c'(0) = 0` of the scalar
equation `ode d.coeff (c, c', c'') = d.horizontal`, i.e. `(|k|² c')' - β x c = x` with `(x, y) = k`
the covector of the beam. Its first two components are the wave coefficients `Kick.c` and `Kick.r`
for unit cutoff; a time-independent cutoff `h` gives `h` times this jet (`Beam.hit_mark`). -/
def baseHit (d : Beam ht M H l β) := d.hit zero_lt_one 1
/-- The field `pair (W₂, -W₁) V`, where `W = (branch J n).1` and `V = (branch J n).2.1` are the
first two vectors of the branch of the coefficient tensor `J` in direction `n`. Under
`Resonance`, at points where the scene satisfies `Scene.TrueAt`, it is the rotation coefficient
`k · M k^⊥` of the scene (`Resonance.spin`), with `k` the covector and `M` the velocity gradient. -/
def spin (J : Tensor P T) (n : Plane) : Field P T :=
  pair ((Fiber.branch J n).1.2,-(Fiber.branch J n).1.1) (Fiber.branch J n).2.1

/-- The pressure coefficient of the wave for the constant cutoff `h = e`: `(e·amp)·y -
2·(e·r₁)·spin J n`, where `amp` is the temperature amplitude of the beam, `y = d.vertical` the
second component of its covector and `r₁ = d.baseHit.2.1`. This is `q⁰` in the companion ("A
small neighborhood in all variables"); for the cutoff `e • f` the actual coefficient is `f`
times it (`Resonance.value_torque`). -/
def torque (d : Beam ht M H l β) (J : Tensor P T) (n : Plane) (e : ℝ) : Field P T :=
  (e • d.amp)*d.vertical - (2:ℝ) • ((e • d.baseHit.2.1) * spin J n)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Linearity in the cutoff: if `h` is time-independent (`Step ht h 0`) then for every `e > 0`
the response `d.hit u h` is `h` times `d.baseHit`, componentwise. In particular it does not
depend on `e`. -/
lemma hit_mark (d : Beam ht M H l β) (v : Step ht h 0) (u : 0<e) :
    d.hit u h = mark h d.baseHit := by
  symm
  apply (answer_spec ht (d.first_coeff u) _).2.2
  · exact (d.hit_ends zero_lt_one 1).mark v
  rw [ode_mark,baseHit,d.hit_ode,mul_one,mul_comm]

/-- Under `d.Control r A B` and a Gevrey bound `Bound r K` for the first covector component
`d.horizontal`, each of the three components of `d.baseHit` satisfies the weighted bound
`Weighted` of radius `r` and size `charge T l K`, relative to the clocks `gauges (d.first
zero_lt_one)` (weight `d.amp p` at the label `p`). -/
lemma Control.initial (c : d.Control r A B) (b : Bound r K d.horizontal) :
    Three (Weighted (gauges (d.first zero_lt_one)) r (charge T l K)) d.baseHit := by
  have y := d.data 0
  have h := Weighted.of_bound b y.lp.le d.inv_one
  rw [baseHit,hit,mul_one]
  exact scalar_response_bound ht.le (y.lp.le.trans y.large)
    (d.first_coeff zero_lt_one) c.high h c.small

/-- Under `d.Control r A B`: if `e > 0`, the central clock weight `t ↦ e·amp 0 t` (`gauges
(d.first u) 0`) has sup norm at most `K`, and `charge T l A / r · ‖p‖ ≤ 1/2`, then at every
label `q` with `‖q‖ ≤ ‖p‖` the weight `t ↦ e·amp q t` has sup norm at most `2K`. -/
lemma Control.gauge (c : d.Control r A B) (u : 0<e)
    (k : ‖(gauges (d.first u) 0).w‖ ≤ K)
    (i : charge T l A/r * ‖p‖ ≤ 1/2) (q : P) (j : ‖q‖ ≤ ‖p‖) :
    ‖e • (gauges (d.first zero_lt_one) q).w‖ ≤ 2*K := by
  have o := (norm_nonneg _).trans k
  apply (ContinuousMap.norm_le _ (by positivity : 0≤2*K)).mpr
  intro t
  have nn : 0 ≤ charge T l A := c.response.a.nn
  have y := c.source.rad
  have g := c.close (p:=0) (q:=q) (by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left j (by positivity)).trans i) t
  rw [_root_.smul_apply,d.gauge_one,smul_eq_mul,Real.norm_eq_abs,
    abs_of_pos (mul_pos u (d.amp_pos q t))]
  have b := ((gauges (d.first u) 0).w.norm_coe_le_norm t).trans k
  rw [d.gauge_eq,Real.norm_eq_abs,abs_of_pos (mul_pos u (d.amp_pos 0 t))] at b
  linarith only [b, mul_le_mul_of_nonneg_left g u.le]

end Beam

/-- If the coefficients satisfy `Band ι r A J C x` and `‖n‖ ≤ A`, then `Beam.spin J n` has the
Gevrey bound `Bound r (2·wing A·wing A)`, where `wing A = 2A²`. -/
lemma Band.spin (q : Band ι r A J C x) (b : ‖n‖ ≤ A) :
    Bound r (2*wing A*wing A) (Beam.spin J n) := by
  have w := q.branch b
  have p : Uniform ι r (wing A) ((Fiber.branch J n).1.2,-(Fiber.branch J n).1.1) :=
    ⟨w.a.y,w.a.x.neg⟩
  exact (p.pair w.b).sup

omit [NormedSpace ℝ P] in
/-- If the three matrix fields of `J` are `Γ`-periodic then `Beam.spin J n` is `Γ`-periodic. -/
lemma CyclicMat.spin (q : CyclicMat Γ J) (n : Plane) : Repeats Γ (Beam.spin J n) := by
  have w := q.branch n
  have p : Periods Γ ((Fiber.branch J n).1.2,-(Fiber.branch J n).1.1) := ⟨w.a.y,w.a.x.neg⟩
  exact p.pair w.b

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

namespace Beam
open Transverse.Positive

/-- The constant `2·K·charge T l A + |e|`, the `Sway` size of the scaled amplitude `e • d.amp`
in `Beam.Control.oscillation`. -/
def ampCost (T l A K e : ℝ) := 2*K*charge T l A + |e|

/-- Variation of the amplitude in the label. Under `d.Control r A B`: if `e > 0`, the central
clock weight `t ↦ e·amp 0 t` has sup norm at most `K`, and `charge T l A / r · ‖p‖ ≤ 1/2`, then
`Sway p r (ampCost T l A K e) (e • d.amp)`. -/
lemma Control.oscillation (c : d.Control r A B) (u : 0<e)
    (k : ‖(gauges (d.first u) 0).w‖ ≤ K)
    (i : charge T l A/r * ‖p‖ ≤ 1/2) :
    Sway p r (ampCost T l A K e) (e • d.amp) := by
  have a : Sway p r (2*K*charge T l A) (e • (d.amp-1)) :=
    c.response.a.sway e (c.gauge u k i)
  have b : Bound r |e| (e • (1 : Field P T)) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (Mult.lit (0 : Hom Plane P) T e a.pos).sup
  have j := a.add (b.sway p)
  rwa [←smul_add,sub_add_cancel] at j

/-- The constant `2·ampCost T l A K e·wing R + 2·(2·(2·K·charge T l (wing R))·(2·(wing R)²))`,
the `Sway` size of the torque in `Beam.Control.torque`. Here `R` bounds the coefficients and
`‖n‖`, and `wing R = 2R²`. -/
def torqueCost (T l A K R e : ℝ) :=
  2*ampCost T l A K e*wing R + 2*(2*(2*K*charge T l (wing R))*(2*wing R*wing R))

/-- Variation of the pressure coefficient in the label. Under `d.Control r A B`, `e > 0`, sup
norm of the central clock weight `t ↦ e·amp 0 t` at most `K`, `charge T l A / r · ‖p‖ ≤ 1/2`,
`Resonance d J x n`, `Band ι r R J C x` and `‖n‖ ≤ R`, the field `d.torque J n e` satisfies
`Sway p r (torqueCost T l A K R e)`. This product estimate gives the last of the zone estimates
in `Width.zone`. -/
lemma Control.torque (c : d.Control r A B) (u : 0<e)
    (k : ‖(gauges (d.first u) 0).w‖ ≤ K)
    (i : charge T l A/r * ‖p‖ ≤ 1/2)
    (s' : Resonance d J x n) {R : ℝ} (m : Band ι r R J C x) (b : ‖n‖ ≤ R) :
    Sway p r (torqueCost T l A K R e) (d.torque J n e) := by
  have g := (m.branch b).a
  have j := c.initial (show Bound r (wing R) d.horizontal from s'.x.symm ▸ g.y.sup)
  have t : Sway p r (2*K*charge T l (wing R)) (e • d.baseHit.2.1) :=
    j.b.sway e (c.gauge u k i)
  have v : Sway p r (wing R) d.vertical := by rw [s'.y];exact g.x.neg.sup.sway p
  have l' := ((c.oscillation u k i).mul v).sub ((t.mul ((m.spin b).sway p)).scale 2)
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)] at l'
  exact l'

end Beam

namespace Resonance
omit [NormedSpace ℝ P]

/-- Under `Resonance d J x n` and `Sheet Γ ht J C x` (in particular `J` is `Γ`-periodic), the
first covector component `d.horizontal` of the beam is `Γ`-periodic. -/
lemma horiz (i : Resonance d J x n) (a : Sheet Γ ht J C x) :
    Repeats Γ d.horizontal := i.x.symm ▸ (a.rep.branch n).a.y

/-- Under `Resonance d J x n` and `Sheet Γ ht J C x`, the second covector component `d.vertical`
of the beam is `Γ`-periodic. -/
lemma vert (i : Resonance d J x n) (a : Sheet Γ ht J C x) :
    Repeats Γ d.vertical := i.y.symm ▸ (a.rep.branch n).a.x.neg

/-- Under `Resonance d J x n` and `Sheet Γ ht J C x`, the pressure coefficient `d.torque J n e`
is `Γ`-periodic for every real `e`. -/
lemma repeat_torque (i : Resonance d J x n) (a : Sheet Γ ht J C x) (e : ℝ) :
    Repeats Γ (d.torque J n e) := by
  have p : Recurs Γ d.coeff := by rw [i.pitchJet];exact a.rep.pitchJet a.repX n
  have m : Recurs Γ d.baseHit :=
    answer_repeat (d.first_coeff zero_lt_one) p ((i.horiz a).mul Repeats.one)
  exact (((d.amp_repeats p).scale e).mul (i.vert a)).sub
    (((m.b.scale e).mul (a.rep.spin n)).scale _)

end Resonance

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

namespace Resonance
omit [NormedSpace ℝ P] [NormedAddCommGroup P]

/-- Under `Resonance d J x n`, at a point `(p,t)` where the scene satisfies the material
identities (`Scene.TrueAt`), the rotation coefficient `Scene.rotation` (`k · M k^⊥`) in
direction `n` equals `Beam.spin J n p t`. -/
lemma spin (i : Resonance d J x n) (a : (scene J C x p t).TrueAt) :
    (scene J C x p t).rotation n = Beam.spin J n p t := by
  rw [Scene.rotation,←a.turn,i.covec_eq]
  have j : (d.ray p).x t = (branch J n).1.2 p t :=
    congrArg (fun v : Field P T => v p t) i.x
  have h : (d.ray p).y t = -(branch J n).1.1 p t :=
    congrArg (fun v : Field P T => v p t) i.y
  rw [j,h]
  rfl

/-- The actual pressure coefficient is the cutoff times `q⁰`. Under `Resonance d J x n`,
`Scene.TrueAt` at `(p,t)`, `e > 0` and `f` time-independent: if the wave values `hitKick` for
the cutoff `e • f` match the scene (`Kick.Matches`), then their pressure coefficient `Kick.q`
equals `f p t · d.torque J n e p t`. -/
lemma value_torque (i : Resonance d J x n) (a : (scene J C x p t).TrueAt)
    (u : 0<e) (z : Step ht f 0)
    (m : (hitKick d J C n u (e • f) p t).Matches (scene J C x p t) n) :
    (hitKick d J C n u (e • f) p t).q (scene J C x p t) n =
    f p t*d.torque J n e p t := by
  rw [m.stress,i.spin a,i.covec_eq]
  let v := d.hit u (e • f)
  have h : v.2.1 p t = (e*f p t)*d.baseHit.2.1 p t :=
    congrArg (fun j : Jet P T => j.2.1 p t) (d.hit_mark (z.scaled e) u)
  change ((e*f p t)*d.amp p t)*(d.ray p).y t - 2*v.2.1 p t*Beam.spin J n p t =
    f p t*((e*d.amp p t)*(d.ray p).y t - 2*((e*d.baseHit.2.1 p t)*Beam.spin J n p t))
  rw [h]
  ring

end Resonance

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- The squared covector length `(d.ray p).mass t` times the second component of `d.baseHit`
equals the velocity amplitude `d.seed p t`. -/
lemma Beam.speed_base (d : Beam ht M H l β) (p : P) (t : Time T) :
    (d.ray p).mass t*d.baseHit.2.1 p t = d.seed p t := by
  have v := d.hit_speed zero_lt_one (Step.one (P:=P) ht)
  rw [one_mul] at v
  exact congrArg (fun v : Field P T => v p t) v

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- Under `Resonance d J x n` and `Scene.TrueAt` at `(p,t)`:
`d.torque J n e p t = (e·amp)·y - 2·(e·seed/mass)·rot`, where `amp`, `seed`, `y`, `mass` are
the amplitudes, second covector component and squared covector length of the beam at `(p,t)`
and `rot` is the rotation coefficient `Scene.rotation` of the scene in direction `n`. -/
lemma Resonance.raw (i : Resonance d J x n) (a : (scene J C x p t).TrueAt) (e : ℝ) :
    d.torque J n e p t = (e*d.amp p t)*(d.ray p).y t -
      2*(e*d.seed p t / (d.ray p).mass t)*(scene J C x p t).rotation n := by
  rw [i.spin a]
  have h : e*d.seed p t / (d.ray p).mass t = e*d.baseHit.2.1 p t := by
    rw [div_eq_iff ((d.ray p).pos _).ne',←d.speed_base]
    ring
  rw [h]
  change (e*d.amp p t)*(d.ray p).y t - 2*((e*d.baseHit.2.1 p t)*Beam.spin J n p t) = _
  rw [mul_assoc 2]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If `y` is the time derivative of `x` on `[0,T]` in the integrated sense `Rate ht x y`,
`x(0) = 0` and `|y s| ≤ K` for all `s ≤ t`, then `|x t| ≤ K·T`. -/
lemma Rate.integral_bound {x y : Line T} (v : Rate ht x y) (u : x (start ht) = 0)
    (a : ∀ s : Time T, s≤t → |y s| ≤ K) : |x t| ≤ K*T := by
  have i : 0 ≤ K := (abs_nonneg _).trans (a t le_rfl)
  have m := v t
  rw [u,sub_zero] at m
  rw [m,Endpoint.anti,←Real.norm_eq_abs]
  have l : ∀ z ∈ uIoc 0 t.val, ‖Endpoint.extend ht y z‖ ≤ K := by
    rw [uIoc_of_le t.property.1]
    intro z j
    have h : z ∈ Icc (0:ℝ) T := ⟨j.1.le,j.2.trans t.property.2⟩
    rw [Endpoint.extend_eq _ _ _ h,Real.norm_eq_abs]
    exact a _ j.2
  have b := intervalIntegral.norm_integral_le_of_norm_le_const l
  rw [sub_zero,abs_of_nonneg t.property.1] at b
  exact b.trans (mul_le_mul_of_nonneg_left t.property.2 i)

namespace Beam
variable (d : Beam ht M H l β)
/-- The gradient scale of the wave at the label `p` and time `t` for amplitude `e`: `e·amp p
t·√(mass p t)`, the temperature amplitude times the covector length `|k|`. It is `η d(p,t)` in
the companion. -/
def gain (e : ℝ) (p : P) (t : Time T) := e*d.amp p t*Real.sqrt ((d.ray p).mass t)

/-- For `e > 0` the gain `d.gain e p t` is positive. -/
lemma gain_pos (u : 0<e) (p : P) (t : Time T) : 0 < d.gain e p t :=
  mul_pos (mul_pos u (d.amp_pos p t)) (Real.sqrt_pos.mpr ((d.ray p).pos t))

/-- An earlier gain is at most twice a later one: for `e > 0` and times `s ≤ t`,
`d.gain e p s ≤ 2·d.gain e p t`. -/
lemma gain_early (u : 0<e) {s t : Time T} (j : s≤t) (p : P) :
    d.gain e p s ≤ 2*d.gain e p t := by
  have k := (d.ray p).pulse.growth s t j
  change Real.sqrt _ * d.amp p s ≤ 2*(Real.sqrt _ * d.amp p t) at k
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left k u.le]

/-- For `e > 0` the scaled velocity amplitude satisfies `|e·seed p t| ≤ 2·gain e p t·T`: the
seed vanishes at time `0`, its derivative `x·amp` is at most the gain, and earlier gains are at
most twice the gain at time `t`. -/
lemma seed_le (u : 0<e) (p : P) (t : Time T) :
    |e*d.seed p t| ≤ 2*d.gain e p t*T := by
  have i := (d.seed_step p).scale e
  apply Rate.integral_bound i (show e*d.seed p (start ht) = 0 from by
    rw [d.seed_gone p,mul_zero])
  intro s j
  have v := d.gain_early u j p
  apply le_trans _ v
  change |e*((d.ray p).x s*d.amp p s)| ≤ _
  have w : |(d.ray p).x s| ≤ Real.sqrt ((d.ray p).mass s) := by
    rw [(d.ray p).mass_sq]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      (by rw [sq_abs];nlinarith [sq_nonneg ((d.ray p).y s)])
  rw [abs_mul,abs_mul,abs_of_pos u,abs_of_pos (d.amp_pos _ _),gain,mul_comm _ (d.amp p s),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (d.amp_pos _ _).le) u.le

/-- For `e > 0` the clock weight `e·amp p t` (`gauges (d.first u) p`) is at most `l·d.gain e p
t`, because `1 ≤ l` and `1 ≤ l·mass`. -/
lemma gauge_le (u : 0<e) (p : P) (t : Time T) :
    (gauges (d.first u) p).w t ≤ l*d.gain e p t := by
  rw [d.gauge_eq,gain,mul_left_comm]
  exact le_mul_of_one_le_right (mul_pos u (d.amp_pos _ _)).le
    (root_reverse (d.size p).one ((d.ray p).pos t).le ((d.size p).lower t))

/-- For `e > 0`: if `d.gain e p t ≤ A` for all `t`, then the clock weight of `gauges (d.first u)
p` has sup norm at most `l·A`. -/
lemma gauge_norm (u : 0<e) (p : P) (a : ∀ t, d.gain e p t ≤ A) :
    ‖(gauges (d.first u) p).w‖ ≤ l*A := by
  have o := (d.data p).lp
  have b := (d.gain_pos u p (start ht)).trans_le (a _)
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ l*A)).mpr
  intro t
  rw [Real.norm_eq_abs,abs_of_pos ((gauges (d.first u) p).pos t)]
  exact (d.gauge_le u p t).trans (mul_le_mul_of_nonneg_left (a _) o.le)

end Beam

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The wave values for the constant cutoff `h = e`. Under `Resonance d J x n`, `Scene.TrueAt`
at `(p,t)` and `e > 0`, the `Kick` with `h = e`, `A = e·seed`, `B = e·amp`, `c` and `r` equal to
`e` times the first two components of `d.baseHit`, and `α = -torque/mass` matches the scene in
direction `n`; its pressure coefficient `Kick.q` is `d.torque J n e p t` and its strength is
`d.gain e p t`. -/
lemma Resonance.raw_match (i : Resonance d J x n) (a : (scene J C x p t).TrueAt)
    (u : 0<e) :
    let s := scene J C x p t
    let v : Kick := ⟨e,e*d.seed p t,e*d.amp p t, e*d.baseHit.1 p t, e*d.baseHit.2.1 p t,
      -(d.torque J n e p t / (d.ray p).mass t)⟩
    v.Matches s n ∧ v.q s n = d.torque J n e p t ∧ v.strength s n = d.gain e p t := by
  have q : (scene J C x p t).size n * (e*d.baseHit.2.1 p t) = e*d.seed p t := by
    rw [i.mass_eq,mul_left_comm,d.speed_base]
  have o : -((scene J C x p t).size n * -(d.torque J n e p t / (d.ray p).mass t)) =
      d.torque J n e p t := by
    rw [i.mass_eq,mul_neg,neg_neg,mul_div_cancel₀ _ ((d.ray p).pos t).ne']
  refine ⟨⟨?_,q,?_⟩,o,?_⟩
  · have m : (scene J C x p t).b n*d.baseHit.1 p t = 1*(d.amp p t-1) :=
      congrArg (fun v : Field P T => v p t) (i.toTracks.bias zero_lt_one (Step.one ht))
    dsimp only
    linear_combination e*m
  · dsimp only [Kick.q]
    rw [o,i.spin a,i.covec_eq,mul_assoc 2]
    rfl
  dsimp only [Kick.strength]
  rw [i.mass_eq,abs_of_pos (mul_pos u (d.amp_pos _ _))]
  rfl

/-- Under `Resonance d J x n`, `Scene.TrueAt` at `(p,t)` and `e > 0`: if the velocity gradient
of the scene satisfies `‖M‖ ≤ K`, then `|d.torque J n e p t| ≤ (1 + 16·T·K)·d.gain e p t`. This
is the bound `|q⁰| ≤ (1+16SW)·ηd` of the companion. -/
lemma Resonance.torque_le (i : Resonance d J x n) (a : (scene J C x p t).TrueAt)
    (u : 0<e) (m : ‖(scene J C x p t).M‖ ≤ K) :
    |d.torque J n e p t| ≤ (1+16*T*K)*d.gain e p t := by
  obtain ⟨q,h,b⟩ := i.raw_match a u
  have y := q.q_le
  rw [h,b] at y
  apply y.trans
  calc
    _ ≤ d.gain e p t + 8*(2*d.gain e p t*T)*K :=
      add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (d.seed_le u p t) (by norm_num))
        m (norm_nonneg _) (by have h' := d.gain_pos u p t;positivity))
    _ = _ := by ring

/-- Under `Resonance d J x n` and `e > 0`: where the cutoff satisfies `0 ≤ f p t`, the strength
`|B|·|k|` of the wave values `hitKick` for the cutoff `e • f` equals `f p t·d.gain e p t`. -/
lemma Resonance.strength (i : Resonance d J x n) (C : Mat P T) (u : 0<e)
    (a : 0 ≤ f p t) :
    (hitKick d J C n u (e • f) p t).strength (scene J C x p t) n = f p t*d.gain e p t := by
  rw [Kick.strength,i.mass_eq]
  change |e*f p t*d.amp p t| * _ = _
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg u.le a) (d.amp_pos _ _).le), Beam.gain]
  ring

/-- For `e > 0`: if `|f p t| ≤ 1` then the velocity amplitude `Kick.A` of the wave values
`hitKick` for the cutoff `e • f` satisfies `|A| ≤ 2·d.gain e p t·T`. -/
lemma hit_move (d : Beam ht M H l β) (J : Tensor P T) (C : Mat P T) (n : Plane) (u : 0<e)
    (a : |f p t| ≤ 1) :
    |(hitKick d J C n u (e • f) p t).A| ≤ 2*d.gain e p t*T := by
  change |e*f p t*d.seed p t| ≤ _
  rw [mul_comm e,mul_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) a).trans (d.seed_le u p t)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

/-- `Centered Γ S h`: every point of `S` lies within distance `h` of the period set, i.e. each
`p ∈ S` is `q + w` with `w ∈ Γ` and `‖q‖ ≤ h`. This is the region `𝒮_{b₀}` of the companion with
`b₀ = h`. -/
def Centered (Γ S : Set P) (h : ℝ) := ∀ p ∈ S, ∃ q w, w∈Γ ∧ ‖q‖ ≤ h ∧ p = q+w

/-- The zone estimates on a set `S` of labels (companion, "A small neighborhood in all
variables"): for the beam `d`, coefficients `J`, temperature gradient `x`, direction `n`,
amplitude `e` and tolerance `σ`, the amplitude, pitch, gain and pressure coefficient at every
label of `S` are comparable, at all times in `[0,T]`, to their values at the central label `0`. -/
structure Zone (d : Beam ht M H l β) (J : Tensor P T) (x : Vec P T) (n : Plane)
    (e σ : ℝ) (S : Set P) : Prop where
  /-- On `S` the amplitude is within a factor two of the central one: `amp p t ≤ 2·amp 0 t` and
  `amp 0 t ≤ 2·amp p t`. -/
  nearby : Beam.Control.Local d S
  /-- On `S` the pitch `β = -x·n^⊥` differs from its central value by at most `1`. -/
  pitch : ∀ p ∈ S, ∀ t, |Fiber.pitch x n p t - Fiber.pitch x n 0 t| ≤ 1
  /-- On `S` the gain is at most four times the central gain. -/
  gain : ∀ p ∈ S, ∀ t, d.gain e p t ≤ 4*d.gain e 0 t
  /-- On `S` the pressure coefficient `d.torque J n e` differs from its central value by at most
  `σ`. -/
  torque : ∀ p ∈ S, ∀ t, |d.torque J n e p t-d.torque J n e 0 t| ≤ σ

/-- Smallness of the half-width `h` of the zone, relative to the Gevrey radius `r`, under which
the zone estimates hold with tolerance `σ` (`Width.zone`). Here `A`, `R`, `K` are the sizes of
the beam control, of the coefficients, and of the central clock weight. -/
structure Width (T l A R K r e h σ : ℝ) : Prop where
  /-- The width is small enough for the comparison of amplitudes: `charge T l A / r · h ≤ 1/2`. -/
  clock : Beam.charge T l A/r*h ≤ 1/2
  /-- The change of the squared covector length is controlled: `l·(arc R·(h/r)) ≤ 1`. -/
  mass : l*(arc R*(h/r)) ≤ 1
  /-- The pitch changes by at most one: `wing R·(h/r) ≤ 1`. -/
  pitch : wing R*(h/r) ≤ 1
  /-- The pressure coefficient changes by at most `σ`: `torqueCost T l A K R e·(h/r) ≤ σ`. -/
  torque : Beam.torqueCost T l A K R e*(h/r) ≤ σ

variable {R b' σ' : ℝ}

omit [NormedSpace ℝ P] in
/-- For `e > 0`: if `amp p t ≤ 2·amp 0 t` and the squared covector lengths satisfy
`l·|mass p t - mass 0 t| ≤ 1`, then `d.gain e p t ≤ 4·d.gain e 0 t`. -/
lemma Beam.gain_le (u : 0<e) (c : d.amp p t ≤ 2*d.amp 0 t)
    (m : l * |(d.ray p).mass t-(d.ray 0).mass t| ≤ 1) :
    d.gain e p t ≤ 4*d.gain e 0 t := by
  have s := (d.ray 0).pos t
  have y := (d.data 0).lp
  have v : (d.ray p).mass t ≤ 4*(d.ray 0).mass t := by
    have z := le_of_mul_le_mul_left (m.trans ((d.size 0).lower t)) y
    linarith only [(abs_le.mp z).2,s]
  have w : Real.sqrt ((d.ray p).mass t) ≤ 2*Real.sqrt ((d.ray 0).mass t) := by
    have a := Real.sqrt_le_sqrt v
    rwa [Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 from by norm_num] at a
  unfold gain
  have j := d.amp_pos 0 t
  calc
    _ ≤ e*(2*d.amp 0 t)*(2*Real.sqrt ((d.ray 0).mass t)) := by gcongr
    _ = _ := by ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

omit [NormedSpace ℝ P] in
/-- If `Sway p r A f` and `‖p‖ ≤ b'` then `|f p t - f 0 t| ≤ A·(b'/r)` for every `t ∈ [0,T]`. -/
lemma Sway.point_le (a : Sway p r A f) (t : Time T) (i : ‖p‖ ≤ b') :
    |f p t-f 0 t| ≤ A*(b'/r) := by
  have l := a.pos
  exact (a.point t).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right i l.le) a.nn)

/-- The zone estimates hold on every sufficiently narrow neighborhood of the periods. Assume
`Width T l A R K r e b' σ'`, `Resonance d J x n`, `Sheet Γ ht J C x`, `Band ι r R J C x`, `‖n‖ ≤
R`, `d.Control r A B`, `e > 0`, sup norm of the central clock weight `t ↦ e·amp 0 t` at most
`K`, and that every point of `S` is within `b'` of `Γ` (`Centered Γ S b'`). Then `Zone d J x n e
σ' S`. All comparisons reduce to labels near zero by periodicity. -/
lemma Width.zone (q : Width T l A R K r e b' σ') (j : Resonance d J x n)
    (a : Sheet Γ ht J C x) (m : Band ι r R J C x) (b : ‖n‖ ≤ R)
    (c : d.Control r A B) (h : Centered Γ S b') (u : 0<e)
    (k : ‖(gauges (d.first u) 0).w‖ ≤ K) : Zone d J x n e σ' S := by
  have l' := (d.data 0).lp
  have p' := c.source.rad
  have nn := c.response.a.nn
  have hi (p : P) (s : ‖p‖ ≤ b') : Beam.charge T l A/r*‖p‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left s (by positivity)).trans q.clock
  have per : Recurs Γ d.coeff := by rw [j.pitchJet];exact a.rep.pitchJet a.repX n
  have y := d.amp_repeats per
  have local' : Beam.Control.Local d S := by
    apply c.localize
    intro p s
    obtain ⟨v,w,w',v',rfl⟩ := h p s
    exact ⟨v,y w w' v,hi v v'⟩
  refine ⟨local',?_,?_,?_⟩
  · intro p s t
    obtain ⟨v,w,w',v',rfl⟩ := h p s
    rw [(a.repX.pitch n) w w' v]
    exact (((m.pitch b).sup.sway v).point_le t v').trans q.pitch
  · intro p s t
    apply Beam.gain_le u (local' p s t).1
    change l * |d.coeff.2.2 p t-d.coeff.2.2 0 t| ≤ 1
    obtain ⟨v,w,w',v',rfl⟩ := h p s
    rw [per.c w w' v,j.pitchJet]
    exact (mul_le_mul_of_nonneg_left (((m.pitchJet b).c.sup.sway v).point_le t v')
      l'.le).trans q.mass
  intro p s t
  obtain ⟨v,w,w',v',rfl⟩ := h p s
  rw [(j.repeat_torque a e) w w' v]
  exact ((c.torque u k (hi v v') j m b).point_le t v').trans q.torque

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

/-- A cutoff (mask) `f` for the set `S` of labels: a field vanishing off `S`, with values in
`[0,1]` and equal to `1` at the central label `0`, at every time. -/
structure Mask (S : Set P) (f : Field P T) : Prop where
  /-- `f` vanishes at every label outside `S`. -/
  support : Inside S f
  /-- `f` is nonnegative. -/
  nn : ∀ p t, 0 ≤ f p t
  /-- `f` is at most `1`. -/
  le : ∀ p t, f p t ≤ 1
  /-- `f` equals `1` at the central label `0` at every time. -/
  one : ∀ t, f 0 t = 1

namespace Mask
omit [NormedSpace ℝ P]
variable (a' : Mask S f)

include a' in
/-- A mask satisfies `|f p t| ≤ 1` everywhere. -/
lemma abs_le (p : P) (t : Time T) : |f p t| ≤ 1 :=
  (abs_of_nonneg (a'.nn p t)).le.trans (a'.le p t)

/-- If `Mask S f`, `0 ≤ c`, and `b ≤ c` whenever `p ∈ S`, then `f p t·b ≤ c` (for any `p`, `t`). -/
lemma bound (a' : Mask S f) {b c : ℝ} (z : 0 ≤ c) (h : p∈S → b ≤ c) :
    f p t*b ≤ c := by
  by_cases s : p∈S
  · exact (mul_le_mul_of_nonneg_left (h s) (a'.nn p t)).trans
      (mul_le_of_le_one_left z (a'.le p t))
  rw [a'.support p s,_root_.zero_apply,zero_mul]
  exact z

/-- If `Mask S f`, `0 ≤ c`, and `|b| ≤ c` whenever `p ∈ S`, then `|f p t·b| ≤ c` (for any `p`,
`t`). -/
lemma abs_bound (a' : Mask S f) {b c : ℝ} (z : 0 ≤ c) (h : p∈S → |b| ≤ c) :
    |f p t*b| ≤ c := by
  rw [abs_mul,abs_of_nonneg (a'.nn _ _)]
  exact a'.bound z h

end Mask

namespace Zone
omit [NormedSpace ℝ P]
variable (a' : Zone d J x n e σ' S) (hm : Mask S f)
include a' hm

/-- Under `Zone d J x n e σ' S`, `Mask S f`, `Resonance d J x n` and `e > 0`, the strength of
the wave values `hitKick` for the cutoff `e • f` is at most four times the central gain,
`4·d.gain e 0 t`, at every label and time. -/
lemma strength (i : Resonance d J x n) (u : 0<e) (C : Mat P T) (p : P) (t : Time T) :
    (hitKick d J C n u (e • f) p t).strength (scene J C x p t) n ≤ 4*d.gain e 0 t := by
  rw [i.strength C u (hm.nn _ _)]
  have h := d.gain_pos u 0 t
  exact hm.bound (by positivity) (fun m => a'.gain p m t)

/-- Under `Zone d J x n e σ' S`, `Mask S f` and `e > 0`, the velocity amplitude `Kick.A` of the
wave values `hitKick` for the cutoff `e • f` satisfies `|A| ≤ 8·d.gain e 0 t·T` at every label
and time. -/
lemma velocity (u : 0<e) (C : Mat P T) (p : P) (t : Time T) :
    |(hitKick d J C n u (e • f) p t).A| ≤ 8*d.gain e 0 t*T := by
  have h := d.gain_pos u 0 t
  change |e*f p t*d.seed p t| ≤ _
  rw [mul_comm e,mul_assoc]
  apply hm.abs_bound (by positivity)
  intro m
  linarith only [d.seed_le u p t,mul_le_mul_of_nonneg_right (a'.gain p m t) ht.le]

/-- Under `Zone d J x n e σ' S`, `Mask S f`, `Resonance d J x n`, `e > 0`, `f` time-independent,
`Scene.TrueAt` at `(p,t)` and matching wave values: if `0 ≤ σ'` and the central pressure
coefficient satisfies `d.torque J n e 0 t ≤ σ'`, then the pressure coefficient `Kick.q` for the
cutoff `e • f` is at most `2σ'` (an upper bound only). -/
lemma stress (i : Resonance d J x n) (u : 0<e) (z : Step ht f 0)
    (s' : (scene J C x p t).TrueAt)
    (m : (hitKick d J C n u (e • f) p t).Matches (scene J C x p t) n)
    (o : 0≤σ') (h : d.torque J n e 0 t ≤ σ') :
    (hitKick d J C n u (e • f) p t).q (scene J C x p t) n ≤ 2*σ' := by
  rw [i.value_torque s' u z m]
  apply hm.bound (by positivity)
  intro v
  linarith only [h,(abs_le.mp (a'.torque p v t)).2]

end Zone

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {v : Kick} {s y w : Scene} {n : Plane} {G W σ T z L D ε : ℝ}

/-- The bound `P_c = 4G + 8·(8·G·T)·W` for the absolute value of the pressure coefficient, where
`G` bounds the central gain, `W` the velocity gradient and `T` is the time length
(`Safety.torque`). -/
def pressureCost (G W T : ℝ) := 4*G+8*(8*G*T)*W

/-- The uniform bounds on the wave values `v` at one point, relative to the scene `s` and
direction `n`, with central gain `G`, time length `T` and tolerance `σ` (companion, "Uniform
costs after the correction"). -/
structure Safety (v : Kick) (s : Scene) (n : Plane) (G T σ : ℝ) : Prop where
  /-- The wave values match the scene (`Kick.Matches`). -/
  matchK : v.Matches s n
  /-- The strength `|B|·|k|` is at most `4G`. -/
  heat : v.strength s n ≤ 4*G
  /-- The velocity amplitude satisfies `|A| ≤ 8·G·T`. -/
  speed : |v.A| ≤ 8*G*T
  /-- The pressure coefficient is at most `2σ` (one-sided). -/
  pressure : v.q s n ≤ 2*σ

/-- `Slope z L`: an almost nonnegative slope value, `-L ≤ z ≤ 1` with `0 ≤ L ≤ 1`. It is used
for the derivative of the profile in the new angle. -/
structure Slope (z L : ℝ) : Prop where
  /-- The bound `L` on the negative part is nonnegative. -/
  nn : 0≤L
  /-- `z` is at least `-L`. -/
  low : -L ≤ z
  /-- `z` is at most `1`. -/
  high : z ≤ 1
  /-- `L` is at most `1`. -/
  small : L ≤ 1

/-- A slope value satisfies `|z| ≤ 1`. -/
lemma Slope.abs (i : Slope z L) : |z| ≤ 1 :=
  abs_le.mpr ⟨(neg_le_neg i.small).trans i.low,i.high⟩

/-- One-sided product bound: if `Slope z L`, `0 ≤ σ`, `q ≤ 2σ` and `L·|q| ≤ σ`, then `z·q ≤ 2σ`.
For `q ≥ 0` use `z ≤ 1`; for `q < 0` use `z ≥ -L`. -/
lemma Slope.one_sided (i : Slope z L) (a : 0 ≤ σ) {q : ℝ} (p : q ≤ 2*σ)
    (t : L * |q| ≤ σ) : z*q ≤ 2*σ := by
  rcases le_total q 0 with h|h
  · rw [abs_of_nonpos h] at t
    linarith only [t,mul_le_mul_of_nonpos_right i.low h,a]
  exact (mul_le_of_le_one_left h i.high).trans p

namespace Safety
variable (b : Safety v s n G T σ)

/-- Under `Safety v s n G T σ`, if the velocity gradient of the scene satisfies `‖s.M‖ ≤ W` then
`|v.q s n| ≤ pressureCost G W T`. -/
lemma torque (b : Safety v s n G T σ) (m : ‖s.M‖ ≤ W) :
    |v.q s n| ≤ pressureCost G W T := by
  have j := (abs_nonneg _).trans b.speed
  exact b.matchK.q_le.trans (add_le_add b.heat (mul_le_mul
    (mul_le_mul_of_nonneg_left b.speed (by norm_num)) m (norm_nonneg _) (by positivity)))

/-- The principal lower bound for the pressure. Under `Safety v s n G T σ`, if `y` is the scene
updated by the wave with slope `z` (`v.Update s y n z`), `Slope z L`, `0 ≤ σ`, `‖s.M‖ ≤ W`,
`L·pressureCost G W T ≤ σ` and the quadratic form of `s.Q` is bounded below by `-H` (`Lower H
s.Q`), then that of `y.Q` is bounded below by `-(H + 2σ)`. -/
lemma lower (b : Safety v s n G T σ) (a : v.Update s y n z)
    (i : Slope z L) (o : 0≤σ) (m : ‖s.M‖ ≤ W)
    (p : L*pressureCost G W T ≤ σ) {H : ℝ} (h : Lower H s.Q) :
    Lower (H+2*σ) y.Q :=
  a.lower h (i.one_sided o b.pressure
    ((mul_le_mul_of_nonneg_left (b.torque m) i.nn).trans p)) (by positivity)

/-- Principal changes at one point. Under `Safety v s n G T σ`, `v.Update s y n z`, `Slope z L`
and `‖s.M‖ ≤ W`: `‖y.M - s.M‖ ≤ 8·G·T`, `‖y.Q - s.Q‖ ≤ pressureCost G W T` and `‖y.g - s.g‖ ≤
4G`, for the velocity gradient `M`, pressure tensor `Q` and temperature gradient `g`. -/
lemma eff (b : Safety v s n G T σ) (a : v.Update s y n z)
    (i : Slope z L) (m : ‖s.M‖ ≤ W) :
    ‖y.M-s.M‖ ≤ 8*G*T ∧ ‖y.Q-s.Q‖ ≤ pressureCost G W T ∧ ‖y.g-s.g‖ ≤ 4*G := by
  have h : 0 ≤ v.strength s n := by unfold Kick.strength;positivity
  exact ⟨(a.velocity b.matchK).trans ((mul_le_of_le_one_left (abs_nonneg _) i.abs).trans b.speed),
    a.pressure.trans ((mul_le_of_le_one_left (abs_nonneg _) i.abs).trans (b.torque m)),
    a.heat.trans ((mul_le_of_le_one_left h i.abs).trans b.heat)⟩

/-- If the wave values match the scene and the velocity amplitude vanishes, `v.A = 0`, then the
update leaves the velocity gradient unchanged: `y.M = s.M`. -/
lemma skip (a : v.Update s y n z) (m : v.Matches s n) (h : v.A = 0) :
    y.M=s.M := by
  have q := a.velocity m
  rw [h,abs_zero,mul_zero] at q
  exact sub_eq_zero.mp (norm_le_zero_iff.mp q)

end Safety

/-- Triangle inequality in a normed group: `‖y - x‖ ≤ A` and `‖z - y‖ ≤ B` give `‖z - x‖ ≤ A +
B`. This is Mathlib's `norm_sub_le_norm_sub_add_norm_sub` with the two bounds substituted. -/
lemma shift_cost {E : Type*} [NormedAddCommGroup E] {x y z : E} {A B : ℝ}
    (a : ‖y-x‖ ≤ A) (b : ‖z-y‖ ≤ B) : ‖z-x‖ ≤ A+B :=
  (norm_sub_le_norm_sub_add_norm_sub z y x).trans (by linarith)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

omit [NormedSpace ℝ P]
variable {G' L' : ℝ} {s' : Scene} {α : ℝ} {u' : 0<e}

omit [NormedAddCommGroup P] in
/-- At the initial time the velocity amplitude `Kick.A` of the wave values `hitKick` vanishes,
for every cutoff `h` and label `p`, because `d.seed` vanishes at time `0`. -/
lemma hit_initial (d : Beam ht M H l β) (J : Tensor P T) (C : Mat P T) (n : Plane)
    (u : 0<e) (h : Field P T) (p : P) : (hitKick d J C n u h p (start ht)).A = 0 := by
  change h p (start ht)*d.seed p (start ht) = _
  rw [d.seed_gone p,mul_zero]

omit [NormedAddCommGroup P] in
/-- For `e > 0` and a time-independent `f`: where `f p t = 0`, the coefficient `Kick.c` of the
wave values `hitKick` for the cutoff `e • f` vanishes. -/
lemma hit_inactive (d : Beam ht M H l β) (J : Tensor P T) (C : Mat P T) (n : Plane)
    (u : 0<e) (zf : Step ht f 0) (i : f p t = 0) :
    (hitKick d J C n u (e • f) p t).c = 0 := by
  have h : (d.hit u (e • f)).1 p t = (e*f p t)*d.baseHit.1 p t :=
    congrArg (fun j : Jet P T => j.1 p t) (d.hit_mark (zf.scaled e) u)
  rw [i,mul_zero,zero_mul] at h
  exact h

namespace Zone
variable (a' : Zone d J x n e σ' S) (hm : Mask S f) (jr : Resonance d J x n)
  (st : (scene J C x p t).TrueAt) (zf : Step ht f 0)
  (m : (hitKick d J C n u' (e • f) p t).Matches (scene J C x p t) n)
include a' hm jr zf m

include st in
/-- Under `Zone d J x n e σ' S`, `Mask S f`, `Resonance d J x n`, `f` time-independent,
`Scene.TrueAt` at `(p,t)` and matching wave values for the cutoff `e • f`: if the central gain
satisfies `d.gain e 0 t ≤ G'`, `0 ≤ σ'` and `d.torque J n e 0 t ≤ σ'`, then the wave values
satisfy `Safety` with constants `G'`, `T`, `σ'`. -/
lemma safe (h : d.gain e 0 t ≤ G') (o : 0≤σ') (l : d.torque J n e 0 t ≤ σ') :
    Safety (hitKick d J C n u' (e • f) p t) (scene J C x p t) n G' T σ' :=
  ⟨m,(a'.strength hm jr u' C p t).trans (mul_le_mul_of_nonneg_left h (by norm_num)),
    (a'.velocity hm u' C p t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) ht.le),
    a'.stress hm jr u' zf st m o l⟩

/-- Change of the frame. Under `Zone d J x n e σ' S`, `Mask S f`, `Resonance d J x n`, `f`
time-independent and matching wave values for the cutoff `e • f` at `(p,t)`: if `s'` is the
update of the scene with slope `α`, `|α| ≤ 1`, `d.gain e 0 t ≤ G'`, the central pitch satisfies
`2 ≤ β 0`, and `e·‖k‖ ≤ 1` for the covector `k` of the scene in direction `n`, then `‖s'.F - F‖
≤ (4G' + 1)·‖n‖`. Off `S` the frame does not change. -/
lemma deformation
    (a : (hitKick d J C n u' (e • f) p t).Update (scene J C x p t) s' n α)
    (o : |α| ≤ 1) (hh : d.gain e 0 t ≤ G') (c : 2 ≤ β 0)
    (g : e*‖(scene J C x p t).k n‖ ≤ 1) :
    ‖s'.F-(scene J C x p t).F‖ ≤ (4*G'+1)*‖n‖ := by
  have y := (d.gain_pos u' 0 t).trans_le hh
  by_cases i : p∈S
  · have k : 1 ≤ (scene J C x p t).b n := by
      have l : Fiber.pitch x n 0 t = β 0 := jr.beta_eq C 0 t
      change 1 ≤ Fiber.pitch x n p t
      linarith only [l,c,(abs_le.mp (a'.pitch p i t)).1]
    apply (a.deformation m k).trans
    have b := (a'.strength hm jr u' C p t).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    have l : |(hitKick d J C n u' (e • f) p t).h| ≤ e := by
      change |e*f p t| ≤ e
      rw [abs_mul,abs_of_pos u']
      exact mul_le_of_le_one_right u'.le (hm.abs_le p t)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (mul_le_of_le_one_left (by unfold Kick.strength; positivity) o)
    exact add_le_add b ((mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans g)
  have e' := hit_inactive d J C n u' zf (show f p t=0 from by rw [hm.support p i]; rfl)
  rw [a.frame,e',mul_zero,zero_byScalar]
  have u : outer (0:Plane) n=0 := by simp [outer]
  rw [u,add_zero,sub_self,norm_zero]
  positivity

end Zone

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

/-- Resetting a multiplier bound at a smaller radius: if `Mult ι r A f`, `0 < s ≤ r`, `0 < T`
and `|f p t| ≤ B` at every label and time, then `Mult ι s (B + s/r·A) f`. The positive orders gain
the factor `s/r` and order zero is bounded by `B`. -/
lemma Mult.reset (a : Mult ι r A f) (hs : 0<s) (h : s≤r) (ht : 0<T)
    (b : ∀ p t, |f p t| ≤ B) : Mult ι s (B+s/r*A) f := by
  have j : 0 ≤ B := (abs_nonneg _).trans (b 0 (start ht))
  exact ⟨(a.sup.high.shrink hs h).full (fun p => (ContinuousMap.norm_le _ j).mpr (b p)),a.path⟩

/-- `Mult.reset` for both components of a vector field: `Uniform ι r A x`, `0 < s ≤ r`, `0 < T`
and `‖(x₁ p t, x₂ p t)‖ ≤ B` everywhere (sup norm on `ℝ × ℝ`) give `Uniform ι s (B + s/r·A) x`. -/
lemma Uniform.reset (a : Uniform ι r A x) (hs : 0<s) (h : s≤r) (ht : 0<T)
    (b : ∀ p t, ‖Fiber.spot x p t‖ ≤ B) : Uniform ι s (B+s/r*A) x :=
  ⟨a.x.reset hs h ht (fun p t => (abs_fst _).trans (b p t)),
    a.y.reset hs h ht (fun p t => (abs_snd _).trans (b p t))⟩

/-- `Mult.reset` for the four entries of a matrix field: `MatrixBound ι r A F`, `0 < s ≤ r`,
`0 < T` and entrywise sup norm of `F p t` at most `B` everywhere give
`MatrixBound ι s (B + s/r·A) F`. -/
lemma MatrixBound.reset (a : MatrixBound ι r A F) (hs : 0<s) (h : s≤r) (ht : 0<T)
    (b : ∀ p t, ‖Fiber.entries F p t‖ ≤ B) : MatrixBound ι s (B+s/r*A) F :=
  ⟨Uniform.reset (x:=F.1) a.x hs h ht (fun p t => (le_max_left _ _).trans (b p t)),
    Uniform.reset (x:=F.2) a.y hs h ht (fun p t => (le_max_right _ _).trans (b p t))⟩

/-- Resetting the multiplier bounds of all material coefficients: if `Band ι r A J C x`,
`0 < s ≤ r`, `0 < T` and every scene `scene J C x p t` has all five entries of sup norm at most `B`
(`Scene.Size`), then `Band ι s (B + s/r·A) J C x`. This is the common bound `B + (s/r)·A` of the
companion ("Recovering bounds for the next solution"). -/
lemma Band.reset (a : Band ι r A J C x) (hs : 0<s) (h : s≤r) (ht : 0<T)
    (b : ∀ p t, (Fiber.scene J C x p t).Size B) : Band ι s (B+s/r*A) J C x :=
  ⟨⟨a.flow.a.reset hs h ht (fun p t => (b p t).flow),
    a.flow.b.reset hs h ht (fun p t => (b p t).vel),
    a.flow.c.reset hs h ht (fun p t => (b p t).acc)⟩,
    a.net.reset hs h ht (fun p t => (b p t).net),
    a.heat.reset hs h ht (fun p t => (b p t).heat)⟩

/-- An exact material solution together with the bounds the next step needs: temperature `θ` and
body `X` (displacement with its first two time derivatives) on the label space `P`, embedding
`ι` of the physical plane, period set `Γ`, mesh exponent `i` (the number of angles inserted so
far), Gevrey radius `r ≤ 1` and common size `A` for the energy and multiplier bounds. -/
structure Material (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (i : ℕ)
    (r A : ℝ) (θ : Field P T) (X : Body P T) : Prop where
  /-- `(θ, X)` solves the material equations exactly and is `Γ`-periodic (`Exact`). -/
  exactPath : Exact ι Γ ht θ X
  /-- The temperature `θ` is independent of time. -/
  steady : Step ht θ 0
  /-- `Γ` is a mesh for `ι` of exponent `i`. -/
  mesh : Mesh ι Γ i
  /-- The three components of the body have energy bounds of radius `r` and size `A`. -/
  energy : BodyEnergy ι r A X
  /-- The temperature has an energy bound of radius `r` and size `A`. -/
  heat : Energy ι r A θ
  /-- The material coefficients (frames, net acceleration gradient, temperature gradient) have
  multiplier bounds of radius `r` and size `A`. -/
  stored : Stored ι r A θ X
  /-- The radius is at most `1`. -/
  rad : r ≤ 1

namespace Material
variable {i : ℕ} (q' : Material ι Γ ht i r A θ X)
/-- A `Material` solution of radius `r` is also one of every smaller radius `0 < s ≤ r`, with
the same size. -/
lemma shrink (a : Material ι Γ ht i r A θ X) (m : 0<s) (y : s≤r) :
    Material ι Γ ht i s A θ X :=
  ⟨a.exactPath,a.steady,a.mesh,a.energy.shrink m y,a.heat.shrink m y,
    a.stored.shrink m y,y.trans a.rad⟩

/-- A `Material` solution of size `A` is also one of every larger size `B ≥ A`. -/
lemma mono (a : Material ι Γ ht i r A θ X) (m : A≤B) :
    Material ι Γ ht i r B θ X :=
  ⟨a.exactPath,a.steady,a.mesh,a.energy.mono m,a.heat.mono m,a.stored.mono m,a.rad⟩

include q'
/-- The radius of a `Material` solution is positive. -/
lemma pos : 0<r := q'.heat.rad
/-- The size of a `Material` solution is nonnegative. -/
lemma nn : 0≤A := q'.heat.nn
/-- The coefficients of a `Material` solution, `J = frames ι X`, `C = D ι (net θ X)` and `x =
grad ι θ`, satisfy the structural identities `Sheet Γ ht J C x`. -/
lemma sheet : Sheet Γ ht (frames ι X) (D ι (net θ X)) (grad ι θ) :=
  q'.exactPath.sheet q'.energy.nice q'.heat.smooth q'.steady
/-- For a `Material` solution the pressure tensor is symmetric: the frame and `D ι (net θ X)`
are `aligned`. -/
lemma sym : aligned (frame ι X.1) (D ι (net θ X)) :=
  q'.exactPath.aligned q'.stored q'.energy q'.heat
/-- At every label `p` and time `t` the scene `atPath ι θ X p t` of a `Material` solution
satisfies the material identities `Scene.TrueAt` (unit determinant, acceleration law, symmetry). -/
lemma trueAt (p : P) (t : Time T) : (atPath ι θ X p t).TrueAt :=
  q'.sheet.trueAt q'.sym p t

end Material

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- If `det F = 1` then `(V·cof F)·F = V`, i.e. `product (spatial F V) F = V`: the passage to
spatial components is undone by multiplying by the frame. -/
lemma spatial_back {F : Quad ℝ} (j : det F = 1) (V : Quad ℝ) :
    product (spatial F V) F = V := by
  apply Prod.ext
  · exact covec_pull j V.1
  exact covec_pull j V.2

namespace Scene

/-- Bounds on the spatial quantities of a scene: frame `‖F‖ ≤ D`, and velocity gradient `M`,
pressure tensor `Q` and temperature gradient `g` at most `W` (sup norm of the entries). -/
structure RealSize (s : Scene) (D W : ℝ) : Prop where
  /-- The frame satisfies `‖F‖ ≤ D`. -/
  frame : ‖s.F‖ ≤ D
  /-- The velocity gradient satisfies `‖M‖ ≤ W`. -/
  speed : ‖s.M‖ ≤ W
  /-- The pressure tensor satisfies `‖Q‖ ≤ W`. -/
  pressure : ‖s.Q‖ ≤ W
  /-- The spatial temperature gradient satisfies `‖g‖ ≤ W`. -/
  heat : ‖s.g‖ ≤ W

/-- The constant `D + 4·W·D` bounding all five material coefficients of a scene with `RealSize D
W`. -/
def rebuilt (D W : ℝ) := D+4*W*D

variable {s : Scene} {D W : ℝ}

/-- Return to material coordinates: a scene with spatial bounds `RealSize D W` that satisfies
the material identities `Scene.TrueAt` has all five material coefficients bounded by `rebuilt D
W = D + 4·W·D` (`Scene.Size`). The proof uses `det F = 1` and the acceleration law. -/
lemma RealSize.recover (a : s.RealSize D W) (j : s.TrueAt) : s.Size (rebuilt D W) := by
  have i := (norm_nonneg _).trans a.frame
  have m := (norm_nonneg _).trans a.speed
  have h : ‖s.x‖ ≤ 2*W*D := by
    have p : s.x = times (turn s.F) s.g := (covec_pull j.det s.x).symm
    rw [p]
    exact (times_le _ _).trans (by
      rw [turn_norm,mul_right_comm]
      gcongr
      · exact a.heat
      · exact a.frame)
  have b {G : Quad ℝ} (e : ‖spatial s.F G‖ ≤ W) : ‖G‖ ≤ 2*W*D := by
    have w := norm_product (spatial s.F G) s.F
    rw [spatial_back j.det] at w
    exact w.trans (by gcongr;exact a.frame)
  have c := b a.pressure
  have r : 2*W*D ≤ rebuilt D W := by unfold rebuilt;nlinarith
  refine ⟨a.frame.trans (le_add_of_nonneg_right (by positivity)),(b a.speed).trans r,?_,
    c.trans r,h.trans r⟩
  rw [sub_eq_iff_eq_add.mp j.law]
  have l : ‖((0,s.x):Quad ℝ)‖ ≤ 2*W*D :=
    max_le (by simp only [norm_zero];positivity) h
  exact (norm_add_le _ _).trans ((add_le_add l c).trans (by unfold rebuilt;linarith))

end Scene

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Signal

variable {u' : Signal P T} {ε : ℝ} {i' : ℕ}
  {a' : u'.Flight ι Γ ht θ X n S ρ r A R K i'} {q' : Fit r A R K i' δ M ε}

/-- The increment `|δ|·A³ + 2·(zCost K·load r R A δ)` of the energy bounds in one insertion
step: the first term is the inserted wave, the second the full Newton correction. -/
def added (r R A K δ : ℝ) := |δ| *(A*(A*A)) + 2*(zCost K*load r R A δ)

/-- Energy bounds after an insertion. Given `Arrival a' q' Q` for a flight with constants `r`,
`A`, `R`, `K`, energy bounds of radius `r` and size `B` for the old body `X` and temperature
`θ`, and `0 < s ≤ landing r K`, the new body `Q` and the new temperature `u'.temp θ δ` have
energy bounds of radius `s` and size `B + added r R A K δ` for the embedding `tower ι n δ`. -/
lemma Arrival.energyBounds (a : Arrival a' q' Q) (x : BodyEnergy ι r B X) (y : Energy ι r B θ)
    (l : 0<s) (k : s≤landing r K) :
    BodyEnergy (tower ι n δ) s (B+added r R A K δ) Q ∧
    Energy (tower ι n δ) s (B+added r R A K δ) (u'.temp θ δ) := by
  have o : 1 ≤ K := le_trans (by norm_num) a'.admissible.start
  have i := a'.pos
  have r' := (k.trans (landing_le i o)).trans (half_le_self i.le)
  have b : Tile (tower ι n δ) (tube S) A := a'.tile.more _
  have h : BodyEnergy (tower ι n δ) r (B+ |δ| *(A*(A*A))) (u'.path X δ) :=
    (x.up _).add ((a'.main.size.y.energy b a'.clock).scale δ)
  have m : Energy (tower ι n δ) r (B+ |δ| *(A*(A*A))) (u'.temp θ δ) :=
    (y.up _).add ((a'.main.size.heat.energy b a'.clock).scale δ)
  have c : BodyEnergy (tower ι n δ) (limitRadius (r/2) K) (2*(zCost K*load r R A δ))
      (Q-u'.path X δ) := a.correction.energy
  have t : s ≤ limitRadius (r/2) K := k.trans ((half_le_self (exitRadius_pos
    (half_pos i) o).le).trans (exitRadius_lt (half_pos i) o).le)
  have e := (h.shrink l r').add (c.shrink l t)
  rw [add_sub_cancel,add_assoc] at e
  exact ⟨e,(m.shrink l r').mono (add_le_add_right (le_add_of_nonneg_right c.a.x.nn) _)⟩

/-- The arrival of an insertion is a `Material` solution for the next step. Assume `Arrival a'
q' Q`, energy bounds of radius `r` and size `B` for the old `X` and `θ`, `0 < s ≤ landing r K`,
`B + added r R A K δ ≤ N`, that the new scenes satisfy `RealSize D W` at every point, and
`rebuilt D W + s/landing r K·(principal A + discrepancy r R A K M δ i') ≤ N`. Then `(u'.temp θ
δ, Q)` is `Material` for the embedding `tower ι n δ`, periods `nextPeriods Γ`, mesh exponent
`i' + 1`, radius `s` and size `N`. -/
lemma Arrival.material (a : Arrival a' q' Q) (x : BodyEnergy ι r B X) (y : Energy ι r B θ)
    (l : 0<s) (k : s≤landing r K) (nrg : B+added r R A K δ ≤ N)
    {D W : ℝ} (sz : ∀ p t, (atPath (tower ι n δ) (u'.temp θ δ) Q p t).RealSize D W)
    (cap : Scene.rebuilt D W + s/landing r K * (principal A+discrepancy r R A K M δ i') ≤ N) :
    Material (tower ι n δ) (nextPeriods Γ) ht (i'+1) s N (u'.temp θ δ) Q := by
  have b := a.energyBounds x y l k
  obtain ⟨_,y'⟩ := a.energy
  obtain ⟨_,h⟩ := a.heat
  have c := a.exactPath.trueAt a.stored y' h a.frozen
  have o : 1 ≤ K := le_trans (by norm_num) a'.admissible.start
  exact ⟨a.exactPath,a.frozen,a'.mesh.more _,b.1.mono nrg,b.2.mono nrg,
    (a.stored.reset l k ht (fun p t => (sz p t).recover (c p t))).mono cap,
    ((k.trans (landing_le a'.pos o)).trans (half_le_self a'.pos.le)).trans a'.rad⟩

end Signal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

/-- A tiling bound `Tile ι S A` remains true for every larger constant `B ≥ A`. -/
lemma Tile.mono (k : Tile ι S A) (a : A ≤ B) : Tile ι S B := by
  intro p
  obtain ⟨w,t,l,h⟩ := k p
  exact ⟨w,t,l.trans a,h⟩

/-- The data of one localized insertion step, before the wave is inserted: a `Material` solution
`(θ, X)`, the beam `d` in direction `n` with amplitude `e > 0`, the mask `f` supported in `S`,
and the profile `u` with primitive `v` in the new angle, together with the zone estimates with
tolerance `σ` and the bound `L` on the negative part of the slope `dz u`. Here `r` is the Gevrey
radius, `A` the size of the solution and `N` the size of the mask and profile. -/
structure Sprout (d : Beam ht M H l β) (ι : Hom Plane P) (Γ : Set P)
    (θ : Field P T) (X : Body P T) (n : Plane) (w : 0<e) (f : Field P T)
    (u v : Field (P × ℝ) T) (S : Set P) (r A N : ℝ) (i : ℕ) (σ L : ℝ) : Prop where
  /-- The current solution is `Material` with mesh exponent `i`, radius `r` and size `A`. -/
  base : Material ι Γ ht i r A θ X
  /-- The ingredients of the wave (`Ingredients`): resonance of the beam with the solution,
  bounds of size `A` for `n` and the clock, the mask and profile bounds of size `N`. -/
  ing : Ingredients d ι Γ θ X n w f u v S r A N
  /-- `f` is a mask for `S`. -/
  mask : Mask S f
  /-- `Tile ι S A`: the part of each fibre `q + ι(ℝ²)` lying in `S` is contained in the image of a
  compact set of square-root area at most `A`, locally uniformly in the base point `q`. -/
  tile : Tile ι S A
  /-- The zone estimates hold on `S` with tolerance `σ`. -/
  zone : Zone d (frames ι X) (grad ι θ) n e σ S
  /-- The tolerance `σ` is nonnegative. -/
  nn : 0≤σ
  /-- The slope `dz u` of the profile in the new angle takes values in `[-L, 1]`, with `0 ≤ L ≤
  1`. -/
  slope : ∀ p t, Slope (dz u p t) L
  /-- At the central label the slope `dz u` equals `1` at every time. -/
  axis : ∀ t, dz u 0 t = 1
  /-- The central pressure coefficient is at most `σ` at every time. -/
  signed : ∀ t, d.torque (frames ι X) n e 0 t ≤ σ

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')

include sh
/-- At every point `p` of the extended label space `P × ℝ` and time `t`, the wave values
`launchKick` at the base label `p.1` satisfy `Safety` relative to the old scene, with `G` the
central gain `d.gain e 0 t`, and the principal scene of the inserted wave (`atStar`) is the
update of the old scene by these values with slope `dz u p t`. -/
lemma effects (p : P × ℝ) (t : Time T) :
    let j := launchKick d ι θ X n u' f p.1 t
    let s := atPath ι θ X p.1 t
    let y := (sound d ι θ X n u' f u v).atStar ι θ X n p t
    Safety j s n (d.gain e 0 t) T σ' ∧ j.Update s y n (dz u p t) := by
  have b := sh.base
  have q := sh.ing.update b.stored b.exactPath b.energy b.heat b.steady p t
  exact ⟨sh.zone.safe sh.mask sh.ing.res (b.trueAt p.1 t) sh.ing.steady q.1
    le_rfl sh.nn (sh.signed t),q.2⟩

/-- The principal frame of the inserted wave has determinant `1` at every point and time. -/
lemma det (p : P × ℝ) (t : Time T) :
    Fiber.det ((sound d ι θ X n u' f u v).atStar ι θ X n p t).F = 1 :=
  (sh.effects p t).2.det

/-- Principal lower bound for the pressure. If the central gain is at most `G` at all times, the
old velocity gradient satisfies `‖M‖ ≤ W` and the old pressure tensor has quadratic form bounded
below by `-H'` everywhere, and `L'·pressureCost G W T ≤ σ'`, then the principal pressure tensor
of the inserted wave has quadratic form bounded below by `-(H' + 2σ')` everywhere. -/
lemma pressure {G W H' : ℝ}
    (a : ∀ t, d.gain e 0 t ≤ G) (b : ∀ p t, ‖(atPath ι θ X p t).M‖ ≤ W)
    (c : ∀ p t, Lower H' (atPath ι θ X p t).Q)
    (k : L'*pressureCost G W T ≤ σ') (p : P × ℝ) (t : Time T) :
    Lower (H'+2*σ') ((sound d ι θ X n u' f u v).atStar ι θ X n p t).Q := by
  obtain ⟨m,j⟩ := sh.effects p t
  have h := sh.slope p t
  have z := (norm_nonneg _).trans (b p.1 t)
  have q : L'*pressureCost (d.gain e 0 t) W T ≤ σ' := by
    apply le_trans _ k
    have o := h.nn
    unfold pressureCost
    gcongr <;> exact a _
  exact m.lower j h sh.nn (b p.1 t) q (c p.1 t)

end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
variable {G' W' H' D' ε : ℝ}

open Signal

/-- The numerical conditions under which a `Sprout` gives an admissible `Flight`: `A`, `N` are
the sizes of the sprout, `B`, `K` those of the flight, `G`, `W`, `H` bound the central gain, the
old velocity gradient and the old pressure from below, and `σ`, `L` are the tolerance and the
slope bound. -/
structure Terms (T l A N B K G W H σ L : ℝ) : Prop where
  /-- The flight size dominates the old size: `A ≤ B`. -/
  prev : A ≤ B
  /-- The flight size dominates the size of the wave: `soundCost T l A N ≤ B`. -/
  price : soundCost T l A N ≤ B
  /-- The negative part of the slope is small: `L·pressureCost G W T ≤ σ`. -/
  bound : L*pressureCost G W T ≤ σ
  /-- `2 ≤ K`. -/
  constant : 2 ≤ K
  /-- `4·T ≤ K`. -/
  span : 4*T ≤ K
  /-- `1 ≤ K·T`. -/
  inv : 1 ≤ K*T
  /-- The principal frame is controlled by `K`: `8·(principal B)² ≤ (K/2/2)²`. -/
  profile : 8*(principal B)^2 ≤ (K/2/2)^2
  /-- The pressure condition of the insertion theorem: `2·(2T)²·(H + 2σ) ≤ 1`. -/
  cushion : 2*(2*T)^2*(H+2*σ) ≤ 1

include sh
/-- The localized wave is an admissible input of the insertion theorem. If the central gain is
at most `G'` at all times, the old scenes satisfy `‖M‖ ≤ W'` and `Lower H' Q` everywhere, `‖ι‖ ≤
R` and `Terms T l A N B K G' W' H' σ' L'` holds, then `sound d ι θ X n u' f u v` is a `Flight`
over the old solution with clock `gauges (d.first u') 0` and constants `r`, `B`, `R`, `K`. -/
lemma flight
    (a : ∀ t, d.gain e 0 t ≤ G') (b : ∀ p t, ‖(atPath ι θ X p t).M‖ ≤ W')
    (c : ∀ p t, Lower H' (atPath ι θ X p t).Q) (y : ‖ι‖ ≤ R)
    (k : Terms T l A N B K G' W' H' σ' L') :
    (sound d ι θ X n u' f u v).Flight ι Γ ht θ X n S (gauges (d.first u') 0) r B R K i' := by
  have g := sh.ing
  have o := sh.base
  have m := (g.main o.stored).mono k.price
  have d' := g.dir.trans k.prev
  have t := sh.tile.mono k.prev
  have z := g.gauge.trans k.prev
  have l := o.stored.mono k.prev
  have j : (sound d ι θ X n u' f u v).Star ι n 1 θ X r (principal B) := m.star l t z d' 1
  exact ⟨o.exactPath,o.steady,o.mesh,⟨_,o.energy⟩,⟨_,o.heat⟩,l,g.closed,t,z,d',y,o.rad,
    g.packet o.stored o.exactPath o.energy.nice o.heat.smooth o.steady,m,
    admissible_of_lower k.constant ht k.span k.inv k.cushion j k.profile sh.det
      (sh.pressure a b c k.bound)⟩

omit sh in
/-- Changes after an error. If `v` satisfies `Safety` relative to `s` with constants `G'`, `T`,
`σ'`, `y` is the update of `s` by `v` with slope `α`, `Slope α L'`, `‖s.M‖ ≤ W'`, and `z` is
within `γ` of `y` (`y.Close z γ`), then `‖z.M - s.M‖ ≤ 8·G'·T + γ`,
`‖z.Q - s.Q‖ ≤ pressureCost G' W' T + γ` and `‖z.g - s.g‖ ≤ 4·G' + γ`. -/
lemma effects_real {s y z : Scene} {v : Kick} {α γ : ℝ}
    (m : Safety v s n G' T σ') (k : v.Update s y n α)
    (j : Slope α L') (b : ‖s.M‖ ≤ W') (a : y.Close z γ) :
    ‖z.M-s.M‖ ≤ 8*G'*T + γ ∧ ‖z.Q-s.Q‖ ≤ pressureCost G' W' T + γ ∧
      ‖z.g-s.g‖ ≤ 4*G'+γ := by
  obtain ⟨p,q,r⟩ := m.eff k j b
  exact ⟨shift_cost p a.velo,shift_cost q a.pres,shift_cost r a.temp⟩

/-- If the central pitch satisfies `2 ≤ β 0` and `e·‖k‖ ≤ 1` for the covector `k` in direction
`n` of every old scene, then at every point and time the principal frame of the inserted wave
differs from the old frame by at most `(4·d.gain e 0 t + 1)·‖n‖`. -/
lemma deformation
    (c : 2 ≤ β 0) (h : ∀ p t, e*‖(atPath ι θ X p t).k n‖ ≤ 1)
    (p : P × ℝ) (t : Time T) :
    ‖((sound d ι θ X n u' f u v).atStar ι θ X n p t).F - (atPath ι θ X p.1 t).F‖ ≤
      (4*d.gain e 0 t + 1)*‖n‖ := by
  obtain ⟨m,j⟩ := sh.effects p t
  exact sh.zone.deformation sh.mask sh.ing.res sh.ing.steady m.matchK j
    (sh.slope p t).abs le_rfl c (h _ _)

end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
variable {G' W' H' D' ε : ℝ}

open Signal
variable {E' γ : ℝ}

/-- The outcome of one insertion step for a sprout `sh`: the wave is a `Flight` with constants
`B`, `R`, `K`, the wavelength `δ`, derivative scale `E` and Newton rate `ε` satisfy `Fit`, the
body `Y` on `P × ℝ` satisfies the conclusion `Arrival` of the insertion theorem, and `γ` bounds
its error `impact`. -/
structure StepMade (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
    (B R K δ E ε γ : ℝ) (Y : Body (P × ℝ) T) : Prop where
  /-- The localized wave is an admissible flight over the old solution. -/
  flight : (sound d ι θ X n u' f u v).Flight ι Γ ht θ X n S (gauges (d.first u') 0) r B R K i'
  /-- The wavelength `δ`, derivative scale `E` and Newton rate `ε` satisfy the conditions `Fit`
  of the insertion theorem. -/
  fit : Fit r B R K i' δ E ε
  /-- `Y` satisfies the conclusion `Arrival` of the insertion theorem for this flight and fit:
  with the new temperature it is an exact solution over `tower ι n δ`. -/
  arrival : Arrival flight fit Y
  /-- The error of the insertion is at most `γ`: `impact r R B K E δ i' ≤ γ`. -/
  tol : impact r R B K E δ i' ≤ γ

/-- One insertion step. Under the hypotheses of `Sprout.flight` (central gain at most `G'`, old
`‖M‖ ≤ W'`, old `Lower H' Q`, `‖ι‖ ≤ R`, `Terms`), parameters with `Fit r B R K i' δ E' ε`
and `impact r R B K E' δ i' ≤ γ`, there is a new body `Q` with `sh.StepMade B R K δ E' ε γ Q`,
by the insertion theorem `Signal.Flight.insert`. -/
theorem advance
    (a : ∀ t, d.gain e 0 t ≤ G') (b : ∀ p t, ‖(atPath ι θ X p t).M‖ ≤ W')
    (c : ∀ p t, Lower H' (atPath ι θ X p t).Q) (y : ‖ι‖ ≤ R)
    (k : Terms T l A N B K G' W' H' σ' L') (j : Fit r B R K i' δ E' ε)
    (m : impact r R B K E' δ i' ≤ γ) : ∃ Q, sh.StepMade B R K δ E' ε γ Q := by
  have w := sh.flight a b c y k
  obtain ⟨Y,g⟩ := w.insert j
  exact ⟨Y,w,j,g,m⟩

/-- The temperature after the step: the old temperature lifted to `P × ℝ` plus `δ` times the
temperature of the wave `sound d ι θ X n w f u v`. -/
abbrev temp (d : Beam ht M H l β) (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n : Plane) (w : 0<e) (f : Field P T) (u v : Field (P × ℝ) T) (δ : ℝ) :=
  (sound d ι θ X n w f u v).temp θ δ

/-- The scene of the new solution: the material coefficients of the temperature `temp … δ` and
body `Y` for the embedding `tower ι n δ`, at a point of `P × ℝ` and a time. -/
def outcome (d : Beam ht M H l β) (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n : Plane) (w : 0<e) (f : Field P T) (u v : Field (P × ℝ) T) (δ : ℝ)
    (Y : Body (P × ℝ) T) :=
  atPath (tower ι n δ) (temp d ι θ X n w f u v δ) Y

namespace StepMade
variable {sh}
variable (go : sh.StepMade B R K δ E' ε γ Q)

include go
/-- At every point and time the scene of the new solution is within `γ` of the principal scene
of the inserted wave (`Scene.Close`: frame, velocity gradient, pressure tensor, temperature
gradient). -/
lemma close (p : P × ℝ) (t : Time T) :
    ((sound d ι θ X n u' f u v).atStar ι θ X n p t).Close
      (outcome d ι θ X n u' f u v δ Q p t) γ :=
  (go.arrival.close p t).mono go.tol

/-- The time-dependent changes of one step. At a point `p` and time `t` where the old velocity
gradient satisfies `‖M‖ ≤ W'`, with `G = d.gain e 0 t` the central gain: `‖M₊ - M‖ ≤ 8·G·T + γ`,
`‖Q₊ - Q‖ ≤ pressureCost G W' T + γ` and `‖g₊ - g‖ ≤ 4·G + γ`, where `₊` denotes the new
solution and the old scene is taken at the base label `p.1`. -/
lemma change {p : P × ℝ} (b : ‖(atPath ι θ X p.1 t).M‖ ≤ W') :
    let y := outcome d ι θ X n u' f u v δ Q p t
    let s := atPath ι θ X p.1 t
    ‖y.M-s.M‖ ≤ 8*d.gain e 0 t*T + γ ∧
    ‖y.Q-s.Q‖ ≤ pressureCost (d.gain e 0 t) W' T + γ ∧
      ‖y.g-s.g‖ ≤ 4*d.gain e 0 t+γ := by
  obtain ⟨m,j⟩ := sh.effects p t
  exact effects_real m j (sh.slope p t) b (go.close p t)

/-- The new pressure constant. If the central gain is at most `G'`, the old scenes satisfy `‖M‖
≤ W'` and `Lower H' Q` everywhere, and `L'·pressureCost G' W' T ≤ σ'`, then the pressure tensor
of the new solution has quadratic form bounded below by `-(H' + 2σ' + 4γ)` everywhere. -/
lemma pressure
    (a' : ∀ t, d.gain e 0 t ≤ G') (b : ∀ p t, ‖(atPath ι θ X p t).M‖ ≤ W')
    (c : ∀ p t, Lower H' (atPath ι θ X p t).Q)
    (k : L'*pressureCost G' W' T ≤ σ') (p : P × ℝ) (t : Time T) :
    Lower (H'+2*σ'+4*γ) (outcome d ι θ X n u' f u v δ Q p t).Q :=
  (sh.pressure a' b c k p t).perturb (go.close p t).pres

/-- At the initial time the velocity gradient of the new solution differs from the old one (at
the base label) by at most `γ`: the principal change vanishes there. -/
lemma initial (p : P × ℝ) :
    ‖(outcome d ι θ X n u' f u v δ Q p (start ht)).M -
      (atPath ι θ X p.1 (start ht)).M‖ ≤ γ := by
  obtain ⟨m,j⟩ := sh.effects p (start ht)
  have z := (go.close p (start ht)).velo
  rw [Safety.skip j m.matchK (hit_initial _ _ _ _ _ _ _)] at z
  exact z

end StepMade
end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
variable {G' W' H' D' ε : ℝ}

open Signal
variable {E' γ : ℝ}

namespace StepMade
variable {sh} (go : sh.StepMade B R K δ E' ε γ Q)

/-- The new frame bound `D₊ = D + (4G + 1)·D + γ`. -/
def nextF (D G γ : ℝ) := D+(4*G+1)*D+γ
/-- The new bound `W₊ = W + (8·G·T + pressureCost G W T + 4G) + γ` for the velocity gradient,
pressure tensor and temperature gradient. -/
def nextW (W G T γ : ℝ) := W+(8*G*T+pressureCost G W T+4*G)+γ

include go
/-- The new initial constant: if `4·‖M‖ ≤ b'` for all old scenes at the initial time, then
`4·‖M₊‖ ≤ b' + 4γ` for all new scenes at the initial time. -/
lemma speed (b : ∀ p, 4*‖(atPath ι θ X p (start ht)).M‖ ≤ b') (p : P × ℝ) :
    4*‖(outcome d ι θ X n u' f u v δ Q p (start ht)).M‖ ≤ b'+4*γ := by
  have h := sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans (go.initial p))
  linarith only [h,b p.1]

/-- Spatial bounds for the next solution. If the central gain is at most `G'` at all times, all
old scenes satisfy `RealSize D' W'`, `‖n‖ ≤ D'`, the central pitch satisfies `2 ≤ β 0` and
`e·(2·D'·D') ≤ 1`, then every scene of the new solution satisfies `RealSize (nextF D' G' γ)
(nextW W' G' T γ)`. -/
lemma real (a' : ∀ t, d.gain e 0 t ≤ G')
    (c : ∀ p t, (atPath ι θ X p t).RealSize D' W')
    (j : ‖n‖ ≤ D') (b : 2 ≤ β 0) (m : e*(2*D'*D') ≤ 1)
    (p : P × ℝ) (t : Time T) :
    (outcome d ι θ X n u' f u v δ Q p t).RealSize (nextF D' G' γ) (nextW W' G' T γ) := by
  have v := (d.gain_pos u' 0 t)
  have g := a' t
  have g₀ := v.trans_le g
  have f₀ := (norm_nonneg _).trans j
  have z := c p.1 t
  have w₀ := (norm_nonneg _).trans z.speed
  have l : ∀ q s, e*‖(atPath ι θ X q s).k n‖ ≤ 1 := by
    intro q s
    apply le_trans _ m
    exact mul_le_mul_of_nonneg_left ((covec_norm _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (c q s).frame (by norm_num)) j
        (norm_nonneg _) (by positivity))) u'.le
  have k := shift_cost (sh.deformation b l p t) (go.close p t).flow
  have h : (4*d.gain e 0 t+1)*‖n‖ ≤ (4*G'+1)*D' := by gcongr
  obtain ⟨u,v,w⟩ := go.change (p:=p) z.speed
  have p₀ : 0 ≤ pressureCost G' W' T := by unfold pressureCost;positivity
  have i : 8*d.gain e 0 t*T ≤ 8*G'*T := by gcongr
  have r : pressureCost (d.gain e 0 t) W' T ≤ pressureCost G' W' T := by
    unfold pressureCost;gcongr
  have s : 0 ≤ 8*G'*T := by positivity
  obtain ⟨l₁,l₂,l₃,l₄⟩ := z
  constructor
  · unfold nextF
    linarith only [(norm_sub_norm_le _ _).trans k,l₁,h]
  · unfold nextW
    linarith only [(norm_sub_norm_le _ _).trans u,l₂,i,p₀,g₀]
  · unfold nextW
    linarith only [(norm_sub_norm_le _ _).trans v,l₃,r,s,g₀]
  unfold nextW
  linarith only [(norm_sub_norm_le _ _).trans w,l₄,g,s,p₀]

end StepMade
end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

/-- The shear `(A/|k|²)·k^⊥ ⊗ k` of amplitude `A` along the covector `k`. -/
def shear (k : Plane) (A : ℝ) := outer (byScalar (A/sq k) (perp k)) k
/-- The covector `(x, y)` of the beam at the label `p` and time `t`. -/
def Beam.vector (d : Beam ht M H l β) (p : P) (t : Time T) :=
  ((d.ray p).x t,(d.ray p).y t)
/-- The principal change of the velocity gradient at the central label for amplitude `e`: the
shear along the central covector with amplitude `e·seed 0 t`. -/
def Beam.shear (d : Beam ht M H l β) (e : ℝ) (t : Time T) :=
  Fiber.shear (d.vector 0 t) (e*d.seed 0 t)
/-- The principal change of the temperature gradient at the central label for amplitude `e`:
`e·amp 0 t` times the central covector. -/
def Beam.gradient (d : Beam ht M H l β) (e : ℝ) (t : Time T) :=
  byScalar (e*d.amp 0 t) (d.vector 0 t)

omit [NormedSpace ℝ P] in
/-- The signed principal changes at the centre. Under `Resonance d J x n` and `e > 0`: if
`f 0 t = 1`, the wave values for the cutoff `e • f` at the central label match the scene, and `y` is
its update with slope `1`, then `y.M = M + d.shear e t` and `y.g = g + d.gradient e t`. -/
lemma Resonance.axis {y : Scene} (j : Resonance d J x n) (u : 0<e) (c : f 0 t = 1)
    (m : (hitKick d J C n u (e • f) 0 t).Matches (scene J C x 0 t) n)
    (a : (hitKick d J C n u (e • f) 0 t).Update (scene J C x 0 t) y n 1) :
    y.M = (scene J C x 0 t).M + d.shear e t ∧
      y.g = (scene J C x 0 t).g + d.gradient e t := by
  let v := hitKick d J C n u (e • f) 0 t
  let s := scene J C x 0 t
  have i : v.A = e*d.seed 0 t := by
    change (e*f 0 t)*_ = _
    rw [c,mul_one]
  have k : v.B = e*d.amp 0 t := by
    change (e*f 0 t)*_ = _
    rw [c,mul_one]
  have l : s.k n = d.vector 0 t := j.covec_eq C 0 t
  have q : v.r = e*d.seed 0 t/sq (d.vector 0 t) := by
    have b : 0 < sq (d.vector 0 t) := by
      change 0 < (d.ray 0).x t*(d.ray 0).x t+(d.ray 0).y t*(d.ray 0).y t
      simpa only [pow_two] using (d.ray 0).nz t
    rw [eq_div_iff b.ne',mul_comm,←l,←i]
    exact m.velocity
  constructor
  · change y.M = s.M + _
    have z : y.M = s.M + outer (byScalar (1*v.r) (perp (s.k n))) (s.k n) := a.M
    rw [z,one_mul,q,l];rfl
  have z : y.g = s.g + byScalar (1*v.B) (s.k n) := a.g
  rw [z,one_mul,k,l];rfl

namespace Sprout.StepMade
variable {i' : ℕ} {u' : 0<e} {L' E' γ ε : ℝ}
  {sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L'}
  (go : sh.StepMade B R K δ E' ε γ Q)

include go
/-- At the central point `0` of `P × ℝ` the new solution satisfies `‖M₊ - (M + d.shear e t)‖ ≤
γ` and `‖g₊ - (g + d.gradient e t)‖ ≤ γ` at every time: the errors relative to the signed
principal changes are at most `γ` (not `4γ`), which the companion uses for the lower bounds. -/
lemma central (t : Time T) :
    let y := outcome d ι θ X n u' f u v δ Q 0 t
    let s := atPath ι θ X 0 t
    ‖y.M-(s.M+d.shear e t)‖ ≤ γ ∧ ‖y.g-(s.g+d.gradient e t)‖ ≤ γ := by
  obtain ⟨m,z⟩ := sh.effects 0 t
  rw [sh.axis] at z
  obtain ⟨i,j⟩ := sh.ing.res.axis u' (sh.mask.one t) m.matchK z
  have l := go.close 0 t
  dsimp only
  rw [atPath,←i,←j]
  exact ⟨l.velo,l.temp⟩

end Sprout.StepMade

end
end BoussinesqWholePlane.Fiber
