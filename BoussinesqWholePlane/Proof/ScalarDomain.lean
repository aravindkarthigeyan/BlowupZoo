/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarJets

/-! # The domain of the transverse operator and the data of the scalar problem

The transverse (scalar, one-dimensional in time) problem of the proof is the Sturm-Liouville
equation `(p y')' - q y = g` on `[0, T]`, posed either with two zero endpoint values
(`y(0) = y(T) = 0`) or with zero initial position and velocity (`y(0) = y'(0) = 0`). This
module sets up its functional-analytic formulation: the unknown
is the jet `x = (y, y', y'')` in `Jet T` (three continuous functions on `[0, T]`
with the sup norm), the operator is the pointwise pairing `scalar a x = a 0 * x 0 + a 1 * x 1 +
a 2 * x 2` with the coefficient jet `a = (-q, p', p)`, and the boundary conditions together with
the requirement that the three components really are successive derivatives are encoded in the
predicate `Domain`.

## Main definitions

* `Domain bc x`: the jet `x` consists of a function, its derivative and its second derivative
  on `[0, T]`, and satisfies the boundary conditions selected by `bc`.
* `Datum T K bc`: one instance of the transverse problem with all the quantitative hypotheses
  (constant `K`, weight `gauge.w`) under which it is solved with bounds.
* `Datum.last`: the top jet component determined by the equation from the two lower ones.

## Main results

* `Domain.add`, `Domain.smul`: `Domain bc` is closed under sums and real multiples.
* `Datum.last_eq`, `Datum.last_unique`: since `a 2 = p` does not vanish, the equation
  `scalar a x = g` holds if and only if `x 2 = Datum.last (x 0) (x 1) g`.

`Datum.last_eq` is used in `ScalarWitness` to build the solution jet, and `Datum.last_unique` in
`ScalarControl` in the uniqueness part of `Datum.wellposed`: for every continuous `g` the
equation has exactly one solution in `Domain bc`, and it satisfies
`‖x / w‖ ≤ price T K * ‖g / w‖` in the sup norms weighted by `w = gauge.w`. The closure lemmas
give the linearity of the solution operator in `ScalarInverse`. This is the setting of the
companion lemma "Weighted scalar inverse" (subsections "An inverse that retains small early
values" and "Bounding the endpoint adjustment", pp. 27-28 of Whole-plane-Boussinesq.pdf), where
`T` is `S`, `b` is `B` and `w` is `λ`. -/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff

variable {bc : Bool} {x y : Jet T}

/-- The domain of the transverse operator on `[0, T]`: the jet `x = (x 0, x 1, x 2)` of
continuous functions on `[0, T]` lies in `Domain bc x` if there are functions `Y, V : ℝ → ℝ`
which agree with `x 0` and `x 1` on `[0, T]` and satisfy `Y' = V` and `V' = x 2` at every point of
`[0, T]` (two-sided derivatives, also at the endpoints), with `Y 0 = 0` and one further
boundary condition. bc=true means two zero endpoint values (`Y 0 = Y T = 0`). bc=false means zero
position and zero velocity at the initial time (`Y 0 = V 0 = 0`). -/
def Domain (bc : Bool) (x : Jet T) :=
  ∃ Y V : ℝ → ℝ, Y 0=0 ∧ (if bc then Y T=0 else V 0=0) ∧
    ∀ s : Icc (0:ℝ) T, Y s = x 0 s ∧ V s = x 1 s ∧
       HasDerivAt Y (V s) s ∧ HasDerivAt V (x 2 s) s

/-- The domain of the transverse operator is closed under addition: if the jets `x` and `y` both
satisfy `Domain bc` (same boundary condition `bc`), then so does `x + y`. -/
lemma Domain.add (hx : Domain bc x) (hy : Domain bc y) : Domain bc (x+y) := by
  obtain ⟨Y,V,l,r,h⟩ := hx
  obtain ⟨Z,U,l',r',g⟩ := hy
  refine ⟨Y+Z,V+U,by simp [l,l'],?_,?_⟩
  · cases bc <;> simp_all only [Bool.false_eq_true,↓reduceIte,Pi.add_apply,add_zero]
  intro s
  obtain ⟨a,b,c,d⟩ := h s
  obtain ⟨e,f,i,j⟩ := g s
  exact ⟨congrArg₂ (· + ·) a e,congrArg₂ (· + ·) b f,c.add i,d.add j⟩

/-- The domain of the transverse operator is closed under scalar multiplication: if the jet `x`
satisfies `Domain bc`, then so does `r • x` for every real `r`. -/
lemma Domain.smul (hx : Domain bc x) (r : ℝ) : Domain bc (r • x) := by
  obtain ⟨Y,V,l,u,h⟩ := hx
  refine ⟨fun s => r*Y s,fun s => r*V s,by simp [l],?_,?_⟩
  · cases bc <;> simp_all only [Bool.false_eq_true,↓reduceIte,mul_zero]
  intro s
  obtain ⟨a,b,c,d⟩ := h s
  exact ⟨congrArg (r * ·) a,congrArg (r * ·) b,c.const_mul r,d.const_mul r⟩

/-- One instance of the transverse problem on `[0, T]` with constant `K` and boundary condition
`bc` (`true`: zero values at both endpoints; `false`: zero value and zero derivative at time `0`).
It packages a mode `m` (coefficients `p > 0` and `q`, positive homogeneous solution `b`, `0 < T`),
the coefficient jet `a = (-q, p', p)`, so that `scalar a (y, y', y'') = (p y')' - q y`, a positive
continuous weight `gauge.w`, and the quantitative hypotheses, all with the same constant `K`,
under which `Datum.wellposed` solves `scalar a x = g` uniquely in `Domain bc` with a bound in the
norm weighted by `gauge.w`. -/
structure Datum (T K : ℝ) (bc : Bool) where
  /-- The mode: coefficients `p`, `q` of `y ↦ (p y')' - q y` with `p > 0` on `[0, T]`, a positive
  solution `b` of `(p b')' = q b`, its flux `u = p b'` and `j = 1/(p b²)`; it includes `0 < T`. -/
  m : Mode T
  /-- The coefficient jet of the operator, three continuous functions on `[0, T]`; the fields
  `low`, `high` and `dp` identify it as `(-q, p', p)`. -/
  a : Jet T
  /-- The weight: a continuous, strictly positive function `gauge.w` on `[0, T]` in which right
  sides and solutions are measured. -/
  gauge : Gauge T
  /-- The zeroth-order coefficient is `a 0 = -q` on `[0, T]`. -/
  low : ∀ s : Icc (0:ℝ) T, a 0 s = -m.q s
  /-- The top-order coefficient is `a 2 = p` on `[0, T]`. -/
  high : ∀ s : Icc (0:ℝ) T, a 2 s = m.p s
  /-- The first-order coefficient is `a 1 = p'`: at every point `s` of `[0, T]` the function `p`
  has (two-sided) derivative `a 1 s`. -/
  dp : ∀ s : Icc (0:ℝ) T, HasDerivAt m.p (a 1 s) s
  /-- Coefficient bounds: `|q| ≤ K` on `[0, T]`, and `p` is differentiable at every point of
  `[0, T]` with `|p'| ≤ K`. -/
  coef : Coefficients m K
  /-- The weight `gauge.w`, extended from `[0, T]` to `ℝ` by `Endpoint.extend`, satisfies the
  comparison hypotheses `Weight` for the mode `m` with constant `K`: `1 ≤ K`, and on `[0, T]`
  `0 ≤ w`, `1 ≤ K p`, `|u| ≤ K b`, `b(s) ≤ K b(t)` and `w(s) ≤ K w(t)` for `s ≤ t`, and `w/b` is
  decreasing up to the factor `K`: `b(t) w(s) ≤ K b(s) w(t)` for `t ≤ s`. -/
  weight : Weight m K (extend m.time gauge.w)
  /-- The additional hypothesis depending on the boundary condition. For two endpoint values
  (`bc = true`): `regular m K`, i.e. `j` has a continuous derivative `J` on `[0, T]` with
  `|J| ≤ K j`. For initial values (`bc = false`): `w/b` is also increasing up to the factor `K`,
  i.e. `b t * w s ≤ K * (b s * w t)` for `0 ≤ s ≤ t ≤ T`. -/
  extra : if bc then regular m K else
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
    m.b t*extend m.time gauge.w s ≤ K*(m.b s*extend m.time gauge.w t)

namespace Datum
variable (d : Datum T K bc)

/-- The top-order coefficient `a 2 = p` of a datum vanishes nowhere on `[0, T]` (it is positive,
by the positivity of `p` in the mode). -/
lemma nz (s : Icc (0:ℝ) T) : d.a 2 s ≠ 0 := by
  rw [d.high]
  exact (d.m.pp _ s.property).ne'

/-- The top jet component forced by the equation: for continuous `u, v, g` on `[0, T]`, the
continuous function `(g - a 0 * u - a 1 * v) / a 2`, i.e. the value of the second derivative `x 2`
for which the jet `(u, v, x 2)` solves `a 0 * u + a 1 * v + a 2 * x 2 = g`. -/
def last (u v g : Line T) : Line T :=
  ⟨fun s => (g s-d.a 0 s*u s-d.a 1 s*v s)/d.a 2 s,by
    apply Continuous.div _ (d.a 2).continuous d.nz
    exact (g.continuous.sub ((d.a 0).continuous.mul u.continuous)).sub
      ((d.a 1).continuous.mul v.continuous)⟩

/-- For all continuous `u, v, g` on `[0, T]`, the jet `(u, v, d.last u v g)` solves the equation
`scalar d.a x = g`, i.e. `a 0 * u + a 1 * v + a 2 * d.last u v g = g`. -/
lemma last_eq (u v g : Line T) : scalar d.a ![u,v,d.last u v g] = g := by
  ext s
  rw [apply_scalar]
  change d.a 0 s*u s+d.a 1 s*v s+d.a 2 s*((g s-d.a 0 s*u s-d.a 1 s*v s)/d.a 2 s) = _
  rw [mul_div_cancel₀ _ (d.nz s)]
  ring

/-- Conversely to `last_eq`: if a jet `x` satisfies `scalar d.a x = g`, then its top component is
`x 2 = d.last (x 0) (x 1) g`. Hence a solution of the equation is determined by its two lower
components (no membership in `Domain` is needed). -/
lemma last_unique (x : Jet T) (g : Line T) (eq : scalar d.a x = g) :
    x 2 = d.last (x 0) (x 1) g := by
  ext s
  change x 2 s = (g s-d.a 0 s*x 0 s-d.a 1 s*x 1 s)/d.a 2 s
  rw [eq_div_iff (d.nz s),←eq,apply_scalar]
  ring

end Datum

end
end BoussinesqWholePlane.Transverse
