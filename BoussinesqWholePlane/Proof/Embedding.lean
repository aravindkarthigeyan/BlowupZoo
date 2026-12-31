/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Sobolev
import PDE.Analysis.Calculus.FDeriv

/-!
# Uniqueness of the blowup solution in the spatial H² class

Conventions: space-time is `ST = ℝ × (ℝ × ℝ)` with points `(t,(x,y))`, `slice f t` is the time
slice `x ↦ f (t,x)`, and `ex = (1,0)`, `ey = (0,1)` are the coordinate directions of the plane.

The comparison theorem of `RegularFlow` (`same_flow`, `maximal`) works in the class
`ClassicalOn b w`, which asks for uniform `L²` bounds on the fields and their first spatial
derivatives on `[0,b]` and, separately, for a pointwise bound on the velocity. This module
removes the pointwise bound from the hypotheses: a trace inequality on unit squares,
`u(a,b)² ≤ 4 (‖u‖² + ‖∂ₓu‖² + ‖∂_yu‖² + ‖∂_y∂ₓu‖²)` (`L²(ℝ²)` norms), bounds a `C²` function
pointwise by `L²` norms of derivatives of order at most two. Hence a classical solution whose
velocity and temperature are continuous curves in `H²(ℝ²)` on `[0,T)` (`SobolevOn`) lies in
`ClassicalOn b` for every `b < T`, with no bound required as `t → T` and none on the pressure.
The constructed solution `flow s` is in this class, and the module ends with the blowup theorem
stated with uniqueness in it.

## Main definitions

* `Htwo T f`: the spatial derivatives of `f` of order `≤ 2` are continuous curves in `L²(ℝ²)`
  on `[0,T)`.
* `twice T f`: `f` is `C²` at every space-time point with time in `[0,T)`.
* `mixed f`: the mixed spatial derivative `∂_y∂ₓ f`.
* `SobolevOn T w`: `w` is a classical solution of the Boussinesq system on `[0,T)` whose
  velocity and temperature satisfy `twice` and `Htwo` and whose pressure is `C¹`.

## Main results

* `trace_line`, `trace_plane`, `Htwo.trace`: the one- and two-dimensional trace inequalities.
* `Htwo.bounded`: a function in the class `twice`, `Htwo` is bounded on `[0,b] × ℝ²`, `b < T`.
* `SobolevOn.comparison`: `SobolevOn T w` implies `ClassicalOn b w` for every `b < T`.
* `same_sobolev`: a `SobolevOn (lifespan s)` solution with the initial data of `flow s` equals
  `flow s` on `[0, lifespan s)` and its temperature is not `C¹` at `(lifespan s, 0)`.
* `our_solution`: `flow s` satisfies `SobolevOn (lifespan s)`.
* `BoussinesqWholePlane.unique_sobolev_blowup`: the blowup theorem with uniqueness in this
  class, stated in terms of Mathlib alone.

Companion: Section 17.4, "The Sobolev comparison and maximal time" (page 83 of the companion
PDF); the trace inequality is its display (17.4).
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- One-dimensional trace inequality on a unit interval: if `u : ℝ → ℝ` has derivative `v`
everywhere and `v` is continuous, then for every `a`,
`u(a)² ≤ 2 ∫_{[a,a+1]} (u² + v²)`. No integrability or decay on the line is assumed. -/
lemma trace_line {u v : ℝ → ℝ} (d : ∀ t, HasDerivAt u (v t) t)
    (c : Continuous v) (a : ℝ) :
    (u a)^2 ≤ 2*(∫ x in Icc a (a+1), ((u x)^2 + (v x)^2)) := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  let e (x : ℝ) := u x^2 + v x^2
  have ce : Continuous e := (cu.pow 2).add (c.pow 2)
  have ai : a ≤ a+1 := le_add_of_nonneg_right zero_le_one
  let B := ∫ x in Icc a (a+1), e x
  have step (t : ℝ) (i : t ∈ Icc a (a+1)) : (u a)^2 ≤ e t + B := by
    have j : Continuous (fun x => 2*u x*v x) := (continuous_const.mul cu).mul c
    have k : (∫ x in Icc a t, 2*u x*v x) = (u t)^2-(u a)^2 := by
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le i.1]
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => (u s)^2)
      · intro x _
        exact ((d x).pow 2).congr_deriv (by simp)
      exact j.intervalIntegrable _ _
    have p : (∫ x in Icc a t, -(2*u x*v x)) ≤ ∫ x in Icc a t, e x := by
      apply integral_mono (j.integrableOn_Icc.neg) ce.integrableOn_Icc
      intro x
      change -(2*u x*v x) ≤ (u x)^2+(v x)^2
      linarith only [sq_nonneg (u x+v x)]
    rw [integral_neg,k] at p
    have r : (∫ x in Icc a t, e x) ≤ B :=
      setIntegral_mono_set ce.integrableOn_Icc (Eventually.of_forall fun x =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall
          (show Icc a t ⊆ Icc a (a+1) from Icc_subset_Icc_right i.2))
    change (u a)^2 ≤ u t^2 + v t^2 + B
    linarith only [p,r,sq_nonneg (v t)]
  have l : IntegrableOn (fun _ : ℝ => B) (Icc a (a+1)) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have w : (∫ _x in Icc a (a+1), (u a)^2) ≤ ∫ x in Icc a (a+1), e x + B :=
    setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      (ce.integrableOn_Icc.add l) measurableSet_Icc step
  rw [integral_add ce.integrableOn_Icc l,setIntegral_const,setIntegral_const,
    Real.volume_real_Icc_of_le ai,add_sub_cancel_left,one_smul,one_smul] at w
  change (u a)^2 ≤ 2*B
  change (u a)^2 ≤ B+B at w
  rwa [two_mul]

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- Trace inequality on the plane. Let `u, v, p, q : ℝ² → ℝ` be continuous with integrable
squares (`Sq`), with `v = ∂ₓu`, `p = ∂_yu` and `q = ∂_yv` as partial derivatives at every point.
Then for every point `(a,b)`,
`u(a,b)² ≤ 4 (∫u² + ∫p² + ∫v² + ∫q²)`, the integrals being over the whole plane. It is obtained
by applying `trace_line` in `x` and then in `y` on the unit square `[a,a+1] × [b,b+1]`; only the
two first partials and one mixed second partial of `u` enter. -/
lemma trace_plane {u v p q : Plane → ℝ}
    (h : Sq u) (j : Sq v) (l : Sq p) (r : Sq q)
    (d : ∀ x y : ℝ, HasDerivAt (fun t => u (t,y)) (v (x,y)) x)
    (e : ∀ x y : ℝ, HasDerivAt (fun t => u (x,t)) (p (x,y)) y)
    (k : ∀ x y : ℝ, HasDerivAt (fun t => v (x,t)) (q (x,y)) y) (a b : ℝ) :
    u (a,b)^2 ≤ 4*((∫ x, u x^2)+(∫ x, p x^2)+((∫ x, v x^2)+(∫ x, q x^2))) := by
  let X := Icc a (a+1)
  let Y := Icc b (b+1)
  let F (x : Plane) := (u x^2+p x^2)+(v x^2+q x^2)
  have m : Integrable F volume := (h.int.add l.int).add (j.int.add r.int)
  have c₁ : Continuous (fun t => u (t,b)) :=
    h.cont.comp (continuous_id.prodMk continuous_const)
  have c₂ : Continuous (fun t => v (t,b)) :=
    j.cont.comp (continuous_id.prodMk continuous_const)
  have f := trace_line (fun x => d x b) c₂ a
  have point (x : ℝ) : u (x,b)^2 + v (x,b)^2 ≤ 2*(∫ y in Y, F (x,y)) := by
    have i := continuous_const (y:=x) |>.prodMk (continuous_id (X:=ℝ))
    have p₁ := trace_line (e x) (l.cont.comp i) b
    have p₂ := trace_line (k x) (r.cont.comp i) b
    unfold F Y
    have g : IntegrableOn (fun y : ℝ => u (x,y)^2 + p (x,y)^2) (Icc b (b+1)) volume :=
      (((h.cont.comp i).pow 2).add ((l.cont.comp i).pow 2)).integrableOn_Icc
    have t : IntegrableOn (fun y : ℝ => v (x,y)^2 + q (x,y)^2) (Icc b (b+1)) volume :=
      (((j.cont.comp i).pow 2).add ((r.cont.comp i).pow 2)).integrableOn_Icc
    rw [integral_add g t,mul_add]
    exact add_le_add p₁ p₂
  have y : Integrable F
      (((volume : Measure ℝ).restrict X).prod ((volume : Measure ℝ).restrict Y)) := by
    rw [Measure.prod_restrict]
    exact m.integrableOn
  have z : (∫ x in X, u (x,b)^2+v (x,b)^2) ≤ ∫ x in X, 2*(∫ y in Y, F (x,y)) :=
    integral_mono (((c₁.pow 2).add (c₂.pow 2)).integrableOn_Icc)
      (y.integral_prod_left.const_mul 2) point
  rw [integral_const_mul,← setIntegral_prod F (by rwa [Measure.prod_restrict] at y)] at z
  have u₀ : (∫ x in X ×ˢ Y, F x) ≤ ∫ x, F x :=
    setIntegral_le_integral m (Eventually.of_forall fun _ =>
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have r₀ : (∫ x, F x) = (∫ x, u x^2)+(∫ x, p x^2)+((∫ x, v x^2)+(∫ x, q x^2)) := by
    rw [←integral_add h.int l.int,←integral_add j.int r.int]
    exact integral_add (h.int.add l.int) (j.int.add r.int)
  rw [←r₀]
  change u (a,b)^2 ≤ 2*(∫ x in X, u (x,b)^2+v (x,b)^2) at f
  change (∫ x in X, u (x,b)^2+v (x,b)^2) ≤ 2*(∫ x in X ×ˢ Y, F x) at z
  linarith only [f,z,u₀]

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- `Htwo T f` says that `f : ℝ × ℝ² → ℝ` is a continuous curve in the spatial Sobolev space
`H²(ℝ²)` on `[0,T)`, in the following sense: for each `n ≤ 2` there is a map `F` from `ℝ` to
the space `L²(ℝ²; Eₙ)` of square-integrable classes with values in the continuous `n`-linear
forms `Eₙ` on the plane, such that the restriction of `F` to `[0,T)` is continuous and, for
every `t ∈ [0,T)`, `F t` agrees almost everywhere with the `n`-th iterated Fréchet derivative
`x ↦ Dⁿ(f(t,·))(x)` of the time slice (`Sobolev.spatial n f`). Nothing is required at `t = T`,
no differentiability of `f` is assumed here (see `twice`), and no pointwise bound is included. -/
def Htwo (T : ℝ) (f : ST → ℝ) :=
  ∀ n : ℕ, n ≤ 2 →
    ∃ F : ℝ → Space (Plane [×n]→L[ℝ] ℝ),
      ContinuousOn F (Ico 0 T) ∧
      ∀ t ∈ Ico 0 T, ∀ᵐ x ∂volume, F t x = Sobolev.spatial n f (t,x)

/-- `twice T f` says that `f : ℝ × ℝ² → ℝ` is `C²` (jointly in time and space, in the sense of
`ContDiffAt`) at every space-time point whose time coordinate lies in `[0,T)`. -/
def twice (T : ℝ) (f : ST → ℝ) :=
  ∀ z : ST, z.1 ∈ Ico 0 T → ContDiffAt ℝ 2 f z

/-- If `Htwo T f` holds and `b < T`, then for every `n ≤ 2` and every `n`-tuple `d` of vectors of
the plane, the `n`-th spatial derivative of `f` evaluated on `d`,
`(t,x) ↦ Dⁿ(f(t,·))(x)(d₁,…,dₙ)`, is square integrable over the plane for each `t ∈ [0,b]`,
with integral of the square bounded uniformly in `t ∈ [0,b]` (`size b`). The bound comes from
compactness of `[0,b]` and continuity of the `L²` curve. -/
lemma Htwo.direction (h : Htwo T f) (i : b < T) {n : ℕ}
    (hn : n ≤ 2) (d : Fin n → Plane) :
    size b (fun z => Sobolev.spatial n f z d) := by
  obtain ⟨F,c,r⟩ := h n hn
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Plane) ℝ d
  let A := L.compLpL 2 (volume : Measure Plane)
  have k : Icc 0 b ⊆ Ico 0 T := fun _ p => ⟨p.1,p.2.trans_lt i⟩
  obtain ⟨R,w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (A.continuous.comp_continuousOn (c.mono k))
  refine ⟨R^2,fun t p => ?_⟩
  have v : ⇑(A (F t)) =ᵐ[volume] fun x => Sobolev.spatial n f (t,x) d := by
    apply (L.coeFn_compLpL _).trans
    filter_upwards [r t (k p)] with x y
    exact congrArg L y
  exact ⟨(scalar_components v).1,(scalar_components v).2.ge.trans
    (pow_le_pow_left₀ (norm_nonneg _) (w t p) 2)⟩

/-- If `Htwo T f` holds and `b < T`, then `∫ f(t,x)² dx` is finite and bounded uniformly in
`t ∈ [0,b]`. -/
lemma Htwo.base (h : Htwo T f) (i : b < T) : size b f :=
  h.direction i (n:=0) (by norm_num) (fun _ => 0)

/-- If `Htwo T f` holds and `b < T`, then for every vector `v` of the plane the spatial
directional derivative `(t,x) ↦ D(f(t,·))(x) v` is square integrable over the plane, with
integral of the square bounded uniformly in `t ∈ [0,b]`. -/
lemma Htwo.one (h : Htwo T f) (i : b < T) (v : Plane) :
    size b (fun z => fderiv ℝ (slice f z.1) z.2 v) := by
  have q : (fun z : ST => Sobolev.spatial 1 f z (fun _ => v)) =
      (fun z : ST => fderiv ℝ (slice f z.1) z.2 v) :=
    funext fun _ => iteratedFDeriv_one_apply _
  rw [←q]
  exact h.direction i (by norm_num) _

/-- The mixed second spatial derivative `∂_y∂ₓ f` at the space-time point `z = (t,x)`: the second
Fréchet derivative of the time slice `f(t,·)` at `x` applied to `ey = (0,1)` and then
`ex = (1,0)`, that is, the `y`-derivative of `∂ₓ f(t,·)`. -/
def mixed (f : ST → ℝ) (z : ST) := fderiv ℝ (fderiv ℝ (slice f z.1)) z.2 ey ex

/-- If `Htwo T f` holds and `b < T`, then the mixed derivative `mixed f = ∂_y∂ₓ f` is square
integrable over the plane, with integral of the square bounded uniformly in `t ∈ [0,b]`. -/
lemma Htwo.two (h : Htwo T f) (i : b < T) : size b (mixed f) := by
  have q : (fun z : ST => Sobolev.spatial 2 f z ![ey,ex]) = mixed f :=
    funext fun z => iteratedFDeriv_two_apply (slice f z.1) z.2 ![ey,ex]
  rw [←q]
  exact h.direction i le_rfl _

/-- If `f` is `C²` at every point with time in `[0,T)` and `b < T`, then `f` is `C¹` at every
point with time in `[0,b]` (`smoothOn b f`). -/
lemma twice.once (h : twice T f) (i : b < T) : smoothOn b f :=
  fun z p => (h z ⟨p.1,p.2.trans_lt i⟩).of_le (by norm_num)

/-- If `f` satisfies `Htwo T f` and `twice T f` and `b < T`, then `f` lies in the scalar
comparison class `Component b f`: it is `C¹` at every point with time in `[0,b]`, and `f`,
`∂ₓ f` and `∂_y f` are continuous there and square integrable over the plane with `L²` norms
bounded uniformly in `t ∈ [0,b]`. -/
lemma Htwo.component (h : Htwo T f) (u : twice T f) (i : b < T) : Component b f :=
  ⟨u.once i,(h.base i).band fun z k => (u.once i z k).continuousAt,
    (h.one i ex).band fun _ k => (u.once i).space_c k ex,
    (h.one i ey).band fun _ k => (u.once i).space_c k ey⟩

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- If `twice T f` holds and `t ∈ [0,T)`, then the time slice `x ↦ f(t,x)` is a `C²` function on
the plane. -/
lemma twice.slice_two (h : twice T f) (i : t ∈ Ico 0 T) :
    ContDiff ℝ 2 (slice f t) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (h (t,x) i).comp (f:=fun x => (t,x)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- If `twice T f` holds and `t ∈ [0,T)`, then the mixed derivative `x ↦ ∂_y∂ₓ f(t,x)` is
continuous on the plane. -/
lemma twice.mixed_c (h : twice T f) (i : t ∈ Ico 0 T) :
    Continuous (slice (mixed f) t) := by
  have d : ContDiff ℝ 1 (fderiv ℝ (slice f t)) := (h.slice_two i).fderiv_right (by norm_num)
  exact (d.continuous_fderiv (by norm_num) |>.clm_apply
    (continuous_const (y:=ey))).clm_apply (continuous_const (y:=ex))

/-- For a differentiable `u : ℝ² → ℝ` and any `x`, `y`, the function `t ↦ u(t,y)` has derivative
`Du(x,y) ex`, the partial derivative `∂ₓu(x,y)`, at `t = x`. -/
lemma section_x {u : Plane → ℝ} (d : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t => u (t,y)) (fderiv ℝ u (x,y) ex) x :=
  PDE.Analysis.hasDerivAt_comp_prodMk_left_fderiv d (x,y)

/-- For a differentiable `u : ℝ² → ℝ` and any `x`, `y`, the function `t ↦ u(x,t)` has derivative
`Du(x,y) ey`, the partial derivative `∂_yu(x,y)`, at `t = y`. -/
lemma section_y {u : Plane → ℝ} (d : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t => u (x,t)) (fderiv ℝ u (x,y) ey) y :=
  PDE.Analysis.hasDerivAt_comp_prodMk_right_fderiv d (x,y)

/-- If `twice T f` holds and `t ∈ [0,T)`, then for all `x`, `y` the function
`r ↦ ∂ₓ f(t,x,r)` (`horizontal f`) has derivative `mixed f (t,x,y) = ∂_y∂ₓ f(t,x,y)` at
`r = y`. -/
lemma twice.section_xy (h : twice T f) (i : t ∈ Ico 0 T) (x y : ℝ) :
    HasDerivAt (fun r => horizontal f (t,x,r)) (mixed f (t,x,y)) y := by
  have d : ContDiff ℝ 1 (fderiv ℝ (slice f t)) := (h.slice_two i).fderiv_right (by norm_num)
  let L := ContinuousLinearMap.apply ℝ ℝ ex
  have k := L.hasFDerivAt.comp (x,y) ((d.differentiable one_ne_zero (x,y)).hasFDerivAt)
  exact k.comp_hasDerivAt y ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' y))

/-- Trace inequality for the class `twice`, `Htwo`: if `f` satisfies `Htwo T f` and `twice T f`,
`b < T` and `t ∈ [0,b]`, then for every point `x` of the plane
`f(t,x)² ≤ 4 (∫f² + ∫(∂_yf)² + ∫(∂ₓf)² + ∫(∂_y∂ₓf)²)`, all integrals over the plane at time
`t`. This is `trace_plane` applied to the time slice. -/
lemma Htwo.trace (h : Htwo T f) (u : twice T f) (i : b < T) (j : t ∈ Icc 0 b)
    (x : Plane) :
    f (t,x)^2 ≤ 4*((∫ x : Plane, f (t,x)^2)+(∫ x : Plane, vertical f (t,x)^2)+
      ((∫ x : Plane, horizontal f (t,x)^2)+(∫ x : Plane, mixed f (t,x)^2))) := by
  have m : t ∈ Ico 0 T := ⟨j.1,j.2.trans_lt i⟩
  have p := h.component u i
  obtain ⟨R,r⟩ := h.two i
  have q : Sq (slice (mixed f) t) := ⟨u.mixed_c m,(r _ j).1⟩
  have d := (u.slice_two m).differentiable (by norm_num)
  exact trace_plane (p.value.sq j) (p.x.sq j) (p.y.sq j) q (section_x d) (section_y d)
    (u.section_xy m) x.1 x.2

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- If `f` satisfies `Htwo T f` and `twice T f` and `b < T`, then `f` is continuous at every
point with time in `[0,b]` and bounded on `[0,b] × ℝ²` (`Limited b f`). This supplies the
pointwise velocity bound required by `ClassicalOn` from the `L²` bounds alone, by
`Htwo.trace`. -/
lemma Htwo.bounded (h : Htwo T f) (u : twice T f) (i : b < T) : Limited b f := by
  have p := h.component u i
  obtain ⟨A,a⟩ := p.value.bound
  obtain ⟨B,v⟩ := p.y.bound
  obtain ⟨C,c⟩ := p.x.bound
  obtain ⟨D,d⟩ := h.two i
  refine ⟨p.value.cts,Real.sqrt (4*(A+B+(C+D))),?_⟩
  rintro ⟨t,x⟩ j
  change t ∈ Icc 0 b at j
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  apply (h.trace u i j x).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (a _ j) (v _ j)) (add_le_add (c _ j) (d _ j).2)) (by norm_num)

/-- `SobolevOn T w` says that the fields `w = (U,V,H,P)` form a classical solution of the
unforced inviscid Boussinesq system on `[0,T)` in the spatial `H²` class: each of `U`, `V`, `H`
is `C²` at every space-time point with time in `[0,T)` (`twice`) and is a continuous curve in
`H²(ℝ²)` on `[0,T)` (`Htwo`); the pressure `P` is `C¹` at every such point; and the equations
`w.solvesAt z` hold at every such point. There is no uniform bound as `t → T`, no pointwise
bound on the velocity, and no integrability or growth condition on the pressure. -/
def SobolevOn (T : ℝ) (w : Fields) :=
  (∀ f ∈ ({w.U,w.V,w.H} : Set (ST → ℝ)), twice T f ∧ Htwo T f) ∧
  (∀ z : ST, z.1 ∈ Ico 0 T → ContDiffAt ℝ 1 w.P z) ∧
  (∀ z : ST, z.1 ∈ Ico 0 T → w.solvesAt z)

/-- A solution in the class `SobolevOn T w` lies in the comparison class `ClassicalOn b w` of
the uniqueness theorem for every `b < T`: the uniform `L²` bounds on `[0,b]` come from
continuity of the `H²` curves and the pointwise velocity bounds from `Htwo.bounded`. -/
lemma SobolevOn.comparison (k : SobolevOn T w) (i : b < T) : ClassicalOn b w := by
  obtain ⟨u,d⟩ := k.1 w.U (by simp)
  obtain ⟨v,e⟩ := k.1 w.V (by simp)
  obtain ⟨m,h⟩ := k.1 w.H (by simp)
  exact ⟨d.component u i,e.component v i,h.component m i,
    fun z a => k.2.1 z ⟨a.1,a.2.trans_lt i⟩,d.bounded u i,e.bounded v i,
    fun z a => k.2.2 z ⟨a.1,a.2.trans_lt i⟩⟩

/-- Uniqueness and maximality in the `H²` class. Let `s : Start`, with constructed solution
`flow s` and terminal time `lifespan s`. If `w` satisfies `SobolevOn (lifespan s) w` and has the
same velocity and temperature as `flow s` at time `0` at every point of the plane, then `w` has
the same velocity and temperature as `flow s` at every time `t ∈ [0, lifespan s)`, and the
temperature of `w` is not `C¹` at the space-time point `(lifespan s, 0)`. Nothing is assumed
about the pressure of `w` beyond `SobolevOn`, and the pressures are not compared. -/
lemma same_sobolev (k : SobolevOn (lifespan s) w) (e : sameAt (flow s) w 0) :
    (∀ t ∈ Ico 0 (lifespan s), sameAt (flow s) w t) ∧ ¬ContDiffAt ℝ 1 w.H (lifespan s,0) :=
  ⟨fun _ i => same_flow (k.comparison i.2) e ⟨i.1,le_rfl⟩ i.2,
    maximal s e (fun _ h => k.comparison h.2)⟩

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Atlas Sobolev Limit
variable {s : Start} {f g : ST → ℝ} {t a b M T : ℝ} {z : ST} {w y : Fields}

/-- The interval `[0, lifespan s)` is contained in the open interval
`Sobolev.interval s = (-a, lifespan s)`, where `a > 0` is the time component of `offset s`. -/
lemma our_time (i : t ∈ Ico 0 (lifespan s)) : t ∈ Sobolev.interval s :=
  ⟨(neg_lt_zero.mpr (offset_pos s)).trans_le i.1,i.2⟩

/-- Each of the two velocity components and the temperature of the constructed solution `flow s`
is `C²` at every point with time in `[0, lifespan s)` and is a continuous curve in `H²(ℝ²)` on
`[0, lifespan s)` (`twice` and `Htwo` with `T = lifespan s`). Both follow from stronger facts:
the fields are `C^∞` on the open slab `-a < t < lifespan s` and all their spatial derivatives
are `C^∞` curves in `L²` there (`Sobolev.five`). -/
lemma our_component (i : f ∈ ({(flow s).U,(flow s).V,(flow s).H} : Set (ST → ℝ))) :
    twice (lifespan s) f ∧ Htwo (lifespan s) f := by
  have c := translate_c s (Atlas.offset s)
  have d : ContDiffOn ℝ ∞ f (slab (Atlas.offset s).1 (lifespan s)) := by
    simp only [mem_insert_iff,mem_singleton_iff] at i
    rcases i with rfl|rfl|rfl
    · exact c.1
    · exact c.2.1
    exact c.2.2.1
  have p : f ∈ Sobolev.physical s := by
    simp only [mem_insert_iff,mem_singleton_iff,Sobolev.physical] at i ⊢
    exact i.imp_right (fun j => j.imp_right (fun k => Or.inl k))
  refine ⟨fun z h => (d.contDiffAt ((slab_open _ _).mem_nhds
    (show z ∈ slab _ _ from our_time h))).of_le (by simp),fun n _ => ?_⟩
  have k := ((five p).2.2 n).2
  exact ⟨_,k.c.continuousOn.mono (fun _ a => our_time a),fun _ a => k.rep _ (our_time a)⟩

/-- For every `s : Start`, the constructed solution `flow s` belongs to the class
`SobolevOn (lifespan s)`: it is a classical solution on `[0, lifespan s)` whose velocity and
temperature are `C²` and continuous in `H²(ℝ²)` and whose pressure is `C¹`. Thus the class in
which `same_sobolev` gives uniqueness contains the blowup solution itself. -/
theorem our_solution (s : Start) : SobolevOn (lifespan s) (flow s) := by
  refine ⟨fun _ i => our_component i,?_,fun z i =>
    (translated s _ (offset_pos s) i).2 z.2⟩
  intro z i
  have h := (translate_c s (Atlas.offset s)).2.2.2
  exact (h.contDiffAt ((slab_open _ _).mem_nhds
    (show z ∈ slab (Atlas.offset s).1 (lifespan s) from our_time i))).of_le (by simp)

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

open BoussinesqWholePlane.Fiber BoussinesqWholePlane.Fiber.Atlas
  BoussinesqWholePlane.Fiber.Uniqueness

/-- Finite-time blowup with uniqueness in the spatial `H²` class, stated in terms of Mathlib
alone. Space-time is `ℝ × ℝ × ℝ` with points `(t,x,y)`. Call `(u,v,θ,p)` *regular on* `[0,T)` if
each of `u`, `v`, `θ` is `C²` at every point with `t ∈ [0,T)` and, for `n ≤ 2`, its `n`-th
spatial derivative is represented by a continuous curve `[0,T) → L²(ℝ²)`; `p` is `C¹` at every
such point; and at every such point `D_t u + ∂ₓp = 0`, `D_t v + ∂_y p = θ`, `D_t θ = 0`,
`∂ₓu + ∂_y v = 0`, where `D_t = ∂_t + u ∂ₓ + v ∂_y`.

The theorem asserts that there are `a > 0`, `T > 0` and fields `u, v, θ, p` such that:
* `(u,v,θ,p)` is regular on `[0,T)`;
* `u, v, θ, p` are `C^∞` on the open slab `-a < t < T`;
* each of `u, v, θ` is square integrable over the plane at every `t ∈ [0,T)`, and for every `n`
  its `n`-th spatial derivative is represented by a `C^∞` curve `(-a,T) → L²(ℝ²)`;
* there is `R` with `θ(t,x) = 0` whenever `t ∈ [0,T)` and `‖x‖ > R` (sup norm on `ℝ × ℝ`);
* as `t → T` with `t < T`, both `-∂_y θ(t,0,0)` and the sup norm of the velocity gradient at
  the origin, `max(|∂ₓu|,|∂_yu|,|∂ₓv|,|∂_yv|)(t,0,0)`, tend to `+∞`;
* uniqueness and maximality: if `(U,V,Θ,P)` is regular on `[0,T)` and `U, V, Θ` agree with
  `u, v, θ` at `t = 0` on the whole plane, then they agree at every `t ∈ [0,T)` and `Θ` is not
  `C¹` at the space-time point `(T,0,0)`.

The comparison class has no uniform bounds as `t → T`, no pointwise bound on the velocity and no
size condition on the pressure, and the pressures are not compared. -/
theorem unique_sobolev_blowup :
    let regular := fun (T : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ) =>
      (∀ f ∈ ({u,v,θ} : Set (ℝ × ℝ × ℝ → ℝ)),
        (∀ z : ℝ × ℝ × ℝ, z.1 ∈ Ico 0 T → ContDiffAt ℝ 2 f z) ∧
        ∀ n : ℕ, n ≤ 2 →
          ∃ F : ℝ → Lp ((ℝ × ℝ) [×n]→L[ℝ] ℝ) 2 (volume : Measure (ℝ × ℝ)),
            ContinuousOn F (Ico 0 T) ∧
            ∀ t ∈ Ico 0 T, ∀ᵐ x ∂volume,
              F t x = iteratedFDeriv ℝ n (fun y => f (t,y)) x) ∧
      (∀ z : ℝ × ℝ × ℝ, z.1 ∈ Ico 0 T → ContDiffAt ℝ 1 p z) ∧
      (∀ z : ℝ × ℝ × ℝ, z.1 ∈ Ico 0 T →
        let D := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f z
        let adv := fun f => D f (1,0,0) + u z * D f (0,1,0) + v z * D f (0,0,1)
        adv u + D p (0,1,0) = 0 ∧
        adv v + D p (0,0,1) = θ z ∧
        adv θ = 0 ∧
        D u (0,1,0) + D v (0,0,1) = 0)
    ∃ (a T : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ),
      0 < a ∧ 0 < T ∧ regular T u v θ p ∧
      (∀ f ∈ ({u,v,θ,p} : Set (ℝ × ℝ × ℝ → ℝ)),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
      (∀ f ∈ ({u,v,θ} : Set (ℝ × ℝ × ℝ → ℝ)),
        (∀ t ∈ Ico 0 T, Integrable (fun x : ℝ × ℝ => f (t,x)^2) volume) ∧
        ∀ n : ℕ, ∃ F : ℝ → Lp ((ℝ × ℝ) [×n]→L[ℝ] ℝ) 2 (volume : Measure (ℝ × ℝ)),
          ContDiffOn ℝ ∞ F (Ioo (-a) T) ∧
          ∀ t ∈ Ioo (-a) T, ∀ᵐ x ∂volume,
            F t x = iteratedFDeriv ℝ n (fun y => f (t,y)) x) ∧
      (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : ℝ × ℝ, R < ‖x‖ → θ (t,x) = 0) ∧
      Tendsto (fun t => -(fderiv ℝ θ (t,0,0) (0,0,1))) (𝓝[<] T) atTop ∧
      Tendsto (fun t =>
        let X := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f (t,0,0) (0,1,0)
        let Y := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f (t,0,0) (0,0,1)
        ‖((X u,Y u),(X v,Y v))‖) (𝓝[<] T) atTop ∧
      ∀ U V Θ P : ℝ × ℝ × ℝ → ℝ, regular T U V Θ P →
        (∀ x : ℝ × ℝ, u (0,x) = U (0,x) ∧ v (0,x) = V (0,x) ∧ θ (0,x) = Θ (0,x)) →
        (∀ t ∈ Ico 0 T, ∀ x : ℝ × ℝ,
          u (t,x) = U (t,x) ∧ v (t,x) = V (t,x) ∧ θ (t,x) = Θ (t,x)) ∧
        ¬ContDiffAt ℝ 1 Θ (T,0,0) := by
  obtain ⟨s⟩ := Start.exists
  refine ⟨(offset s).1,lifespan s,(flow s).U,(flow s).V,(flow s).H,(flow s).P,
    offset_pos s,lifespan_pos s,our_solution s,?_,?_,
    ⟨1+width s,fun _ h x k => confinement h x k⟩,fixed_blowup s,velocity_blowup s,?_⟩
  · intro f hf
    have hc := translate_c s (offset s)
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    exact hc.2.2.2
  · intro f i
    have h : f ∈ Sobolev.physical s := by
      simp only [Sobolev.physical,mem_insert_iff,mem_singleton_iff] at i ⊢
      exact i.imp_right (fun j => j.imp_right (fun k => Or.inl k))
    obtain ⟨⟨_,b⟩,_,d⟩ := Sobolev.five h
    exact ⟨fun t p => (b t (our_time p)).1,fun n => ⟨_,(d n).2.c,(d n).2.rep⟩⟩
  intro U V Θ P h e
  exact same_sobolev (s:=s) (w:=⟨U,V,Θ,P⟩) h e

end
end BoussinesqWholePlane
