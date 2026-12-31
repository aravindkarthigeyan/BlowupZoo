/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Atlas

/-!
# The pressure and the Eulerian equations of the constructed flow

Let `s : Start` be the sequence of stages, with limit time `s.expiry`. The module `Atlas` provides
the limiting Lagrangian fields `field s h` (displacement `d₁,d₂`, velocity `v₁,v₂`, acceleration
`a₁,a₂` and temperature `temp`) as functions of `(t,p)` with `t` the time and `p ∈ ℝ²` the material
label, the flow map `chart s (t,p) = (t, p + d(t,p))`, its inverse `label s`, and the physical
fields `value s h = field s h ∘ label s`. Everything is stated on the open space-time strip
`cylinder s.expiry = {(t,x) | 0 < t < s.expiry}`.

This module reconstructs a scalar pressure and verifies the equations. In labels the momentum
equation says that the covector `stress s = Jᵀ (a - (0,θ))`, with `J = I + D d` the deformation
gradient, is curl free (`form_symm`, from `curl_zero` and `exactPath`). Its line integral along
the segment from the label `0` is therefore a primitive `potential s` (the Poincaré lemma on the
plane), which is smooth jointly in `(t,p)` by differentiation under the integral. The pressure is
`pressure s = -(potential s ∘ label s)`, and `∇ pressure = -(a - (0,θ))` at the moved point
because `det J = 1`.

## Main definitions

* `average`, `partialX`: the parameter integral `x ↦ ∫₀¹ f(x,r) dr` and the partial derivative in
  `x` of a function on `E × ℝ`.
* `form`, `potential`, `pressure`: the label-space 1-form `Jᵀ (a - (0,θ))` at a fixed time, its
  primitive based at the label `0`, and the Eulerian pressure.
* `solution`: the quadruple `(U,V,H,P)` of physical velocity, temperature and pressure.

## Main results

* `average_smooth`: a parameter integral of a smooth integrand is smooth.
* `potential_grad`, `pressure_grad`: the gradients of the primitive and of the pressure.
* `smooth_solution`, `equations`: `solution s` is `C^∞` on `cylinder s.expiry` and solves the
  unforced inviscid Boussinesq equations at every point of it.
* `vertical_at`: the vertical temperature derivative at the central particle is the quantity
  `Converge.vertical` of the limiting material path.

Companion: Section 15 "Global coordinates and a scalar pressure", pages "Recovering the gradient
and its potential" and "The equations, confinement and the initial slice" (pp. 70-71).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}

section Integral
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E × ℝ → F}

/-- The parameter integral over the unit interval: `average f x = ∫₀¹ f (x,r) dr`, for a function
`f` on `E × ℝ` with values in a real normed space (Bochner interval integral). -/
def average (f : E × ℝ → F) (x : E) := ∫ r in (0:ℝ)..1, f (x,r)
/-- The partial derivative of `f : E × ℝ → F` in the first variable at the point `p`: the Fréchet
derivative of `f` at `p` restricted to the directions `(v,0)`, as a continuous linear map `E → F`.
It is `0` wherever `f` is not differentiable. -/
def partialX (f : E × ℝ → F) (p : E × ℝ) : Hom E F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [ProperSpace E] in
/-- If `f : E × ℝ → F` is `C^∞` at every point `(x,r)` with `x ∈ S`, then so is its partial
derivative `partialX f` in the first variable. -/
lemma partialX_smooth (h : ∀ p : E × ℝ, p.1 ∈ S → ContDiffAt ℝ ∞ f p) :
    ∀ p : E × ℝ, p.1 ∈ S → ContDiffAt ℝ ∞ (partialX f) p :=
  fun p hp => ((h p hp).fderiv_right (by simp)).clm_comp contDiffAt_const

/-- Differentiation under the integral sign. Let `E` be a proper normed space, `S ⊆ E` open and
`f : E × ℝ → F` be `C^∞` at every point `(x,r)` with `x ∈ S`. Then at each `x ∈ S` the function
`y ↦ ∫₀¹ f (y,r) dr` has Fréchet derivative `∫₀¹ ∂ₓf (x,r) dr`, that is `average (partialX f) x`. -/
lemma average_deriv (o : IsOpen S) (h : ∀ p : E × ℝ, p.1 ∈ S → ContDiffAt ℝ ∞ f p)
    {x : E} (a : x ∈ S) : HasFDerivAt (average f) (average (partialX f) x) x := by
  obtain ⟨r,b,c⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds a)
  have k : IsCompact (closedBall x r ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have d : ContinuousOn (partialX f) (closedBall x r ×ˢ Icc (0:ℝ) 1) :=
    fun q m => (partialX_smooth h q (c m.1)).continuousAt.continuousWithinAt
  obtain ⟨C,w⟩ := k.exists_bound_of_continuousOn d
  have l (y : E) (j : y ∈ S) : Continuous (fun t : ℝ => f (y,t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h (y,t) j).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have v : Continuous (fun t : ℝ => partialX f (x,t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (partialX_smooth h (x,t) a).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F:=fun y t => f (y,t)) (F':=fun y t => partialX f (y,t))
    (bound:=fun _ => C) (closedBall_mem_nhds x b)
    ((o.eventually_mem a).mono fun y j => (l y j).aestronglyMeasurable)
    ((l x a).intervalIntegrable _ _) v.aestronglyMeasurable _ intervalIntegrable_const
  · apply Eventually.of_forall
    intro t y j
    have i : HasFDerivAt (fun u : E => (u,t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact ((h (y,t) (c j)).differentiableAt (by simp)).hasFDerivAt.comp y i
  rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t j
  exact fun y e => w (y,t) ⟨e,Ioc_subset_Icc_self j⟩

/-- Let `E` be a proper normed space, `S ⊆ E` open and `f : E × ℝ → F` be `C^∞` at every
point `(x,r)` with `x ∈ S`. Then `x ↦ ∫₀¹ f (x,r) dr` is `C^∞` on `S`. Proved by induction on the
order from `average_deriv`; it gives the joint smoothness of the pressure primitive
(`potential_c`). -/
theorem average_smooth (o : IsOpen S) (h : ∀ p : E × ℝ, p.1 ∈ S → ContDiffAt ℝ ∞ f p) :
    ContDiffOn ℝ ∞ (average f) S := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x j => (average_deriv o h j).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
    refine ⟨fun x j => (average_deriv o h j).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih (partialX_smooth h)).congr fun _ j => (average_deriv o h j).fderiv

end Integral
end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}

/-- The label-space 1-form of the momentum equation at time `t`: the continuous linear functional
on the plane which sends `(w₁,w₂)` to `w₁ σ₁ + w₂ σ₂`, where `σ = stress s (t,x) = Jᵀ (a - (0,θ))`
at the label `x`. Here `J = I + D d` is the deformation gradient of the limiting flow, `a` its
acceleration and `θ` the temperature, all as functions of time and label. -/
def form (s : Start) (t : ℝ) (x : Plane) : Hom Plane ℝ := combine (stress s (t,x))

/-- The value of `form s t x` on the first basis vector `ex = (1,0)` is the first component of
`stress s (t,x)`. -/
lemma form_x (s : Start) (t : ℝ) (x : Plane) : form s t x ex = (stress s (t,x)).1 := by
  change (1:ℝ) * (stress s (t,x)).1 + 0 * (stress s (t,x)).2 = _
  rw [one_mul,zero_mul,add_zero]

/-- The value of `form s t x` on the second basis vector `ey = (0,1)` is the second component of
`stress s (t,x)`. -/
lemma form_y (s : Start) (t : ℝ) (x : Plane) : form s t x ey = (stress s (t,x)).2 := by
  change (0:ℝ) * (stress s (t,x)).1 + 1 * (stress s (t,x)).2 = _
  rw [zero_mul,one_mul,zero_add]

/-- For each component `h`, the label gradient `grad (field s h)` of the limiting Lagrangian field
is `C^∞` (jointly in time and label) at every point `z` with `0 < z.1 < s.expiry`. -/
lemma grad_c (h : Piece) (b : z ∈ cylinder s.expiry) :
    ContDiffAt ℝ ∞ (grad (field s h)) z := by
  have e := (smooth h b).fderiv_right (m:=∞) (by simp)
  exact (e.clm_apply contDiffAt_const).prodMk (e.clm_apply contDiffAt_const)

/-- The covector `stress s = Jᵀ (a - (0,θ))` is `C^∞` jointly in time and label at every point `z`
of the strip `0 < z.1 < s.expiry`. -/
lemma stress_c (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (stress s) z := by
  have j : ContDiffAt ℝ ∞ (J s) z :=
    contDiffAt_const.add ((grad_c d₁ b).prodMk (grad_c d₂ b))
  have k : ContDiffAt ℝ ∞ (force s) z :=
    (smooth a₁ b).prodMk ((smooth a₂ b).sub (smooth temp b))
  have a : ContDiff ℝ ∞ (fun u : Quad ℝ × Plane => times (turn u.1) u.2) := by
    unfold times pair turn
    fun_prop
  exact a.contDiffAt.comp z (j.prodMk k)

/-- For `0 < T < s.expiry` and `z = (t,p)` with `0 < t < T`, the covector `stress s z` is the
value at the label `p` and the time `t` (as a point of `[0,T]`) of the pulled back force
`Fᵀ (X'' - (0,θ))` (`pull`) of the limiting profile on `[0,T]`. It transfers identities of the
limit profile, such as `curl_zero`, to `stress`. -/
lemma stress_on (a : T<s.expiry) (ht : 0<T) (b : z ∈ cylinder T) :
    stress s z = spot (pull idP (profile a temp) (body (profile a))) z.2 (clampTime ht z.1) := by
  have e : force s z = spot (net (profile a temp) (body (profile a))) z.2 (clampTime ht z.1) := by
    rw [force,same a ht a₁ b,same a ht a₂ b,same a ht temp b]
    apply Prod.ext
    · exact (sub_zero _).symm
    rfl
  rw [stress,J_on a ht b,e]
  rfl

/-- For `0 < t < s.expiry` the 1-form `x ↦ form s t x` is a `C^∞` map from the plane to the
continuous linear functionals on the plane. -/
lemma form_c {t : ℝ} (a : t ∈ Ioo 0 s.expiry) : ContDiff ℝ ∞ (form s t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact combine_smooth.contDiffAt.comp x ((stress_c (s:=s) (z:=(t,x)) a).comp _
    (contDiffAt_const.prodMk contDiffAt_id))

/-- For `0 < t < s.expiry` the 1-form `form s t` is closed at every label `p`, on the basis vectors:
`∂₁` of its second component equals `∂₂` of its first component, written as
`D(form s t)(p) ex ey = D(form s t)(p) ey ex`. This is the vanishing of the curl of
`Fᵀ (X'' - (0,θ))` for the limit profile (`curl_zero` applied to `exactPath`). -/
lemma form_cross {t : ℝ} (a : t ∈ Ioo 0 s.expiry) (p : Plane) :
    fderiv ℝ (form s t) p ex ey = fderiv ℝ (form s t) p ey ex := by
  obtain ⟨T,ht,u,b⟩ := cut_zone (s:=s) (z:=(t,p)) a
  let g := pull idP (profile u temp) (body (profile u))
  have i : Good g := ((nice u).a.frame idP).turn.times ((nice u).net (reg u temp))
  let w := clampTime ht t
  have e (x : Plane) : stress s (t,x) = spot g x w := stress_on u ht (z:=(t,x)) b
  let X := ContinuousLinearMap.apply ℝ ℝ ex
  let Y := ContinuousLinearMap.apply ℝ ℝ ey
  have f : ⇑X ∘ form s t = ⇑(timeEval w) ∘ g.1 := funext fun x =>
    (form_x s t x).trans (congrArg Prod.fst (e x))
  have k : ⇑Y ∘ form s t = ⇑(timeEval w) ∘ g.2 := funext fun x =>
    (form_y s t x).trans (congrArg Prod.snd (e x))
  have r := column_map (form_c a) X ey
  have l := column_map (form_c a) Y ex
  rw [f,column_map i.x] at r
  rw [k,column_map i.y] at l
  have h := congrArg (fun f : Scalar T => f p w)
    (curl_zero (matches_data u) (exactPath u ht))
  have d : column ex g.2 p w - column ey g.1 p w = 0 := h
  exact (congrFun l p).symm.trans ((sub_eq_zero.mp d).trans (congrFun r p))

/-- For `0 < t < s.expiry` the derivative of the 1-form `form s t` at any label `p` is symmetric:
`D(form s t)(p) x y = D(form s t)(p) y x` for all vectors `x`, `y` of the plane. This is the
hypothesis of the Poincaré lemma used in `potential_dx`. -/
lemma form_symm {t : ℝ} (a : t ∈ Ioo 0 s.expiry) (p x y : Plane) :
    fderiv ℝ (form s t) p x y = fderiv ℝ (form s t) p y x := by
  let L := fderiv ℝ (form s t) p
  change L x y = L y x
  rw [Temporal.split L x,Temporal.split L y]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [Temporal.split (L ex) y,Temporal.split (L ey) y,
      Temporal.split (L ex) x,Temporal.split (L ey) x,show L ex ey = L ey ex from form_cross a p]
  simp only [smul_eq_mul]
  ring

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}

/-- The material pressure primitive, based at label zero: `potential s (t,p)` is the line integral
of the 1-form `form s t` along the straight segment from the label `0` to the label `p`, that is
`∫₀¹ ⟨stress s (t, r p), p⟩ dr`. By `potential_grad` its label gradient is `stress s`. -/
def potential (s : Start) (z : ST) :=
  ∫ᶜ x in .segment (0 : Plane) z.2, form s z.1 x

/-- The primitive `potential s` is `C^∞` jointly in time and label at every point `z` with
`0 < z.1 < s.expiry` (by `average_smooth`, the strip being open in the proper space `ℝ × ℝ²`). -/
lemma potential_c (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (potential s) z := by
  let f : ST × ℝ → ℝ := fun p => form s p.1.1 (p.2 • p.1.2) p.1.2
  have e : potential s = average f := by
    funext y
    rw [potential,curveIntegral_segment]
    simp only [AffineMap.lineMap_apply_module,smul_zero,zero_add,sub_zero]
    rfl
  rw [e]
  have a : ∀ p : ST × ℝ, p.1 ∈ cylinder s.expiry → ContDiffAt ℝ ∞ f p := by
    intro p j
    let u : ST × ℝ → ST := fun p => (p.1.1,p.2 • p.1.2)
    have i : ContDiff ℝ ∞ u := by unfold u;fun_prop
    exact (combine_smooth.contDiffAt.comp p
      ((stress_c (s:=s) (z:=u p) j).comp p i.contDiffAt)).clm_apply contDiffAt_fst.snd
  exact (average_smooth (cylinder_open _) a).contDiffAt ((cylinder_open _).mem_nhds b)

/-- For `0 < t < s.expiry` and every label `x`, the function `p ↦ potential s (t,p)` has Fréchet
derivative `form s t x` at `x`: the segment integral of the closed 1-form `form s t` is a
primitive of it on the whole plane. -/
lemma potential_dx {t : ℝ} (a : t ∈ Ioo 0 s.expiry) (x : Plane) :
    HasFDerivAt (fun p => potential s (t,p)) (form s t x) x := by
  let h := form_c (s:=s) a
  have d := (convex_univ : Convex ℝ (univ : Set Plane))
    |>.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      («ω»:=form s t) (dω:=fderiv ℝ (form s t))
      (fun p _ => (h.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
      (fun p _ u _ v _ => form_symm a p u v) (mem_univ 0) (mem_univ x)
  exact d.hasFDerivAt (univ_mem)

/-- At every `z` with `0 < z.1 < s.expiry` the label gradient of the primitive is the stress
covector: `grad (potential s) z = stress s z = Jᵀ (a - (0,θ))` at `z`. -/
lemma potential_grad (b : z ∈ cylinder s.expiry) : grad (potential s) z = stress s z := by
  have a : HasFDerivAt (fun p => (z.1,p)) (ContinuousLinearMap.inr ℝ ℝ Plane) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have k : DifferentiableAt ℝ (potential s) z := (potential_c b).differentiableAt (by simp)
  have e := k.hasFDerivAt.comp z.2 a
  change HasFDerivAt (fun p => potential s (z.1,p)) _ _ at e
  have h := e.unique (potential_dx (s:=s) b z.2)
  exact Prod.ext ((DFunLike.congr_fun h ex).trans (form_x s _ _))
    ((DFunLike.congr_fun h ey).trans (form_y s _ _))

/-- The Eulerian pressure of the constructed flow: `pressure s = -(potential s ∘ label s)`, the
negative of the primitive `potential s` read at the label of the physical point `(t,x)`. The sign
makes `∇ pressure = -(a - (0,θ))` at the moved point (`pressure_grad`). -/
def pressure (s : Start) (z : ST) := -(read s (potential s) z)

/-- The pressure `pressure s` is `C^∞` in `(t,x)` at every point `z` with `0 < z.1 < s.expiry`. -/
lemma pressure_c (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (pressure s) z :=
  ((potential_c (s:=s) (z:=label s z) b).comp z (label_c b)).neg

/-- For `z = (t,p)` with `0 < t < s.expiry`, the spatial gradient of the pressure at the moved point
`chart s z = (t, p + d(t,p))` is `-force s z = -(a₁, a₂ - θ)` evaluated at `z`: minus the
acceleration plus the buoyancy `(0,θ)`. It follows from `potential_grad`, the chain rule
`grad_read` and `det J = 1`, which cancels `Jᵀ` against the inverse transpose. -/
lemma pressure_grad (b : z ∈ cylinder s.expiry) : grad (pressure s) (chart s z) = -force s z := by
  have a := grad_read ((potential_c b).differentiableAt (by simp)) b
  rw [potential_grad b,stress,covec_push (det_one b)] at a
  have h : DifferentiableAt ℝ (read s (potential s)) (chart s z) :=
    ((potential_c (s:=s) (z:=label s (chart s z)) b).comp _
      (label_at b)).differentiableAt (by simp)
  rw [←a]
  change grad (-(read s (potential s))) (chart s z) = _
  rw [grad,h.hasFDerivAt.neg.fderiv]
  rfl

end Atlas

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}

/-- The constructed physical fields `(U,V,H,P)`: `U`, `V` are the two velocity components
`value s v₁`, `value s v₂` and `H` is the temperature `value s temp` (Lagrangian fields composed
with `label s`), and `P = pressure s`. They are functions of `(t,x)` on all of `ℝ × ℝ²`, but only
their restriction to `0 < t < s.expiry` is meaningful. -/
def solution (s : Start) : Limit.Fields :=
  ⟨value s v₁,value s v₂,value s temp,pressure s⟩

/-- The four fields of `solution s` are `C^∞` on the open strip
`cylinder s.expiry = {(t,x) | 0 < t < s.expiry}`. -/
theorem smooth_solution (s : Start) : (solution s).smooth (cylinder s.expiry) :=
  ⟨fun _ h => (value_c v₁ h).contDiffWithinAt,fun _ h => (value_c v₂ h).contDiffWithinAt,
    fun _ h => (value_c temp h).contDiffWithinAt,fun _ h => (pressure_c h).contDiffWithinAt⟩

/-- For each component `h` and each `z = (t,p)` with `0 < t < s.expiry`, the material derivative
`∂ₜ + U ∂₁ + V ∂₂` (along the constructed velocity) of the physical field `value s h`, taken at
the moved point `chart s z`, equals the time derivative at fixed label `rate (field s h) z`. -/
lemma material_value (h : Piece) (b : z ∈ cylinder s.expiry) :
    Slow.material (value s v₁) (value s v₂) (value s h) (chart s z) = rate (field s h) z :=
  material_read ((smooth h b).differentiableAt (by simp)) b

/-- For `z = (t,p)` with `0 < t < s.expiry`, the fields `solution s` satisfy the four unforced
inviscid Boussinesq equations (`Fields.solvesAt`) at the moved point `chart s z`. -/
lemma satisfies (b : z ∈ cylinder s.expiry) : (solution s).solvesAt (chart s z) := by
  have p := pressure_grad b
  have x : Slow.baseD Slow.hor (pressure s) (chart s z) = -field s a₁ z := congrArg Prod.fst p
  have y : Slow.baseD Slow.ver (pressure s) (chart s z) =
      -(field s a₂ z - field s temp z) := congrArg Prod.snd p
  unfold Limit.Fields.solvesAt
  simp only [solution,material_value _ b,x,y,(velocities b).1,(velocities b).2,advected b,
    value_at b temp]
  exact ⟨by ring,by ring,True.intro,divergence b⟩

/-- Full unforced Eulerian equations, everywhere on the plane for every
interior time of the construction interval: at every `z = (t,x)` with `0 < t < s.expiry` the
fields `(U,V,H,P) = solution s` satisfy `D_t U + ∂₁P = 0`, `D_t V + ∂₂P = H`, `D_t H = 0` and
`∂₁U + ∂₂V = 0`, where `D_t = ∂ₜ + U∂₁ + V∂₂` (`Fields.solvesAt`). Obtained from `satisfies`
because `chart s` maps the strip onto itself. -/
theorem equations (b : z ∈ cylinder s.expiry) : (solution s).solvesAt z := by
  have i := satisfies (s:=s) (z:=label s z) b
  rwa [right b] at i

/-- For `0 < t < T < s.expiry`, minus the vertical derivative `∂₂H` of the constructed temperature
at the position `chart s (t,0)` of the particle with label `0` equals
`Converge.vertical (profile a)` at the time `t` (as a point of `[0,T]`), which is minus the second
component of `(adj F)ᵀ ∇θ` at the label `0`, with `F = I + D X` the deformation gradient and `θ`
the temperature of the limit profile on `[0,T]` (label derivatives). This identifies the Eulerian
quantity with the Lagrangian one whose growth is estimated in `Proof/Impact.lean`,
`Proof/Lasting.lean` and `Proof/Rate.lean`. -/
lemma vertical_at (a : T<s.expiry) (ht : 0<T) {t : ℝ} (b : t ∈ Ioo 0 T) :
    -Slow.baseD Slow.ver (solution s).H (chart s (t,0)) =
      Converge.vertical (profile a) (clampTime ht t) := by
  have k : (t,(0:Plane)) ∈ cylinder s.expiry := ⟨b.1,b.2.trans a⟩
  change -(grad (value s temp) (chart s (t,0))).2 = _
  rw [grad_value temp k,J_on a ht b,grad_on a ht temp b]
  rfl

end Atlas

end
end BoussinesqWholePlane.Fiber
