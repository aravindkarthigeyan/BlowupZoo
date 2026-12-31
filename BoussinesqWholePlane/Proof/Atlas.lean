/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Mass

/-!
# The particle map as a global change of coordinates

The limit of the sequence of stages built over `s : Start` is a Lagrangian solution given by
seven scalar components (`Piece`: displacement `d₁,d₂`, velocity `v₁,v₂`, acceleration `a₁,a₂` and
the advected scalar `temp`) as functions of the label in the plane and of time in
`[0, s.expiry]`, where `s.expiry = sup_n τ_n` is the limit time `S_*` of the stages
(`Proof/Steps.lean`). This module turns them into functions on space-time `ST = ℝ × Plane` (time
first), shows that for every time `t ∈ (0, s.expiry)` the particle map `p ↦ p + d(t,p)` is a
bijection of the plane, smooth with smooth inverse jointly in space-time, and converts label
derivatives into Eulerian ones. The pressure and the Eulerian equations are derived from these
facts in `Proof/Eulerian.lean`.

Throughout, "time in `(0, s.expiry)`" is the hypothesis `z ∈ cylinder s.expiry`, and norms on
`Plane = ℝ × ℝ` are sup norms.

## Main definitions

* `Atlas.field`: a Lagrangian component as a function on space-time, in label coordinates.
* `Atlas.pos`, `Atlas.chart`: the particle map at a fixed time and its space-time version.
* `Atlas.J`, `Atlas.V`: deformation gradient `I + ∇d` and label gradient of the velocity.
* `Atlas.grad`, `Atlas.rate`: spatial gradient and time derivative of a function on space-time.
* `Atlas.label`: the inverse of `chart`; `Atlas.read`, `Atlas.value`: Eulerian representatives.

## Main results

* `Atlas.global_inverse`: a smooth map of the plane with invertible derivative and bounded
  displacement from the identity is bijective.
* `Atlas.smooth_inverse`: a local left inverse of a smooth map with invertible derivative is
  smooth.
* `Atlas.det_one`, `Atlas.bij`, `Atlas.label_c`: the particle map has unit Jacobian, is bijective
  and has a smooth space-time inverse.
* `Atlas.read_deriv`, `Atlas.grad_read`, `Atlas.material_read`: Eulerian gradient and material
  derivative in terms of label derivatives.
* `Atlas.divergence`: the Eulerian velocity is divergence free.

This formalizes the companion part "The physical plane": page 69 ("Why the inverse is global")
and the change-of-coordinates formulas used on page 70 ("Recovering the gradient and its
potential").
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}

/-- A `C^∞` map `g` of the plane whose derivative at every point is an invertible linear map and
whose displacement from the identity is bounded (`‖g x - x‖ ≤ R` for all `x`, sup norm) is a
bijection of the plane. Properness gives a covering, which we trivialize by
lifting the identity and using uniqueness of a second lift. -/
lemma global_inverse {g : Plane → Plane} (a : ContDiff ℝ ∞ g)
    (d : ∀ x, ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt g (L : Hom Plane Plane) x)
    (b : ∃ R, ∀ x, ‖g x-x‖ ≤ R) : Function.Bijective g := by
  obtain ⟨R,b⟩ := b
  have h : IsProperMap g := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨a.continuous,?_⟩
    intro K k
    obtain ⟨r,t⟩ := k.isBounded.exists_norm_le
    apply (isCompact_closedBall (0:Plane) (r+R)).of_isClosed_subset
      (k.isClosed.preimage a.continuous)
    intro x u
    rw [mem_closedBall,dist_zero_right]
    calc
      ‖x‖ = ‖g x - (g x-x)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (t _ u) (b x))
  have l (x : Plane) : ∃ φ : OpenPartialHomeomorph Plane Plane, x ∈ φ.source ∧ ⇑φ = g := by
    obtain ⟨L,e⟩ := d x
    exact ⟨_,a.contDiffAt.mem_toOpenPartialHomeomorph_source e (by simp),rfl⟩
  have c : IsCoveringMap g := by
    apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
    apply h.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    · intro x _
      exact (h.isCompact_preimage isCompact_singleton).finite
        (IsDiscrete.of_openPartialHomeomorph g subset_rfl (fun y _ => l y))
    intro x _
    obtain ⟨q,r,u⟩ := l x
    exact ⟨q,r,u.symm⟩
  obtain ⟨q,⟨i,j⟩,_⟩ := c.existsUnique_continuousMap_lifts (ContinuousMap.id Plane) (g 0) 0 rfl
  have r : ∀ x, g (q x) = x := fun x => congrFun j x
  let v : C(Plane, Plane) := ⟨g,a.continuous⟩
  have e := c.existsUnique_continuousMap_lifts v 0 0 rfl
  have z : q.comp v = ContinuousMap.id Plane :=
    e.unique ⟨i,funext fun x => r (g x)⟩ ⟨rfl,rfl⟩
  have s : Function.LeftInverse q g := fun x => DFunLike.congr_fun z x
  exact ⟨s.injective,fun x => ⟨q x,r x⟩⟩

/-- Local inverse function theorem in the form used for the label map: let `E` be a real Banach
space, `f : E → E` be `C^∞` at `x` with derivative at `x` an invertible continuous linear map `L`,
and `g` be a left inverse of `f` near `x` (`g (f y) = y` for all `y` in a neighbourhood of `x`).
Then `g` is `C^∞` at `f x`. -/
lemma smooth_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {x : E} {L : E ≃L[ℝ] E} (c : ContDiffAt ℝ ∞ f x)
    (h : HasFDerivAt f (L : Hom E E) x)
    (l : ∀ᶠ y in 𝓝 x, g (f y) = y) : ContDiffAt ℝ ∞ g (f x) := by
  exact (c.to_localInverse h (by simp)).congr_of_eventuallyEq
    ((c.hasStrictFDerivAt h (by simp)).localInverse_unique l)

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

/-- The real `2 × 2` matrix `F` (stored by rows) as a continuous linear map of the plane,
`x ↦ F x`; it is built from the two columns `(F₁₁,F₂₁)` and `(F₁₂,F₂₂)` of `F`. -/
def linear (F : Quad ℝ) : Hom Plane Plane :=
  combine ((F.1.1,F.2.1),(F.1.2,F.2.2))

/-- The linear map `linear F` acts as matrix times vector: `linear F x = times F x`, i.e.
`(F₁₁ x₁ + F₁₂ x₂, F₂₁ x₁ + F₂₂ x₂)`. -/
lemma linear_on (F : Quad ℝ) (x : Plane) : linear F x = times F x := by
  apply Prod.ext
  · change x.1*F.1.1 + x.2*F.1.2 = F.1.1*x.1 + F.1.2*x.2
    ring
  change x.1*F.2.1 + x.2*F.2.2 = F.2.1*x.1 + F.2.2*x.2
  ring

/-- The determinant of the linear map `linear F` is the matrix determinant
`det F = F₁₁ F₂₂ - F₁₂ F₂₁`. This is `LinearMap.det_toLin` (with `Matrix.det_fin_two_of`)
specialized to the matrix of `linear F` in the basis `Module.Basis.finTwoProd ℝ`. -/
lemma linear_det (F : Quad ℝ) : LinearMap.det (linear F).toLinearMap = det F := by
  let b := Module.Basis.finTwoProd ℝ
  have i : (linear F).toLinearMap = Matrix.toLin b b !![F.1.1,F.1.2;F.2.1,F.2.2] := by
    apply LinearMap.ext
    intro x
    change linear F x = _
    rw [linear_on,Matrix.toLin_finTwoProd_apply]
    rfl
  rw [i,LinearMap.det_toLin,Matrix.det_fin_two_of]
  rfl

variable {F : Quad ℝ}
/-- If `det F = 1` then `F (cof F x) = x` for every `x` in the plane, where `cof F` is the
adjugate of `F`: the adjugate is a right inverse. -/
lemma cancel_a (h : det F = 1) (x : Plane) : linear F (linear (cof F) x) = x := by
  rw [linear_on,linear_on,times_cof,h]
  simp [byScalar]

/-- If `det F = 1` then `cof F (F x) = x` for every `x` in the plane: the adjugate `cof F` is a
left inverse of `F`. -/
lemma cancel_b (h : det F = 1) (x : Plane) : linear (cof F) (linear F x) = x := by
  rw [linear_on,linear_on,cof_times,h]
  simp [byScalar]

/-- For a real `2 × 2` matrix `F` with `det F = 1`, the continuous linear equivalence of the plane
with forward map `linear F` (`x ↦ F x`) and inverse `linear (cof F)` (the adjugate). -/
def invLin (h : det F = 1) : Plane ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofContinuousLinearMap (linear F) (linear (cof F))
    (ContinuousLinearMap.ext (cancel_a h)) (ContinuousLinearMap.ext (cancel_b h))

/-- The space-time linear map `(τ,ξ) ↦ (τ, τ v + F ξ)` on `ST = ℝ × Plane` (time first). With `F`
the deformation gradient and `v` the particle velocity this is the derivative of the space-time
particle map `chart` (`chart_d`). -/
def lift (F : Quad ℝ) (v : Plane) : Hom ST ST :=
  dt.prod (dt.smulRight v + (linear F).comp ds)

/-- The space-time linear map `(τ,ξ) ↦ (τ, cof F (ξ - τ v))` on `ST = ℝ × Plane`, where `cof F` is
the adjugate of `F`. When `det F = 1` it is the two-sided inverse of `lift F v` (`cancel_up`,
`cancel_down`). -/
def down (F : Quad ℝ) (v : Plane) : Hom ST ST :=
  dt.prod ((linear (cof F)).comp (ds - dt.smulRight v))

/-- Evaluation formula: `lift F v z = (z.1, z.1 • v + F z.2)` for `z = (τ,ξ)` in space-time. -/
lemma lift_on (F : Quad ℝ) (v : Plane) (z : ST) :
    lift F v z = (z.1,z.1 • v + linear F z.2) := rfl
/-- Evaluation formula: `down F v z = (z.1, cof F (z.2 - z.1 • v))` for `z = (τ,ξ)` in
space-time. -/
lemma down_on (F : Quad ℝ) (v : Plane) (z : ST) :
    down F v z = (z.1,linear (cof F) (z.2-z.1 • v)) := rfl

/-- If `det F = 1` then `lift F v (down F v z) = z` for every velocity `v` and every space-time
vector `z`. -/
lemma cancel_up (h : det F=1) (v : Plane) (z : ST) : lift F v (down F v z) = z := by
  rw [lift_on,down_on]
  simp only [cancel_a h,add_sub_cancel,Prod.mk.eta]

/-- If `det F = 1` then `down F v (lift F v z) = z` for every velocity `v` and every space-time
vector `z`. -/
lemma cancel_down (h : det F=1) (v : Plane) (z : ST) : down F v (lift F v z) = z := by
  rw [down_on,lift_on]
  simp [cancel_b h]

/-- For `det F = 1` and any `v` in the plane, the continuous linear equivalence of space-time
`ST = ℝ × Plane` with forward map `lift F v`, `(τ,ξ) ↦ (τ, τ v + F ξ)`, and inverse `down F v`. It
serves as the invertible derivative of `chart` in `label_at`. -/
def moving (h : det F = 1) (v : Plane) : ST ≃L[ℝ] ST :=
  ContinuousLinearEquiv.ofContinuousLinearMap (lift F v) (down F v)
    (ContinuousLinearMap.ext (cancel_up h v)) (ContinuousLinearMap.ext (cancel_down h v))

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
variable (s : Start) {z : ST}

/-- The Lagrangian component `h` of the limiting solution attached to `s` (`h` is one of the
displacement components `d₁`, `d₂`, velocity components `v₁`, `v₂`, acceleration components `a₁`,
`a₂`, or the advected scalar `temp`), as a real function on space-time `ST = ℝ × Plane` in label
coordinates: `field s h (t,p) = allTime s h p (clamp t)`, where the real time `t` is first clamped
to `[0, s.expiry]`. Hence it is constant in time outside `[0, s.expiry]`; the differential
statements of this module concern `t` in the open interval `(0, s.expiry)`, i.e. points of
`cylinder s.expiry`. -/
def field (h : Piece) : ST → ℝ := realTime s.duration (Temporal.row (allTime s h))
/-- The particle map at real time `t`: the label `p` is sent to its position
`p + (d₁(t,p), d₂(t,p))`, where `d₁`, `d₂` are the displacement components `field s d₁`,
`field s d₂`. -/
def pos (t : ℝ) (p : Plane) := p + (field s d₁ (t,p),field s d₂ (t,p))
/-- The space-time particle map `(t,p) ↦ (t, pos s t p)` from label coordinates to physical
(Eulerian) coordinates; time is unchanged. -/
def chart (z : ST) : ST := (z.1,pos s z.1 z.2)
/-- The particle velocity `(v₁,v₂)` at the space-time label point `z`, in label coordinates. -/
def speed (z : ST) : Plane := (field s v₁ z,field s v₂ z)
/-- The vector `(a₁, a₂ - θ)` at the space-time label point `z`: particle acceleration minus the
buoyancy `(0,θ)`, where `θ = field s temp`. In the Boussinesq momentum equation this is minus the
pressure gradient (`pressure_grad` in `Proof/Eulerian.lean`). -/
def force (z : ST) : Plane := (field s a₁ z,field s a₂ z - field s temp z)

/-- The spatial gradient `(∂₁ f, ∂₂ f)` at `z` of a real function `f` on space-time
`ST = ℝ × Plane`: the Fréchet derivative of `f` at `z` applied to `(0,ex)` and `(0,ey)`. It is
`(0,0)` where `f` is not differentiable at `z`. -/
def grad (f : ST → ℝ) (z : ST) : Plane :=
  (fderiv ℝ f z (0,ex),fderiv ℝ f z (0,ey))
/-- The deformation gradient `J = I + ∇(d₁,d₂)` of the particle map at the space-time label point
`z`, as a real `2 × 2` matrix stored by rows: row `i` is `eᵢ + grad dᵢ`. -/
def J (z : ST) : Quad ℝ := unit + (grad (field s d₁) z,grad (field s d₂) z)
/-- The label gradient of the velocity at the space-time label point `z`: the real `2 × 2` matrix
with rows `grad v₁` and `grad v₂` (derivatives with respect to the label). -/
def V (z : ST) : Quad ℝ := (grad (field s v₁) z,grad (field s v₂) z)
/-- The vector `Jᵀ (a₁, a₂ - θ)` at the space-time label point `z`: the covector `force s z`
pulled back to label coordinates by the transpose of the deformation gradient `J s z`. It is the
label gradient of the potential constructed in `Proof/Eulerian.lean` (`potential_grad`). -/
def stress (z : ST) := times (turn (J s z)) (force s z)

variable {s}

/-- Every space-time point `z` with time in `(0, s.expiry)` lies in `cylinder T`, i.e. has time
in `(0,T)`, for some `T` with `0 < T < s.expiry`. In this module it reduces statements on
`(0, s.expiry)` to the intervals `[0,T]`, `T < s.expiry`, on which the profiles `profile` live. -/
lemma cut_zone (b : z ∈ cylinder s.expiry) :
    ∃ T : ℝ, ∃ (_ : 0<T) (_ : T<s.expiry), z ∈ cylinder T := by
  obtain ⟨T,u,w⟩ := exists_between b.2
  exact ⟨T,b.1.trans u,w,b.1,u⟩

/-- For `0 < T < s.expiry` and `z` with time in `(0,T)`, the component `field s h` at `z` equals
the value at `z` of the profile `profile a h` on `[0,T]` (read through `realTime`): the whole-time
field restricts to the profile of each shorter interval. -/
lemma same (a : T<s.expiry) (ht : 0<T) (h : Piece) (b : z ∈ cylinder T) :
    field s h z = realTime ht (Temporal.row (profile a h)) z := by
  rw [←compatible a h]
  have u : clampTime s.duration z.1 = toTime a.le (clampTime ht z.1) := by
    have q := clamp_eq s.duration ⟨z.1,b.1.le,(b.2.trans a).le⟩
    have j := clamp_eq ht ⟨z.1,b.1.le,b.2.le⟩
    exact q.trans (congrArg (toTime a.le) j.symm)
  exact congrArg (⇑(allTime s h z.2)) u

/-- For `0 < T < s.expiry` and `z` with time in `(0,T)`, `field s h` coincides with the
space-time function of the profile `profile a h` on a neighbourhood of `z`. -/
lemma same_near (a : T<s.expiry) (ht : 0<T) (h : Piece) (b : z ∈ cylinder T) :
    field s h =ᶠ[𝓝 z] realTime ht (Temporal.row (profile a h)) :=
  ((cylinder_open T).eventually_mem b).mono fun _ k => same a ht h k

/-- Each component `field s h` is `C^∞` jointly in time and label at every space-time point `z`
with time in `(0, s.expiry)`. -/
lemma smooth (h : Piece) (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (field s h) z := by
  obtain ⟨T,ht,t,q⟩ := cut_zone b
  apply ((jointly (matches_data t) (exactPath t ht) (frozen ht t) h).contDiffAt
    ((cylinder_open _).mem_nhds q)).congr_of_eventuallyEq
  exact same_near t ht h q

/-- For `0 < T < s.expiry` and `z = (t,p)` with `t ∈ (0,T)`, the spatial gradient of
`field s h` at `z` is the value at the label `p` and time `t` of the plane gradient
`Fiber.grad idP (profile a h)` of the profile on `[0,T]`. -/
lemma grad_on (a : T<s.expiry) (ht : 0<T) (h : Piece) (b : z ∈ cylinder T) :
    grad (field s h) z = spot (Fiber.grad idP (profile a h)) z.2 (clampTime ht z.1) := by
  have c : DifferentiableAt ℝ (field s h) z :=
    (smooth h (show z ∈ cylinder s.expiry from ⟨b.1,b.2.trans a⟩)).differentiableAt (by simp)
  have d : HasFDerivAt (fun p => (z.1,p)) (ContinuousLinearMap.inr ℝ ℝ Plane) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have i := c.hasFDerivAt.comp z.2 d
  have e : field s h ∘ (fun p => (z.1,p)) =
      ⇑(timeEval (clampTime ht z.1)) ∘ profile a h := by
    funext p
    exact same a ht h (z:=(z.1,p)) b
  rw [e] at i
  have u := (timeEval (clampTime ht z.1)).hasFDerivAt.comp z.2
    ((reg a h).differentiable (by simp) z.2).hasFDerivAt
  exact Prod.ext (DFunLike.congr_fun (i.unique u) ex) (DFunLike.congr_fun (i.unique u) ey)

/-- For `0 < T < s.expiry` and `z = (t,p)` with `t ∈ (0,T)`, the deformation gradient `J s z` is
the value at `(p,t)` of the matrix field `frame idP x = I + Dx`, where `x` is the displacement
part of `body (profile a)`. -/
lemma J_on (a : T<s.expiry) (ht : 0<T) (b : z ∈ cylinder T) :
    J s z = entries (frame idP (body (profile a)).1) z.2 (clampTime ht z.1) :=
  congrArg₂ (fun x y : Plane => unit+(x,y)) (grad_on a ht d₁ b) (grad_on a ht d₂ b)

/-- Incompressibility in label coordinates: `det (J s z) = 1` at every space-time point `z` with
time in `(0, s.expiry)`. -/
lemma det_one (b : z ∈ cylinder s.expiry) : det (J s z) = 1 := by
  obtain ⟨T,ht,t,q⟩ := cut_zone b
  rw [J_on t ht q]
  exact congrArg (fun f : Scalar T => f z.2 (clampTime ht z.1)) (incompressible ht t)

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

/-- The time derivative `∂ₜ f` at `z` of a real function `f` on space-time `ST = ℝ × Plane`: the
Fréchet derivative of `f` at `z` applied to `(1,0)` (zero where `f` is not differentiable). In
label coordinates this is the derivative along a particle path. -/
def rate (f : ST → ℝ) (z : ST) := fderiv ℝ f z (1,0)

/-- For any `f : ST → ℝ` and space-time vectors `z`, `w = (τ,ξ)`, the Fréchet derivative splits
into time and space parts: `Df(z) w = τ * rate f z + grad f z · ξ`, with `·` the dot product
`pair`. No differentiability hypothesis is needed (both sides vanish otherwise). -/
lemma decomposition (f : ST → ℝ) (z w : ST) :
    fderiv ℝ f z w = w.1 * rate f z + pair (grad f z) w.2 := by
  let L := fderiv ℝ f z
  have e : w = w.1 • ((1,0) : ST) + w.2.1 • ((0,ex) : ST) +
      w.2.2 • ((0,ey) : ST) := by simp [ex,ey]
  calc
    _ = L (w.1 • ((1,0) : ST) + w.2.1 • ((0,ex) : ST) +
        w.2.2 • ((0,ey) : ST)) := congrArg L e
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul,L,rate,pair,grad];ring

/-- Let `0 < T` and let `f`, `g` be scalar fields on `Plane × [0,T]` that are `C^∞` as maps from
the plane into `C([0,T],ℝ)` (`Reg`) and satisfy `Step ht f g`, i.e. `g` is the time derivative of
`f` in integral form: `f p t - f p 0 = ∫₀ᵗ g p s ds` for all `p` and `t ∈ [0,T]`. Then at every
space-time point `z = (t,p)` with `t ∈ (0,T)` the time derivative `rate` of the space-time
function `(t,p) ↦ f p t` equals `g p t`. -/
lemma rate_from {f g : Scalar T} (i : Reg f) (j : Reg g) (h : Step ht f g) (b : z ∈ cylinder T) :
    rate (realTime ht (Temporal.row f)) z = realTime ht (Temporal.row g) z := by
  rw [rate,(Temporal.derivative i j h b).fderiv,total_val]
  simp

/-- For `0 < T < s.expiry`, if the profiles on `[0,T]` of the components `h` and `k` satisfy
`Step ht (profile a h) (profile a k)`, then `∂ₜ (field s h) = field s k` at every space-time point
`z` with time in `(0,T)`. -/
lemma along (a : T<s.expiry) (ht : 0<T) {h k : Piece}
    (i : Step ht (profile a h) (profile a k)) (b : z ∈ cylinder T) :
    rate (field s h) z = field s k z := by
  rw [same a ht k b,←rate_from (reg a h) (reg a k) i b]
  exact DFunLike.congr_fun (same_near a ht h b).fderiv_eq _

/-- At every space-time label point with time in `(0, s.expiry)` the velocity is the time
derivative of the displacement: `∂ₜ d₁ = v₁` and `∂ₜ d₂ = v₂`. -/
lemma positions (b : z ∈ cylinder s.expiry) :
    rate (field s d₁) z = field s v₁ z ∧ rate (field s d₂) z = field s v₂ z := by
  obtain ⟨_,ht,t,q⟩ := cut_zone b
  exact ⟨along t ht (motion ht t).pos.x q,along t ht (motion ht t).pos.y q⟩

/-- At every space-time label point with time in `(0, s.expiry)` the acceleration is the time
derivative of the velocity: `∂ₜ v₁ = a₁` and `∂ₜ v₂ = a₂`. -/
lemma velocities (b : z ∈ cylinder s.expiry) :
    rate (field s v₁) z = field s a₁ z ∧ rate (field s v₂) z = field s a₂ z := by
  obtain ⟨_,ht,t,q⟩ := cut_zone b
  exact ⟨along t ht (motion ht t).vel.x q,along t ht (motion ht t).vel.y q⟩

/-- The scalar `θ = field s temp` is constant along particle paths: `∂ₜ θ = 0` at every space-time
label point with time in `(0, s.expiry)`. -/
lemma advected (b : z ∈ cylinder s.expiry) : rate (field s temp) z = 0 := by
  obtain ⟨_,ht,t,q⟩ := cut_zone b
  have e := rate_from (reg t temp) (show Reg (0:Scalar _) from contDiff_const)
    (frozen ht t) q
  exact (DFunLike.congr_fun (same_near t ht temp q).fderiv_eq _).trans e

/-- At every space-time label point `z` with time in `(0, s.expiry)` the trace of
`spatial (J s z) (V s z) = V · adj J` vanishes. Since `det J = 1` this matrix is `V J⁻¹`, the
velocity gradient in physical coordinates, so this is the divergence-free condition written in
label coordinates. -/
lemma volume_rate (b : z ∈ cylinder s.expiry) :
    (spatial (J s z) (V s z)).1.1 + (spatial (J s z) (V s z)).2.2 = 0 := by
  obtain ⟨T,ht,t,q⟩ := cut_zone b
  rw [J_on t ht q,V,grad_on t ht v₁ q,grad_on t ht v₂ q]
  exact congrArg (fun g : Scalar T => g z.2 (clampTime ht z.1))
    (trace_zero (motion ht t) (nice t) (incompressible ht t))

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

/-- The space-time particle map `chart s` is `C^∞` at every point `z` with time in
`(0, s.expiry)`. -/
lemma chart_c (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (chart s) z :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add ((smooth d₁ b).prodMk (smooth d₂ b)))

/-- At every `z` with time in `(0, s.expiry)` the space-time particle map `chart s` has Fréchet
derivative `lift (J s z) (speed s z)`, i.e. `(τ,ξ) ↦ (τ, τ v + J ξ)` with `v` the particle velocity
and `J` the deformation gradient at `z`. -/
lemma chart_d (b : z ∈ cylinder s.expiry) :
    HasFDerivAt (chart s) (lift (J s z) (speed s z)) z := by
  have i := ((smooth d₁ b).differentiableAt (by simp)).hasFDerivAt
  have j := ((smooth d₂ b).differentiableAt (by simp)).hasFDerivAt
  have c : HasFDerivAt (⇑dt) dt z := dt.hasFDerivAt
  have d := c.prodMk (ds.hasFDerivAt.add (i.prodMk j))
  convert! d using 1
  apply ContinuousLinearMap.ext
  intro w
  rw [lift_on,linear_on]
  change (w.1, w.1 • speed s z + times (J s z) w.2) =
    (w.1,w.2 + (fderiv ℝ (field s d₁) z w,fderiv ℝ (field s d₂) z w))
  rw [decomposition,decomposition _ z w,(positions b).1,(positions b).2]
  refine Prod.ext rfl ?_
  apply Prod.ext <;>
    simp only [J,speed,unit,times,pair,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring

/-- For each time `t ∈ (0, s.expiry)` the particle map `pos s t` is a `C^∞` map of the plane. -/
lemma pos_smooth {t : ℝ} (a : t ∈ Ioo 0 s.expiry) : ContDiff ℝ ∞ (pos s t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ((chart_c (s:=s) (z:=(t,p)) a).snd).comp p (contDiffAt_const.prodMk contDiffAt_id)

/-- For `t ∈ (0, s.expiry)` and every label `p`, the particle map `pos s t` has Fréchet derivative
at `p` given by the deformation gradient `J s (t,p)` (as the linear map `linear (J s (t,p))`). -/
lemma pos_d {t : ℝ} (a : t ∈ Ioo 0 s.expiry) (p : Plane) :
    HasFDerivAt (pos s t) (linear (J s (t,p))) p := by
  have e : HasFDerivAt (fun q => (t,q)) (ContinuousLinearMap.inr ℝ ℝ Plane) p :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have i := (chart_d (s:=s) (z:=(t,p)) a).snd.comp p e
  convert! i using 1
  apply ContinuousLinearMap.ext
  intro x
  change _ = (0:ℝ) • speed s (t,p) + linear (J s (t,p)) x
  rw [zero_smul,zero_add]

/-- For every component `h` and every real `t`, the function `x ↦ field s h (t,x)` is bounded on
the whole plane. No restriction on `t` is needed because `field` clamps the time. -/
lemma field_bound (s : Start) (h : Piece) (t : ℝ) :
    ∃ R : ℝ, ∀ x : Plane, ‖field s h (t,x)‖ ≤ R := by
  let u := toC (terminal s h 0) (clampTime s.duration t)
  refine ⟨‖u‖,fun x => ?_⟩
  have e : u x = field s h (t,x) := by
    have q := (terminal_view s h).bounded 0 (clampTime s.duration t) x
    rw [zero_add] at q
    exact q
  exact e ▸ u.norm_coe_le_norm x

/-- For each time `t ∈ (0, s.expiry)` the particle map `pos s t` is a bijection of the plane: it
is smooth, its derivative `J` has determinant one, and the displacement is bounded, so
`global_inverse` applies. -/
lemma bij {t : ℝ} (a : t ∈ Ioo 0 s.expiry) : Function.Bijective (pos s t) := by
  apply global_inverse (pos_smooth a)
  · exact fun p => ⟨invLin (det_one (s:=s) (z:=(t,p)) a),pos_d a p⟩
  obtain ⟨A,i⟩ := field_bound s d₁ t
  obtain ⟨B,j⟩ := field_bound s d₂ t
  refine ⟨max A B,fun p => ?_⟩
  rw [pos,add_sub_cancel_left]
  exact max_le_max (i p) (j p)

/-- The space-time label map `(t,x) ↦ (t, (pos s t)⁻¹ x)`, sending a physical point to the label of
the particle located there at time `t`. The inverse is `Function.invFun`, so it is a genuine
inverse only when `pos s t` is bijective, in particular for `t ∈ (0, s.expiry)` (`left`,
`right`). -/
def label (s : Start) (z : ST) : ST := (z.1,Function.invFun (pos s z.1) z.2)

/-- `label s (chart s z) = z` for every space-time point `z` with time in `(0, s.expiry)`. -/
lemma left (b : z ∈ cylinder s.expiry) : label s (chart s z) = z :=
  Prod.ext rfl (Function.leftInverse_invFun (bij (s:=s) b).1 z.2)
/-- `chart s (label s z) = z` for every space-time point `z` with time in `(0, s.expiry)`. -/
lemma right (b : z ∈ cylinder s.expiry) : chart s (label s z) = z :=
  Prod.ext rfl (Function.rightInverse_invFun (bij (s:=s) b).2 z.2)

/-- For `z` with time in `(0, s.expiry)` the label map `label s` is `C^∞` at the image point
`chart s z`. -/
lemma label_at (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (label s) (chart s z) := by
  apply smooth_inverse (L:=moving (det_one b) (speed s z)) (chart_c b) (chart_d b)
  exact ((cylinder_open _).eventually_mem b).mono fun _ h => left h

/-- The label map `label s` is `C^∞` at every space-time point `z` with time in
`(0, s.expiry)`. -/
lemma label_c (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (label s) z :=
  right b ▸ label_at (s:=s) (z:=label s z) b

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

/-- The Eulerian representative of a function `f` of the space-time label: `read s f = f ∘ label s`,
so that `read s f (t,x)` is the value of `f` at time `t` on the particle located at `x`. -/
def read (s : Start) (f : ST → ℝ) : ST → ℝ := f ∘ label s
/-- The component `h` in physical (Eulerian) coordinates: `value s h = field s h ∘ label s`. For
instance `value s v₁`, `value s v₂` are the Eulerian velocity components and `value s temp` the
Eulerian scalar. -/
def value (s : Start) (h : Piece) : ST → ℝ := read s (field s h)

/-- For `z` with time in `(0, s.expiry)` and any `f : ST → ℝ`, the Eulerian representative takes
the value of `f` at the particle position: `read s f (chart s z) = f z`. -/
lemma read_at (b : z ∈ cylinder s.expiry) (f : ST → ℝ) : read s f (chart s z) = f z := by
  rw [read,Function.comp_apply,left b]

/-- For `z` with time in `(0, s.expiry)`, `value s h (chart s z) = field s h z`: the Eulerian
field at the position of a particle equals the Lagrangian field at its label. -/
lemma value_at (b : z ∈ cylinder s.expiry) (h : Piece) :
    value s h (chart s z) = field s h z := read_at b _

/-- Each Eulerian component `value s h` is `C^∞` at every space-time point `z` with time in
`(0, s.expiry)`. -/
lemma value_c (h : Piece) (b : z ∈ cylinder s.expiry) : ContDiffAt ℝ ∞ (value s h) z :=
  (smooth h (s:=s) (z:=label s z) b).comp z (label_c b)

/-- Chain rule for the change to Eulerian coordinates: if `f : ST → ℝ` is differentiable at `z`
and `z` has time in `(0, s.expiry)`, then for every space-time vector `w` the derivative of
`read s f` at `chart s z` applied to `w` equals the derivative of `f` at `z` applied to
`down (J s z) (speed s z) w`, the inverse of the derivative of `chart` applied to `w`. -/
lemma read_deriv {f : ST → ℝ} (a : DifferentiableAt ℝ f z) (b : z ∈ cylinder s.expiry)
    (w : ST) : fderiv ℝ (read s f) (chart s z) w =
      fderiv ℝ f z (down (J s z) (speed s z) w) := by
  have d : DifferentiableAt ℝ (read s f) (chart s z) :=
    (show DifferentiableAt ℝ f (label s (chart s z)) from by rwa [left b]).comp _
      ((label_at b).differentiableAt (by simp))
  have i : HasFDerivAt f ((fderiv ℝ (read s f) (chart s z)).comp (lift (J s z) (speed s z))) z :=
    (d.hasFDerivAt.comp _ (chart_d b)).congr_of_eventuallyEq
      (((cylinder_open _).eventually_mem b).mono fun _ k => (read_at k f).symm)
  have j := DFunLike.congr_fun i.fderiv (down (J s z) (speed s z) w)
  rw [ContinuousLinearMap.comp_apply,cancel_up (det_one b)] at j
  exact j.symm

/-- Algebraic identity for a `2 × 2` matrix `F`, vectors `v`, `n` and a real `r`: evaluating the
linear form `(τ,ξ) ↦ τ r + n · ξ` on `down F v (0,ex)` and `down F v (0,ey)` gives the two
components of `covec F n = (adj F)ᵀ n`. -/
private lemma horizontal_forms (F : Quad ℝ) (v n : Plane) (r : ℝ) :
    ((down F v (0,ex)).1*r + pair n (down F v (0,ex)).2,
     (down F v (0,ey)).1*r + pair n (down F v (0,ey)).2) = covec F n := by
  apply Prod.ext <;>
    simp only [down_on,linear_on,covec,turn,pair,times,ex,ey,zero_smul,sub_zero] <;> ring

/-- The identity `r + a n₁ + b n₂ = 1 * r + n · (a,b)` for reals `r`, `a`, `b` and a vector `n`. -/
private lemma material_form (r a b : ℝ) (n : Plane) :
    r + a*n.1 + b*n.2 = 1*r + pair n (a,b) := by
  simp only [pair]
  ring

/-- If `f : ST → ℝ` is differentiable at `z` and `z` has time in `(0, s.expiry)`, then the spatial
gradient of the Eulerian representative `read s f` at `chart s z` is
`covec (J s z) (grad f z) = (adj J)ᵀ ∇f`, which is `J⁻ᵀ ∇f` because `det J = 1`. -/
lemma grad_read {f : ST → ℝ} (a : DifferentiableAt ℝ f z) (b : z ∈ cylinder s.expiry) :
    grad (read s f) (chart s z) = covec (J s z) (grad f z) := by
  change (fderiv ℝ (read s f) (chart s z) (0,ex),
      fderiv ℝ (read s f) (chart s z) (0,ey)) = _
  rw [read_deriv a b,read_deriv a b,decomposition,decomposition f z]
  exact horizontal_forms (J s z) (speed s z) (grad f z) (rate f z)

/-- If `f : ST → ℝ` is differentiable at `z` and `z` has time in `(0, s.expiry)`, then the material
derivative `∂ₜ + u ∂₁ + v ∂₂` of `read s f` along the Eulerian velocity
`(u,v) = (value s v₁, value s v₂)`, evaluated at `chart s z`, equals the label time derivative
`rate f z`. -/
lemma material_read {f : ST → ℝ} (a : DifferentiableAt ℝ f z) (b : z ∈ cylinder s.expiry) :
    Slow.material (value s v₁) (value s v₂) (read s f) (chart s z) = rate f z := by
  have e := read_deriv a b (1,speed s z)
  have h : down (J s z) (speed s z) (1,speed s z) = (1,0) := by simp [down_on]
  rw [h,decomposition] at e
  change rate (read s f) (chart s z) + value s v₁ (chart s z) *
    (grad (read s f) (chart s z)).1 + value s v₂ (chart s z) *
    (grad (read s f) (chart s z)).2 = _
  rw [value_at b,value_at b,material_form]
  exact e

/-- For `z` with time in `(0, s.expiry)`, the spatial gradient of the Eulerian component
`value s h` at `chart s z` is `covec (J s z) (grad (field s h) z)`, the label gradient transported
by `(adj J)ᵀ`. -/
lemma grad_value (h : Piece) (b : z ∈ cylinder s.expiry) :
    grad (value s h) (chart s z) = covec (J s z) (grad (field s h) z) :=
  grad_read ((smooth h b).differentiableAt (by simp)) b

/-- The Eulerian velocity `(value s v₁, value s v₂)` is divergence free at `chart s z` for every
space-time point `z` with time in `(0, s.expiry)`: `∂₁ u + ∂₂ v = 0` there. -/
lemma divergence (b : z ∈ cylinder s.expiry) :
    (grad (value s v₁) (chart s z)).1 + (grad (value s v₂) (chart s z)).2 = 0 := by
  rw [grad_value _ b,grad_value _ b]
  exact volume_rate b

end Atlas

end
end BoussinesqWholePlane.Fiber
