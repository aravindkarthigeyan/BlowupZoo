/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Embedding

/-!
# The conserved mechanical energy and the distribution of temperature

For the constructed solution attached to `s : Start`, this module proves that the mechanical energy
`½ ∫ (U² + V²) - ∫ y H` and every integral `∫ φ(H)` with `φ` continuous and `φ 0 = 0` are constant
on the lifespan `[0, lifespan s)` of the shifted solution `Atlas.flow s`.

The argument is Lagrangian. Test the material momentum equation against the divergence-free
pullback of velocity. This removes the pressure work in the whole-plane Hilbert
space. The kinetic energy then changes by the displacement paired with
the frozen temperature. The change of variables has unit Jacobian, which transfers the
Lagrangian identities to the Eulerian fields.

## Main definitions

* `Conservation.atTime`: the `L²(ℝ²)` class of a Lagrangian component at a real time.
* `Conservation.material`: the energy in label coordinates, `(‖v₁‖² + ‖v₂‖²)/2 - ⟪d₂, θ⟫`.
* `Conservation.physical`: the energy of the Eulerian fields, `½ ∫ (U² + V²) - ∫ y H`.

## Main results

* `Conservation.pressure_work`: `⟪v₁, a₁⟫ + ⟪v₂, a₂⟫ = ⟪v₂, θ⟫` in `L²(ℝ²)`.
* `Conservation.material_eq`: `material s` is constant on `(0, s.expiry)`.
* `Conservation.energy`: `physical s t = physical s 0` for `t ∈ [0, lifespan s)`.
* `Conservation.distribution`: `∫ φ(H(t,·)) = ∫ φ(H(0,·))` for `t ∈ [0, lifespan s)`.

Throughout, `d₁, d₂`, `v₁, v₂`, `a₁, a₂` and `temp` are the components of the Lagrangian
displacement, velocity, acceleration and the temperature `θ`, and the plane `ℝ × ℝ` carries the
sup norm. Companion: "Energy and the distribution of temperature", page 74 of the PDF.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Converge Piece Endpoint
namespace Conservation

variable {s : Start} {T t r : ℝ} {ht : 0 < T}
variable {u : Piece → Converge.View T} {f : Piece → Scalar T}

/-- The velocity in reference coordinates has zero divergence. Let `0 < T`, let the records `u`
depict the fields `f` (`Matches u f`) and let `f` solve the exact material Boussinesq system on
`[0,T]` (`Exact`, with the identity embedding and trivial period set). Then for every label `p` and
time `z ∈ [0,T]` the `L²` vector field `cof(F) v`, the adjugate `cof F` of the deformation gradient
`F = 1 + D X` applied to the velocity `(v₁, v₂)`, both read from the records `u` at the label `p`
and time `z`, lies in the weakly divergence-free subspace `free` of `L²(ℝ²; ℝ²)`. -/
lemma reference_free (m : Matches u f) (e : Exact idP {0} ht (f temp) (body f))
    (p : Plane) (z : Time T) :
    op (cof (frameC u p z)) (hvec u v₁ v₂ p z) ∈ free := by
  have k := regular_body m
  have b := Fits.base ht m
  have a := (b d₁).frame (b d₂) m
  have w := (b v₁).vector (b v₂)
  have c : ContDiff ℝ ∞ (fun p => op (cof (frameC u p z)) (hvec u v₁ v₂ p z)) :=
    ((a.pair w).comp (g:=fun x : Quad Coeff × HV => op (cof x.1) x.2)
      (by unfold cof; fun_prop)).space z
  have i (q : Plane) : Realizes idP (times (cof (frame idP (body f).1)) (body f).2.1) q z
      (op (cof (frameC u q z)) (hvec u v₁ v₂ q z)) :=
    (m.pair q z v₁ v₂).op (fun x => congrArg cof (m.frame q z x))
  refine free_test ((k.a.frame idP).cof.times k.b) c i ?_ p
  have h := piola idP k.a k.b
  have d := trace_zero e.path k e.area
  simp only [area,frame_add idP k.a k.b] at h
  simp only [trace2,spatial,product,cof,turn,det,times,pair,Prod.fst_add,Prod.snd_add] at h d ⊢
  linear_combination d - h

/-- The pressure does no work. Let `0 < T`, let the records `u` depict the fields `f`
(`Matches u f`) and let `f` solve the exact material Boussinesq system on `[0,T]` (`Exact`, with the
identity embedding and trivial period set). Then for every label `p` and time `z ∈ [0,T]` the `L²`
entries of the records satisfy `⟪v₁, a₁⟫ + ⟪v₂, a₂⟫ = ⟪v₂, θ⟫` in `L²(ℝ²)`: the power of the
acceleration equals the power of the buoyancy `(0, θ)`. This is the pairing of `Fᵀ H ∈ 𝒱^⊥`
(`H` the acceleration minus the buoyancy) with the divergence-free field of `reference_free`. -/
lemma pressure_work (m : Matches u f) (e : Exact idP {0} ht (f temp) (body f))
    (p : Plane) (z : Time T) :
    ⟪(u v₁ p).1 z,(u a₁ p).1 z⟫ + ⟪(u v₂ p).1 z,(u a₂ p).1 z⟫ =
      ⟪(u v₂ p).1 z,(u temp p).1 z⟫ := by
  have h := Submodule.inner_right_of_mem_orthogonal (reference_free m e p z)
    (e.mom.member (m.pull p z))
  rw [Converge.projected,←op_pair,(frame_full m e p z).right] at h
  rw [netV,inner_sub_right,sub_eq_zero] at h
  simpa only [hvec,dot,vector_x,vector_y,inner_zero_right,zero_add] using h

/-- The `L²(ℝ²)` class, in label coordinates, of the Lagrangian component `h` of the limiting
solution attached to `s` at the real time `t`: the path `Atlas.squarePath s h` in
`C([0, s.expiry]; L²)` evaluated at `t` clamped to `[0, s.expiry]`. -/
def atTime (s : Start) (h : Piece) (t : ℝ) : H :=
  Atlas.squarePath s h (clampTime s.duration t)

/-- For every real `t`, the class `atTime s h t` is represented almost everywhere by the function
`p ↦ Atlas.field s h (t,p)` of the label. -/
lemma atTime_ae (s : Start) (h : Piece) (t : ℝ) :
    ⇑(atTime s h t) =ᵐ[volume] fun p => Atlas.field s h (t,p) :=
  Atlas.field_ae s h t

/-- For `0 < T < s.expiry` and `t ∈ (0,T)`, the class `atTime s h t` equals the `L²` entry at the
label `0` of the limit record `data a h` on `[0,T]`, evaluated at time `t`. -/
lemma restrict_eq (a : T < s.expiry) (ht : 0 < T) (h : Piece) (b : t ∈ Ioo 0 T) :
    atTime s h t = (data a h 0).1 (clampTime ht t) := by
  apply Lp.ext
  apply (atTime_ae s h t).trans
  apply EventuallyEq.trans _ (((matches_data a) h).2.square (clampTime ht t) 0).symm
  refine Eventually.of_forall fun p => ?_
  simp only [zero_add]
  exact Atlas.same a ht h (z:=(t,p)) b

/-- Let `0 < T < s.expiry` and `t ∈ (0,T)`. If the profile of the component `k` on `[0,T]` is the
time derivative of the profile of `h` (in the sense of `Step`), then the `L²(ℝ²)`-valued map
`r ↦ atTime s h r` is differentiable at `t` with derivative `atTime s k t`. -/
lemma atTime_der (a : T < s.expiry) (ht : 0 < T) (b : t ∈ Ioo 0 T) {h k : Piece}
    (d : Step ht (profile a h) (profile a k)) :
    HasDerivAt (atTime s h) (atTime s k t) t := by
  have m := matches_data a
  have r := square_step (m k).1 (m h).2 (m k).2 d 0
  rw [restrict_eq a ht k b]
  apply (time_derivative r b).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds b] with y i
  exact restrict_eq a ht h i

/-- For `t ∈ (0, s.expiry)`, the Lagrangian classes satisfy
`⟪v₁, a₁⟫ + ⟪v₂, a₂⟫ = ⟪v₂, θ⟫` in `L²(ℝ²)` at time `t`: `pressure_work` for the limiting
solution, at the label `0`. -/
lemma atTime_work (b : t ∈ Ioo 0 s.expiry) :
    ⟪atTime s v₁ t,atTime s a₁ t⟫ + ⟪atTime s v₂ t,atTime s a₂ t⟫ =
      ⟪atTime s v₂ t,atTime s temp t⟫ := by
  obtain ⟨T,ht,a,i⟩ := Atlas.cut_zone (s:=s) (z:=(t,0)) b
  simp only [restrict_eq a ht _ (show t ∈ Ioo 0 T from i)]
  exact pressure_work (matches_data a) (exactPath a ht) 0 _

/-- The temperature is constant along particles: for `r, t ∈ (0, s.expiry)` and every label `x`,
`Atlas.field s temp (r,x) = Atlas.field s temp (t,x)`. -/
lemma material_temperature (a : r ∈ Ioo 0 s.expiry) (b : t ∈ Ioo 0 s.expiry)
    (x : Plane) : Atlas.field s temp (r,x) = Atlas.field s temp (t,x) := by
  obtain ⟨T,i,u⟩ := exists_between (max_lt a.2 b.2)
  have ht := a.1.trans ((le_max_left _ _).trans_lt i)
  have h : r ∈ Ioo 0 T := ⟨a.1,(le_max_left _ _).trans_lt i⟩
  have j : t ∈ Ioo 0 T := ⟨b.1,(le_max_right _ _).trans_lt i⟩
  rw [Atlas.same u ht temp (z:=(r,x)) h,Atlas.same u ht temp (z:=(t,x)) j]
  exact ((frozen ht u).time x (clampTime ht r)).trans
    ((frozen ht u).time x (clampTime ht t)).symm

/-- For `r, t ∈ (0, s.expiry)`, the `L²` classes of the Lagrangian temperature at the times `r`
and `t` coincide. -/
lemma atTime_const (a : r ∈ Ioo 0 s.expiry) (b : t ∈ Ioo 0 s.expiry) :
    atTime s temp r = atTime s temp t := by
  apply Lp.ext
  exact (atTime_ae s temp r).trans
    (EventuallyEq.trans (Eventually.of_forall (material_temperature a b)) (atTime_ae s temp t).symm)

/-- The mechanical energy in label coordinates at the real time `t`:
`(⟪v₁, v₁⟫ + ⟪v₂, v₂⟫)/2 - ⟪d₂, θ⟫`, with all inner products in `L²(ℝ²)` and all components taken
as the classes `atTime s · t`. The first term is the kinetic energy; the second pairs the vertical
displacement with the temperature. -/
def material (s : Start) (t : ℝ) :=
  (⟪atTime s v₁ t,atTime s v₁ t⟫ + ⟪atTime s v₂ t,atTime s v₂ t⟫)/2 -
    ⟪atTime s d₂ t,atTime s temp t⟫

/-- For `t ∈ (0, s.expiry)`, the function `material s` is differentiable at `t` with derivative
`0`. The derivative of the kinetic part is `⟪v₁, a₁⟫ + ⟪v₂, a₂⟫`, that of `⟪d₂, θ⟫` is
`⟪v₂, θ⟫` since the temperature is constant in time, and the two agree by `atTime_work`. -/
lemma material_der (b : t ∈ Ioo 0 s.expiry) : HasDerivAt (material s) 0 t := by
  obtain ⟨T,ht,a,i⟩ := Atlas.cut_zone (s:=s) (z:=(t,0)) b
  have p : t ∈ Ioo 0 T := i
  have e := Converge.motion ht a
  have u := atTime_der a ht p (h:=v₁) (k:=a₁) e.vel.x
  have v := atTime_der a ht p (h:=v₂) (k:=a₂) e.vel.y
  have y := atTime_der a ht p (h:=d₂) (k:=v₂) e.pos.y
  have h : HasDerivAt (atTime s temp) 0 t := by
    apply (hasDerivAt_const t (atTime s temp t)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds b] with r i
    exact atTime_const i b
  apply ((((u.inner ℝ u).add (v.inner ℝ v)).div_const 2).sub (y.inner ℝ h)).congr_deriv
  rw [inner_zero_right,real_inner_comm (atTime s v₁ t),real_inner_comm (atTime s v₂ t)]
  linarith only [atTime_work b]

/-- The Lagrangian mechanical energy is conserved: `material s r = material s t` for all
`r, t ∈ (0, s.expiry)`. -/
lemma material_eq (a : r ∈ Ioo 0 s.expiry) (b : t ∈ Ioo 0 s.expiry) :
    material s r = material s t :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ h => (material_der h).differentiableAt.differentiableWithinAt)
    (fun _ h => (material_der h).deriv) a b

/-- For every real `t`, the Lagrangian temperature `x ↦ Atlas.field s temp (t,x)` has compact
support: it vanishes at labels with `‖x‖ > 1` (sup norm on `ℝ × ℝ`). -/
lemma compact_heat (s : Start) (t : ℝ) :
    HasCompactSupport (fun x => Atlas.field s temp (t,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 1)
  intro x h
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! p
  apply h
  change allTime s temp x (clampTime s.duration t) = 0
  rw [temp_outside s p]
  rfl

/-- For `t ∈ (0, s.expiry)`, the function `x ↦ x.2 * Atlas.field s temp (t,x)` (second coordinate
of the label times the Lagrangian temperature) is integrable on the plane. -/
lemma material_moment (b : t ∈ Ioo 0 s.expiry) :
    Integrable (fun x : Plane => x.2 * Atlas.field s temp (t,x)) volume := by
  have c : Continuous (fun x => Atlas.field s temp (t,x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (Atlas.smooth temp (z:=(t,x)) b).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  exact (continuous_snd.mul c).integrable_of_hasCompactSupport
    ((compact_heat s t).mul_left (f:=Prod.snd))

/-- For every real `t`, the product of the vertical displacement and the temperature,
`x ↦ Atlas.field s d₂ (t,x) * Atlas.field s temp (t,x)`, is integrable on the plane, and its
integral equals the `L²` inner product `⟪atTime s d₂ t, atTime s temp t⟫`. -/
lemma work_rep (s : Start) (t : ℝ) :
    Integrable (fun x => Atlas.field s d₂ (t,x) * Atlas.field s temp (t,x)) volume ∧
    ⟪atTime s d₂ t,atTime s temp t⟫ =
      ∫ x, Atlas.field s d₂ (t,x) * Atlas.field s temp (t,x) := by
  have h : (fun x => ⟪atTime s d₂ t x,atTime s temp t x⟫) =ᵐ[volume]
      (fun x => Atlas.field s d₂ (t,x) * Atlas.field s temp (t,x)) := by
    filter_upwards [atTime_ae s d₂ t,atTime_ae s temp t] with x i j
    rw [Real.inner_apply,i,j,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) (atTime s d₂ t) (atTime s temp t)).congr h,
    scalar_pair (atTime_ae s d₂ t) (atTime_ae s temp t)⟩

open Atlas

/-- The mechanical energy of the shifted solution `Atlas.flow s = (U, V, H, P)` at time `t`:
`((∫ U(t,x)² dx) + (∫ V(t,x)² dx))/2 - ∫ x.2 * H(t,x) dx`, with integrals over the plane, where
`x.2` is the second (vertical) coordinate. The integrals are Bochner integrals, hence `0` when the
integrand is not integrable. -/
def physical (s : Start) (t : ℝ) :=
  ((∫ x : Plane, ((flow s).U (t,x))^2) + (∫ x : Plane, ((flow s).V (t,x))^2))/2 -
    ∫ x : Plane, x.2 * (flow s).H (t,x)

/-- For `t ∈ [0, lifespan s)`, the temperature `x ↦ H(t,x)` of the shifted solution `flow s` is
continuous and has compact support (it vanishes for `‖x‖ > 1 + Atlas.width s`). -/
lemma temperature_int (b : t ∈ Ico 0 (lifespan s)) :
    Continuous (fun x => (flow s).H (t,x)) ∧
      HasCompactSupport (fun x => (flow s).H (t,x)) := by
  constructor
  · have r : (t,(0:Plane)) ∈ Limit.slab (Atlas.offset s).1 (lifespan s) := by
      exact ⟨lt_of_lt_of_le (neg_neg_of_pos (offset_pos s)) b.1,b.2⟩
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (((translate_c s (Atlas.offset s)).2.2.1 (t,x) r).contDiffAt
      ((Limit.slab_open _ _).mem_nhds r)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Plane) (1 + Atlas.width s))
  intro x h
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun i => h (confinement b x i)

/-- For `t ∈ [0, lifespan s)`, the function `x ↦ x.2 * H(t,x)`, with `H` the temperature of
`flow s`, is integrable on the plane. -/
lemma moment_int (b : t ∈ Ico 0 (lifespan s)) :
    Integrable (fun x : Plane => x.2 * (flow s).H (t,x)) volume :=
  (continuous_snd.mul (temperature_int b).1).integrable_of_hasCompactSupport
    ((temperature_int b).2.mul_left (f:=Prod.snd))

/-- For `t ∈ [0, lifespan s)` and `r = t + a`, where `a` is the time component of
`Atlas.offset s`: `∫ x.2 * H(t,x) dx = ∫ x.2 * θ(r,x) dx + ⟪d₂(r), θ(r)⟫`, where `H` is the
temperature of `flow s`, `θ = field s temp` is the Lagrangian temperature and the inner product is
that of the classes `atTime s · r` in `L²(ℝ²)`. This is the change of variables from positions to
labels (unit Jacobian), under which the height becomes `x.2 + d₂(r,x)`. -/
lemma moment_eq (b : t ∈ Ico 0 (lifespan s)) :
    (∫ x : Plane, x.2 * (flow s).H (t,x)) =
    (∫ x : Plane, x.2 * field s temp (t+(Atlas.offset s).1,x)) +
    ⟪atTime s d₂ (t+(Atlas.offset s).1),atTime s temp (t+(Atlas.offset s).1)⟫ := by
  let r := t+(Atlas.offset s).1
  have h := time_b b
  change (∫ x : Plane, x.2 * move (Atlas.offset s) (value s temp) (t,x)) = _
  rw [change_integral h,(work_rep s r).2,← integral_add (material_moment h) (work_rep s r).1]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [offset_value,value_pos h]
  change (x.2 + field s d₂ (r,x))*field s temp (r,x) = _
  rw [add_mul]

/-- For `t ∈ [0, lifespan s)` and `r = t + a`, where `a` is the time component of
`Atlas.offset s`: `physical s t = material s r - ∫ x.2 * θ(r,x) dx`, with `θ = field s temp` the
Lagrangian temperature. -/
lemma physical_eq (a : t ∈ Ico 0 (lifespan s)) :
    physical s t = material s (t+(Atlas.offset s).1) -
      ∫ x : Plane, x.2 * field s temp (t+(Atlas.offset s).1,x) := by
  have k (j : Piece) :
      (∫ x : Plane, (move (Atlas.offset s) (value s j) (t,x))^2) =
        ⟪atTime s j (t+(Atlas.offset s).1),atTime s j (t+(Atlas.offset s).1)⟫ := by
    simp only [offset_value,value_norm (time_b a),real_inner_self_eq_norm_sq]
    rfl
  unfold physical material
  rw [moment_eq a]
  change ((∫ x : Plane, (move (Atlas.offset s) (value s v₁) (t,x))^2) +
    (∫ x : Plane, (move (Atlas.offset s) (value s v₂) (t,x))^2))/2 - _ = _
  rw [k v₁,k v₂]
  abel

/-- Conservation of energy for the shifted solution `flow s`: `physical s t = physical s 0` for
every `t ∈ [0, lifespan s)`, i.e. `½ ∫ (U² + V²) - ∫ x.2 * H` keeps its initial value. -/
lemma energy (b : t ∈ Ico 0 (lifespan s)) : physical s t = physical s 0 := by
  have a : (0:ℝ) ∈ Ico 0 (lifespan s) := ⟨le_rfl,lifespan_pos s⟩
  rw [physical_eq b,physical_eq a,material_eq (time_b b) (time_b a)]
  simp only [material_temperature (time_b b) (time_b a)]

/-- Conservation of the distribution of temperature. Let `t ∈ [0, lifespan s)` and let `φ : ℝ → ℝ`
be continuous with `φ 0 = 0`. Then `x ↦ φ(H(t,x))` is integrable on the plane, where `H` is the
temperature of `flow s`, and `∫ φ(H(t,x)) dx = ∫ φ(H(0,x)) dx`. -/
lemma distribution (b : t ∈ Ico 0 (lifespan s)) (φ : ℝ → ℝ) (c : Continuous φ) (z : φ 0 = 0) :
    Integrable (fun x : Plane => φ ((flow s).H (t,x))) volume ∧
    (∫ x : Plane, φ ((flow s).H (t,x))) = ∫ x : Plane, φ ((flow s).H (0,x)) := by
  have a : (0:ℝ) ∈ Ico 0 (lifespan s) := ⟨le_rfl,lifespan_pos s⟩
  refine ⟨(c.comp (temperature_int b).1).integrable_of_hasCompactSupport
    ((temperature_int b).2.comp_left z),?_⟩
  have h (r : ℝ) (k : r ∈ Ico 0 (lifespan s)) :
      (∫ x : Plane, φ ((flow s).H (r,x))) =
        ∫ x : Plane, φ (field s temp (r+(Atlas.offset s).1,x)) := by
    change (∫ x : Plane, φ (move (Atlas.offset s) (value s temp) (r,x))) = _
    rw [change_integral (time_b k)]
    simp only [offset_value,value_pos (time_b k)]
  rw [h t b,h 0 a]
  simp only [material_temperature (time_b b) (time_b a)]

end Conservation

end
end BoussinesqWholePlane.Fiber
