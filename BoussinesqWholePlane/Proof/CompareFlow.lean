/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Power

/-!
# Stability and uniqueness of classical solutions on a time slab

This module compares two solutions `w` (the reference solution) and `y` (a competitor) of the
unforced inviscid 2D Boussinesq equations on a closed slab `[0,T] × ℝ²`. With `K = 1 + 3M`, where
`M` bounds the six first spatial derivatives of the velocity and temperature of `w`, the damped
difference `d(t) = e^{-Kt} (w - y)(t)` of the triples (velocity, temperature) satisfies
`∂ₜ d + (∇q, 0) = R` with `q = e^{-Kt} (p_w - p_y)` and
`R = -(u_y · ∇) d - (d_h · ∇)(u_w, θ_w) + (0, d₃, 0) - K d`, and `⟨d(t), R(t)⟩ ≤ 0` in `L²`.
Feeding these facts (`Laws`) into the abstract energy argument of
`BoussinesqWholePlane.Proof.Power` shows that the `L²` energy of `d` is nonincreasing, hence
uniqueness. Only the reference solution needs a pointwise bound on its spatial gradient, and no
norm of either pressure is assumed.

Space-time points are `z = (t, x)` with `x = (x₁, x₂) ∈ ℝ²`; `Fields` has components `U`, `V`
(velocity), `H` (temperature) and `P` (pressure).

## Main definitions

* `Band T f`: `f` is continuous on the slab and its time slices have uniformly bounded `L²` norm.
* `Limited T f`: `f` is continuous and bounded on the slab.
* `ClassicalOn T w`: the comparison class of classical solutions on `[0,T] × ℝ²`.
* `GradBound T w M`: the six first spatial derivatives of `U`, `V`, `H` are bounded by `M`.
* `δ K f g`: the damped difference `e^{-Kt} (f - g)`; `dif w y K` is the triple of these for
  `U`, `V`, `H`, and `forcing w y K` is the right-hand side `R`.
* `damping M`: the damping rate `1 + 3M`.
* `sameAt w y t`: velocity and temperature of `w` and `y` agree at time `t`.

## Main results

* `dynamics`: the evolution equations of the damped difference.
* `adv_cancel`: transport by a divergence-free field is `L²`-orthogonal to the transported triple.
* `drive`: `⟨d(t), R(t)⟩ ≤ 0`.
* `contract`: the `L²` energy of the damped difference is nonincreasing on `[0,T]`.
* `unique`: solutions that agree at time `0` agree on `[0,T]`.

This formalizes Section 17.2 "A damped difference" (page 81) and the conclusion of Section 17.3
"Time integration removes pressure from the comparison" (page 82) of the proof companion.
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- The partial derivative `∂f/∂x₁` at the space-time point `z = (t, x)`, computed as the
derivative at `x` of the time slice `f (t, ·)` in the direction `ex = (1,0)`. -/
def horizontal (f : ST → ℝ) (z : ST) := dx (slice f z.1) z.2
/-- The partial derivative `∂f/∂x₂` at the space-time point `z = (t, x)`, computed as the
derivative at `x` of the time slice `f (t, ·)` in the direction `ey = (0,1)`. -/
def vertical (f : ST → ℝ) (z : ST) := dy (slice f z.1) z.2
/-- The time derivative `∂f/∂t` at the space-time point `z`: the Fréchet derivative of `f` at
`z` applied to the unit time vector `(1, 0)`. -/
def instant (f : ST → ℝ) (z : ST) := fderiv ℝ f z (1,0)

/-- `Band T f` says that `f` is continuous at every point of the closed slab `[0,T] × ℝ²` and
that the spatial `L²` norms of its time slices `f (t, ·)`, `t ∈ [0,T]`, are finite and uniformly
bounded. -/
structure Band (T : ℝ) (f : ST → ℝ) : Prop where
  /-- `f` is continuous (as a function on space-time) at every point `(t, x)` with `t ∈ [0,T]`. -/
  cts : ∀ z : ST, z.1 ∈ Icc 0 T → ContinuousAt f z
  /-- For every `t ∈ [0,T]` the function `x ↦ f (t,x)²` is Lebesgue integrable on the plane. -/
  int : ∀ t ∈ Icc 0 T, Integrable (fun x : Plane => (f (t,x))^2) volume
  /-- There is a constant `K` with `∫ f (t,x)² dx ≤ K` for all `t ∈ [0,T]`. -/
  bound : ∃ K, ∀ t ∈ Icc 0 T, (∫ x : Plane, (f (t,x))^2) ≤ K

/-- `Limited T f` says that `f` is continuous at every point of the closed slab `[0,T] × ℝ²`
and bounded there: `|f z| ≤ M` for some `M` and all `z = (t, x)` with `t ∈ [0,T]`. -/
def Limited (T : ℝ) (f : ST → ℝ) :=
  (∀ z : ST, z.1 ∈ Icc 0 T → ContinuousAt f z) ∧
    ∃ M, ∀ z : ST, z.1 ∈ Icc 0 T → |f z|≤M

/-- A constant function on space-time is `Limited` on every slab. -/
lemma Limited.const (T M : ℝ) : Limited T (fun _ => M) :=
  ⟨fun _ _ => continuousAt_const,|M|,fun _ _ => le_rfl⟩

namespace Band

/-- If `Band T f` and `t ∈ [0,T]`, the time slice `f (t, ·)` is continuous and square
integrable on the plane (`Sq`). -/
lemma sq (u : Band T f) (i : t ∈ Icc 0 T) : Sq (slice f t) := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,u.int t i⟩
  exact (u.cts (t,x) i).comp (f:=fun x => (t,x)) (continuousAt_const.prodMk continuousAt_id)

/-- The zero function satisfies `Band T` for every `T`. -/
lemma zero (T : ℝ) : Band T (fun _ => 0) :=
  ⟨fun _ _ => continuousAt_const,fun _ _ => Sq.zero.int,0,fun _ _ => by simp⟩

/-- If `f` and `g` satisfy `Band T` then so does `f + g`; the uniform bound comes from
`(f + g)² ≤ 2 (f² + g²)`. -/
lemma add (u : Band T f) (v : Band T g) : Band T (fun z => f z+g z) := by
  refine ⟨fun z i => (u.cts _ i).add (v.cts _ i),fun _ i => ((u.sq i).add (v.sq i)).int,?_⟩
  obtain ⟨A,a⟩ := u.bound
  obtain ⟨B,b⟩ := v.bound
  refine ⟨2*(A+B),fun t i => ?_⟩
  have h := ((u.sq i).add (v.sq i)).int
  have k : (∫ x : Plane, (f (t,x)+g (t,x))^2) ≤
      ∫ x : Plane, 2*((f (t,x))^2+(g (t,x))^2) := by
    apply integral_mono h (((u.int t i).add (v.int t i)).const_mul 2)
    intro x
    change (f (t,x)+g (t,x))^2 ≤ 2*(f (t,x)^2+g (t,x)^2)
    nlinarith only [sq_nonneg (f (t,x)-g (t,x))]
  rw [integral_const_mul,integral_add (u.int t i) (v.int t i)] at k
  exact k.trans (mul_le_mul_of_nonneg_left (add_le_add (a _ i) (b _ i)) (by norm_num))

/-- If `f` satisfies `Band T` and `g` is continuous and bounded on the slab (`Limited T g`), then
the product `g f` satisfies `Band T`. -/
lemma mul (u : Band T f) (v : Limited T g) : Band T (fun z => g z*f z) := by
  obtain ⟨c,M,m⟩ := v
  have y (t : ℝ) (i : t ∈ Icc 0 T) : Sq (fun x : Plane => g (t,x)*f (t,x)) := by
    have h : Continuous (slice g t) := continuous_iff_continuousAt.mpr fun x =>
      (c (t,x) i).comp (f:=fun x => (t,x)) (continuousAt_const.prodMk continuousAt_id)
    exact (u.sq i).bounded h (fun x => m (t,x) i)
  obtain ⟨A,a⟩ := u.bound
  refine ⟨fun z i => (c _ i).mul (u.cts _ i),fun t i => (y _ i).int,M^2*A,fun t i => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (a t i) (sq_nonneg M))
  rw [←integral_const_mul]
  apply integral_mono (y t i).int ((u.int t i).const_mul _)
  intro x
  simp only [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (m (t,x) i) 2

/-- If `f` satisfies `Band T` then so does `-f`. -/
lemma neg (u : Band T f) : Band T (fun z => -f z) := by
  simpa only [neg_one_mul] using u.mul (Limited.const T (-1))

/-- If `f` and `g` satisfy `Band T` then so does `f - g`. -/
lemma sub (u : Band T f) (v : Band T g) : Band T (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

/-- If `f` satisfies `Band T`, `g` agrees with `f` at every point of the slab `[0,T] × ℝ²`, and
`g` is continuous at every point of the slab, then `g` satisfies `Band T`. -/
lemma congr (u : Band T f) (h : ∀ z : ST, z.1 ∈ Icc 0 T → f z = g z)
    (c : ∀ z : ST, z.1 ∈ Icc 0 T → ContinuousAt g z) : Band T g := by
  have j (t : ℝ) (i : t ∈ Icc 0 T) :
      (fun x : Plane => (g (t,x))^2) = (fun x : Plane => (f (t,x))^2) :=
    funext fun x => congrArg (·^2) (h (t,x) i).symm
  obtain ⟨A,a⟩ := u.bound
  exact ⟨c,fun t i => (j _ i).symm ▸ u.int t i,A,
    fun t i => by rw [j t i]; exact a t i⟩

end Band

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- If `f` is `C¹` at every point of the slab `[0,T] × ℝ²` (`smoothOn T f`) and `z` lies in the
slab, then `horizontal f z` is the space-time Fréchet derivative of `f` at `z` applied to
`(0, ex)`. -/
lemma smoothOn.hor (i : smoothOn T f) (b : z.1 ∈ Icc 0 T) :
    horizontal f z = fderiv ℝ f z (0,ex) :=
  DFunLike.congr_fun (i.slice_d (t:=z.1) b z.2).fderiv ex
/-- If `f` is `C¹` at every point of the slab `[0,T] × ℝ²` (`smoothOn T f`) and `z` lies in the
slab, then `vertical f z` is the space-time Fréchet derivative of `f` at `z` applied to
`(0, ey)`. -/
lemma smoothOn.ver (i : smoothOn T f) (b : z.1 ∈ Icc 0 T) :
    vertical f z = fderiv ℝ f z (0,ey) :=
  DFunLike.congr_fun (i.slice_d (t:=z.1) b z.2).fderiv ey

/-- If `smoothOn T f` and `t ∈ [0,T]`, then for every point `x` of the plane the function
`r ↦ f (r, x)` has derivative `instant f (t, x)` at `t`. -/
lemma smoothOn.time (i : smoothOn T f) (b : t ∈ Icc 0 T) (x : Plane) :
    HasDerivAt (fun r => f (r,x)) (instant f (t,x)) t := by
  have j : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  exact ((i (t,x) b).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t j

/-- `Component T f` is the regularity required of one velocity or temperature component in the
comparison class: `f` is `C¹` at every point of the slab `[0,T] × ℝ²`, and `f`, `∂f/∂x₁` and
`∂f/∂x₂` are continuous on the slab with uniformly bounded spatial `L²` norms (`Band`). -/
structure Component (T : ℝ) (f : ST → ℝ) : Prop where
  /-- `f` is `C¹` (jointly in time and space) at every point of the slab `[0,T] × ℝ²`. -/
  smooth : smoothOn T f
  /-- `f` is continuous on the slab with uniformly bounded spatial `L²` norm. -/
  value : Band T f
  /-- `∂f/∂x₁` is continuous on the slab with uniformly bounded spatial `L²` norm. -/
  x : Band T (horizontal f)
  /-- `∂f/∂x₂` is continuous on the slab with uniformly bounded spatial `L²` norm. -/
  y : Band T (vertical f)

/-- `ClassicalOn T w` is the comparison class of classical solutions on the closed slab
`[0,T] × ℝ²`: the velocity components and the temperature are `C¹` and square integrable with
square-integrable first spatial derivatives, uniformly in time (`Component`); the velocity is
bounded; the pressure is `C¹`; and the Boussinesq equations hold at every point of the slab. No
norm of the pressure, and no bound on any time derivative, occurs in this definition. -/
structure ClassicalOn (T : ℝ) (w : Fields) : Prop where
  /-- The horizontal velocity `U` satisfies `Component T`. -/
  first : Component T w.U
  /-- The vertical velocity `V` satisfies `Component T`. -/
  second : Component T w.V
  /-- The temperature `H` satisfies `Component T`. -/
  temp : Component T w.H
  /-- The pressure `P` is `C¹` at every point of the slab; nothing else is assumed of it. -/
  press : smoothOn T w.P
  /-- The horizontal velocity `U` is continuous and bounded on the slab. -/
  bounded₁ : Limited T w.U
  /-- The vertical velocity `V` is continuous and bounded on the slab. -/
  bounded₂ : Limited T w.V
  /-- The unforced inviscid Boussinesq system (`Fields.solvesAt`: two momentum equations,
  transport of temperature, zero divergence) holds at every point `(t, x)` with `t ∈ [0,T]`. -/
  eqs : ∀ z : ST, z.1 ∈ Icc 0 T → w.solvesAt z

/-- `GradBound T w M` says that `M ≥ 0` and that the six first spatial partial derivatives of
the velocity components `U`, `V` and of the temperature `H` of `w` are bounded in absolute value
by `M` at every point of the slab `[0,T] × ℝ²`. In `contract` and `unique` it is required of the
reference solution only. -/
structure GradBound (T : ℝ) (w : Fields) (M : ℝ) : Prop where
  /-- The bound `M` is nonnegative. -/
  pos : 0 ≤ M
  /-- `|∂U/∂x₁| ≤ M` and `|∂U/∂x₂| ≤ M` on the slab. -/
  first : ∀ z : ST, z.1 ∈ Icc 0 T → |horizontal w.U z|≤M ∧ |vertical w.U z|≤M
  /-- `|∂V/∂x₁| ≤ M` and `|∂V/∂x₂| ≤ M` on the slab. -/
  second : ∀ z : ST, z.1 ∈ Icc 0 T → |horizontal w.V z|≤M ∧ |vertical w.V z|≤M
  /-- `|∂H/∂x₁| ≤ M` and `|∂H/∂x₂| ≤ M` on the slab. -/
  temp : ∀ z : ST, z.1 ∈ Icc 0 T → |horizontal w.H z|≤M ∧ |vertical w.H z|≤M

/-- For a solution in the comparison class and `t ∈ [0,T]`, the velocity slice
`(U (t, ·), V (t, ·))` is a `C¹`, continuous, square-integrable, divergence-free vector field on
the plane (`Free`). -/
lemma ClassicalOn.free_slice (i : ClassicalOn T w) (b : t ∈ Icc 0 T) :
    Free (slice w.U t) (slice w.V t) := by
  refine ⟨i.first.value.sq b,i.second.value.sq b,i.first.smooth.slice_c b,
    i.second.smooth.slice_c b,fun x => ?_⟩
  change horizontal w.U (t,x)+vertical w.V (t,x) = 0
  rw [i.first.smooth.hor b,i.second.smooth.ver b]
  exact (i.eqs _ b).2.2.2

/-- The advection term `(u, v) · ∇f = u ∂f/∂x₁ + v ∂f/∂x₂` at the space-time point `z`, with
spatial derivatives taken on the time slice. -/
def adv (u v f : ST → ℝ) (z : ST) :=
  u z*horizontal f z + v z*vertical f z

/-- For a solution `w` in the comparison class and `z` in the slab `[0,T] × ℝ²`, the equations
in the notation of this file: `∂ₜU + (U,V)·∇U + ∂P/∂x₁ = 0`, `∂ₜV + (U,V)·∇V + ∂P/∂x₂ = H` and
`∂ₜH + (U,V)·∇H = 0` at `z`, with `instant`, `adv`, `horizontal` and `vertical`. -/
lemma ClassicalOn.system (i : ClassicalOn T w) (b : z.1 ∈ Icc 0 T) :
    instant w.U z + adv w.U w.V w.U z + horizontal w.P z = 0 ∧
    instant w.V z + adv w.U w.V w.V z + vertical w.P z = w.H z ∧
    instant w.H z + adv w.U w.V w.H z = 0 := by
  obtain ⟨u,v,r,_⟩ := i.eqs z b
  simp only [adv,i.first.smooth.hor b,i.first.smooth.ver b,i.second.smooth.hor b,
    i.second.smooth.ver b,i.temp.smooth.hor b,i.temp.smooth.ver b,i.press.hor b,
    i.press.ver b,←add_assoc]
  exact ⟨u,v,r⟩

/-- If `f` and `g` are continuous and bounded on the slab and both spatial partial derivatives
of `h` satisfy `Band T`, then the advection term `f ∂h/∂x₁ + g ∂h/∂x₂` satisfies `Band T`. -/
lemma adv_band (i : Limited T f) (j : Limited T g) (u : Band T (horizontal h))
    (v : Band T (vertical h)) : Band T (adv f g h) := (u.mul i).add (v.mul j)

/-- If `f` satisfies `Component T` and both spatial partial derivatives of `f` are bounded in
absolute value by `M` on the slab `[0,T] × ℝ²`, then `∂f/∂x₁` and `∂f/∂x₂` are continuous and
bounded on the slab (`Limited`). -/
lemma grad_limited (i : Component T f) (j : ∀ z : ST, z.1 ∈ Icc 0 T →
    |horizontal f z| ≤ M ∧ |vertical f z| ≤ M) :
    Limited T (horizontal f) ∧ Limited T (vertical f) :=
  ⟨⟨i.x.cts,M,fun z b => (j z b).1⟩,i.y.cts,M,fun z b => (j z b).2⟩

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- The exponential time weight `e^{-Kt}`. -/
def weight (K : ℝ) (t : ℝ) := Real.exp (-K*t)
/-- The damped difference of two space-time functions: `δ K f g (t, x) = e^{-Kt} (f - g)(t, x)`.
The weight depends on time only. -/
def δ (K : ℝ) (f g : ST → ℝ) (z : ST) := weight K z.1*(f z-g z)

/-- For `K ≥ 0` and every real `T`, the time weight `(t, x) ↦ e^{-Kt}` is continuous and bounded
on the slab `[0,T] × ℝ²` (`Limited T`). The proof supplies the bound `1`, valid because `t ≥ 0`
on the slab; the statement records only that some bound exists. -/
lemma weight_small (a : 0≤K) (T : ℝ) : Limited T (fun z => weight K z.1) := by
  refine ⟨fun z i => by unfold weight;fun_prop,1,fun z i => ?_⟩
  change |weight K z.1| ≤ 1
  rw [weight,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) i.1)

/-- If `f` and `g` are `C¹` at every point of the slab `[0,T] × ℝ²`, so is their damped
difference `δ K f g`, for every real `K`. -/
lemma smoothOn.delta (u : smoothOn T f) (v : smoothOn T g) (K : ℝ) :
    smoothOn T (δ K f g) := by
  intro z h
  have y : ContDiffAt ℝ 1 (fun z : ST => weight K z.1) z := by unfold weight;fun_prop
  exact y.mul ((u z h).sub (v z h))

/-- If `smoothOn T f` and `z` lies in the slab `[0,T] × ℝ²`, then for every fixed vector `v` of
the plane the spatial directional derivative `(t, x) ↦ D(f (t, ·))(x) v` is continuous at `z` as a
function on space-time. -/
lemma smoothOn.space_c (u : smoothOn T f) (b : z.1 ∈ Icc 0 T) (v : Plane) :
    ContinuousAt (fun y : ST => fderiv ℝ (slice f y.1) y.2 v) z := by
  apply ((u.c b).clm_apply (continuousAt_const (y:=v))).congr
  filter_upwards [(u z b).eventually (by simp)] with y d
  have i : HasFDerivAt (slice f y.1) (spaceD f y) y.2 :=
    (d.differentiableAt one_ne_zero).hasFDerivAt.comp _
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun i.fderiv.symm _

/-- For `f`, `g` that are `C¹` on the slab and `z = (t, x)` in the slab, the spatial derivative
of the damped difference in any direction `a` is the damped difference of the derivatives:
`D(δ K f g (t, ·))(x) a = e^{-Kt} (D(f (t, ·))(x) a - D(g (t, ·))(x) a)`. -/
lemma d_delta (K : ℝ) (u : smoothOn T f) (v : smoothOn T g) (i : z.1 ∈ Icc 0 T)
    (a : Plane) :
    fderiv ℝ (slice (δ K f g) z.1) z.2 a =
      weight K z.1*(fderiv ℝ (slice f z.1) z.2 a - fderiv ℝ (slice g z.1) z.2 a) := by
  have p := (((u.slice_c i).differentiable one_ne_zero z.2).hasFDerivAt.sub
    ((v.slice_c i).differentiable one_ne_zero z.2).hasFDerivAt).const_mul (weight K z.1)
  exact DFunLike.congr_fun p.fderiv a

/-- For `f`, `g` that are `C¹` on the slab and `z` in the slab, `∂/∂x₁` commutes with the damped
difference: `∂(δ K f g)/∂x₁ = δ K (∂f/∂x₁) (∂g/∂x₁)` at `z`. -/
lemma dh (K : ℝ) (u : smoothOn T f) (v : smoothOn T g) (i : z.1 ∈ Icc 0 T) :
    horizontal (δ K f g) z = δ K (horizontal f) (horizontal g) z := d_delta K u v i ex

/-- For `f`, `g` that are `C¹` on the slab and `z` in the slab, `∂/∂x₂` commutes with the damped
difference: `∂(δ K f g)/∂x₂ = δ K (∂f/∂x₂) (∂g/∂x₂)` at `z`. -/
lemma dv (K : ℝ) (u : smoothOn T f) (v : smoothOn T g) (i : z.1 ∈ Icc 0 T) :
    vertical (δ K f g) z = δ K (vertical f) (vertical g) z := d_delta K u v i ey

/-- For `K ≥ 0`, if `f` and `g` satisfy `Band T` then so does `δ K f g = e^{-Kt} (f - g)`. -/
lemma Band.delta (a : 0≤K) (u : Band T f) (v : Band T g) :
    Band T (δ K f g) := (u.sub v).mul (weight_small a T)

/-- For `K ≥ 0`, if `f` and `g` satisfy `Component T` then so does their damped difference
`δ K f g`. -/
lemma Component.delta (a : 0≤K) (u : Component T f) (v : Component T g) :
    Component T (δ K f g) := by
  have k := u.smooth.delta v.smooth K
  exact ⟨k,u.value.delta a v.value,
    (u.x.delta a v.x).congr (fun _ i => (dh K u.smooth v.smooth i).symm)
      (fun _ i => k.space_c i ex),
    (u.y.delta a v.y).congr (fun _ i => (dv K u.smooth v.smooth i).symm)
      (fun _ i => k.space_c i ey)⟩

/-- For `f`, `g` that are `C¹` on the slab, `t ∈ [0,T]` and `x` in the plane, the function
`r ↦ δ K f g (r, x)` has derivative `e^{-Kt} (∂ₜf - ∂ₜg)(t, x) - K δ K f g (t, x)` at `t`. -/
lemma δ_time (K : ℝ) (u : smoothOn T f) (v : smoothOn T g) (i : t ∈ Icc 0 T) (x : Plane) :
    HasDerivAt (fun r => δ K f g (r,x))
      (weight K t*(instant f (t,x)-instant g (t,x))-K*δ K f g (t,x)) t := by
  have w : HasDerivAt (weight K) (weight K t*(-K)) t := by
    have e := ((hasDerivAt_id' t).const_mul (-K)).exp
    rw [mul_one] at e
    exact e
  have y := w.mul ((u.time i x).sub (v.time i x))
  convert y using 1
  · rfl
  simp only [δ,Pi.sub_apply]
  ring

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- The time-dependent triple of plane fields (`History`) whose value at time `t` is the triple
of time slices `(u (t, ·), v (t, ·), h (t, ·))`. -/
def combine3 (u v h : ST → ℝ) (t : ℝ) : Panel :=
  (slice u t,slice v t,slice h t)

/-- The damped difference `d` of two solutions as a time-dependent triple: at time `t` it is
`e^{-Kt} (w - y)(t, ·)` for the components `U`, `V` (velocity) and `H` (temperature); the
pressure is not included. -/
def dif (w y : Fields) (K : ℝ) : History :=
  combine3 (δ K w.U y.U) (δ K w.V y.V) (δ K w.H y.H)

/-- One component of the right-hand side `R` of the damped difference equation, for a component
`f` of `w` and the same component `g` of `y`:
`row w y K f g h = h - K δ - (U_y, V_y) · ∇δ - (δ_U, δ_V) · ∇f`, where `δ = δ K f g` and
`(δ_U, δ_V) = (δ K w.U y.U, δ K w.V y.V)` is the damped velocity difference. The function `h` is
an arbitrary extra source term; in `forcing` it is the damped temperature difference in the row
for `V` (the buoyancy) and zero in the rows for `U` and `H`. -/
def row (w y : Fields) (K : ℝ) (f g h : ST → ℝ) (z : ST) :=
  h z - K*δ K f g z - adv y.U y.V (δ K f g) z -
    adv (δ K w.U y.U) (δ K w.V y.V) f z

/-- The right-hand side `R` of the damped difference equation `∂ₜd + (∇q, 0) = R`, as a
time-dependent triple: the `row`s for `U` (source `0`), for `V` (source the damped temperature
difference) and for `H` (source `0`). -/
def forcing (w y : Fields) (K : ℝ) : History :=
  combine3 (row w y K w.U y.U 0) (row w y K w.V y.V (δ K w.H y.H)) (row w y K w.H y.H 0)

/-- If `f`, `g`, `h` satisfy `Band T`, then the triple of their time slices is jointly continuous
on the slab (`ContinuousSource`), each of its slices at `t ∈ [0,T]` consists of continuous
square-integrable fields (`regular`), and its `L²` energy `∫ f² + g² + h²` is bounded uniformly
for `t ∈ [0,T]`. -/
lemma panels (u : Band T f) (v : Band T g) (l : Band T h) :
    ContinuousSource T (combine3 f g h) ∧
    (∀ t ∈ Icc 0 T, regular (combine3 f g h t)) ∧
    ∃ A, ∀ t ∈ Icc 0 T, energy (combine3 f g h t) ≤ A := by
  refine ⟨fun z i => ⟨u.cts _ i,v.cts _ i,l.cts _ i⟩,fun _ i => ⟨u.sq i,v.sq i,l.sq i⟩,?_⟩
  obtain ⟨A,a⟩ := u.bound
  obtain ⟨B,b⟩ := v.bound
  obtain ⟨C,c⟩ := l.bound
  refine ⟨A+B+C,fun t i => ?_⟩
  have r := u.int _ i
  have s := v.int _ i
  have k := l.int _ i
  have e : Integrable (fun x : Plane => f (t,x)^2+g (t,x)^2) volume := r.add s
  change (∫ x : Plane, (f (t,x)^2+g (t,x)^2)+h (t,x)^2) ≤ _
  rw [integral_add e k,integral_add r s]
  exact add_le_add (add_le_add (a _ i) (b _ i)) (c _ i)

/-- For `K ≥ 0`, two solutions `w`, `y` in the comparison class and `t ∈ [0,T]`, the damped
difference `dif w y K t` consists of continuous square-integrable fields, and its velocity part is
a `C¹` square-integrable divergence-free field (`Free`). -/
lemma dif_reg (a : 0≤K) (u : ClassicalOn T w) (v : ClassicalOn T y) (i : t ∈ Icc 0 T) :
    regular (dif w y K t) ∧ Free (dif w y K t).1 (dif w y K t).2.1 := by
  have h := u.first.delta a v.first
  have j := u.second.delta a v.second
  have l := u.temp.delta a v.temp
  refine ⟨⟨h.value.sq i,j.value.sq i,l.value.sq i⟩,h.value.sq i,j.value.sq i,
    h.smooth.slice_c i,j.smooth.slice_c i,fun x => ?_⟩
  change horizontal (δ K w.U y.U) (t,x) + vertical (δ K w.V y.V) (t,x) = 0
  have p : horizontal w.U (t,x) + vertical w.V (t,x) = 0 := (u.free_slice i).div x
  have q : horizontal y.U (t,x) + vertical y.V (t,x) = 0 := (v.free_slice i).div x
  rw [dh K u.first.smooth v.first.smooth i,dv K u.second.smooth v.second.smooth i]
  simp only [δ]
  linear_combination weight K t * p - weight K t * q

/-- For `K ≥ 0` and `w`, `y` in the comparison class on `[0,T]`: if `f`, `g` satisfy
`Component T`, `h` satisfies `Band T`, and both spatial partial derivatives of `f` are bounded by
`M` on the slab, then `row w y K f g h` satisfies `Band T`. -/
lemma row_band (a : 0≤K) (u : ClassicalOn T w) (v : ClassicalOn T y)
    (i : Component T f) (j : Component T g) (l : Band T h)
    (m : ∀ z : ST, z.1 ∈ Icc 0 T → |horizontal f z| ≤ M ∧ |vertical f z| ≤ M) :
    Band T (row w y K f g h) := by
  obtain ⟨x,b⟩ := grad_limited i m
  have q := i.delta a j
  have r : Band T (adv (δ K w.U y.U) (δ K w.V y.V) f) := by
    have z := ((u.first.value.delta a v.first.value).mul x).add
      ((u.second.value.delta a v.second.value).mul b)
    unfold adv
    simpa only [mul_comm] using z
  exact ((l.sub (q.value.mul (Limited.const T K))).sub
    (adv_band v.bounded₁ v.bounded₂ q.x q.y)).sub r

/-- For `K ≥ 0`, `w` and `y` in the comparison class on `[0,T]` and a gradient bound for `w`,
the right-hand side `forcing w y K` is jointly continuous on the slab, its slices at `t ∈ [0,T]`
are continuous and square integrable, and its `L²` energy is bounded uniformly for `t ∈ [0,T]`
(the bound `‖R(t)‖₂² ≤ C` of the companion). -/
lemma source_control (a : 0≤K) (u : ClassicalOn T w) (v : ClassicalOn T y)
    (m : GradBound T w M) :
    ContinuousSource T (forcing w y K) ∧
    (∀ t ∈ Icc 0 T, regular (forcing w y K t)) ∧
    ∃ A, ∀ t ∈ Icc 0 T, energy (forcing w y K t) ≤ A :=
  panels (row_band a u v u.first v.first (Band.zero T) m.first)
    (row_band a u v u.second v.second (u.temp.value.delta a v.temp.value) m.second)
    (row_band a u v u.temp v.temp (Band.zero T) m.temp)

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- For `f`, `g` that are `C¹` on the slab and `z = (t, x)` in the slab,
`row w y K f g h = h - K δ K f g - e^{-Kt} ((U_w, V_w) · ∇f - (U_y, V_y) · ∇g)` at `z`: the two
advection terms of `row` recombine into the difference of the nonlinear terms of the two
solutions. -/
lemma row_eq (w y : Fields) (K : ℝ) (h : ST → ℝ)
    (u : smoothOn T f) (v : smoothOn T g) (i : z.1 ∈ Icc 0 T) :
    row w y K f g h z =
      h z - K*δ K f g z - weight K z.1*(adv w.U w.V f z - adv y.U y.V g z) := by
  unfold row adv
  rw [dh K u v i, dv K u v i]
  simp only [δ]
  ring

/-- The evolution equations of the damped difference. For `w`, `y` in the comparison class on
`[0,T]`, any real `K`, `t ∈ [0,T]` and `x` in the plane, the three components of
`s ↦ dif w y K s` at `x` have time derivatives at `t` equal to `R₁ - ∂q/∂x₁`, `R₂ - ∂q/∂x₂` and
`R₃`, where `R = forcing w y K t` and `q = δ K w.P y.P` is the damped pressure difference. -/
lemma dynamics (u : ClassicalOn T w) (v : ClassicalOn T y) (K : ℝ)
    (t : ℝ) (i : t ∈ Icc 0 T) (x : Plane) :
    HasDerivAt (fun s => (dif w y K s).1 x)
      ((forcing w y K t).1 x - dx (slice (δ K w.P y.P) t) x) t ∧
    HasDerivAt (fun s => (dif w y K s).2.1 x)
      ((forcing w y K t).2.1 x - dy (slice (δ K w.P y.P) t) x) t ∧
    HasDerivAt (fun s => (dif w y K s).2.2 x) ((forcing w y K t).2.2 x) t := by
  have e : (t,x).1 ∈ Icc 0 T := i
  obtain ⟨u₁,u₂,u₃⟩ := u.system e
  obtain ⟨v₁,v₂,v₃⟩ := v.system e
  refine ⟨?_,?_,?_⟩
  · change HasDerivAt (fun s => δ K w.U y.U (s,x))
      (row w y K w.U y.U 0 (t,x) - horizontal (δ K w.P y.P) (t,x)) t
    rw [row_eq w y K _ u.first.smooth v.first.smooth e,dh K u.press v.press e]
    convert δ_time K u.first.smooth v.first.smooth i x using 1
    simp only [δ,Pi.zero_apply]
    linear_combination - weight K t * u₁ + weight K t * v₁
  · change HasDerivAt (fun s => δ K w.V y.V (s,x))
      (row w y K w.V y.V (δ K w.H y.H) (t,x) - vertical (δ K w.P y.P) (t,x)) t
    rw [row_eq w y K _ u.second.smooth v.second.smooth e,dv K u.press v.press e]
    convert δ_time K u.second.smooth v.second.smooth i x using 1
    simp only [δ]
    linear_combination - weight K t * u₂ + weight K t * v₂
  · change HasDerivAt (fun s => δ K w.H y.H (s,x)) (row w y K w.H y.H 0 (t,x)) t
    rw [row_eq w y K _ u.temp.smooth v.temp.smooth e]
    convert δ_time K u.temp.smooth v.temp.smooth i x using 1
    simp only [Pi.zero_apply]
    linear_combination - weight K t * u₃ + weight K t * v₃

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- The transport `(u, v) · ∇` by the plane vector field `(u, v)` applied to each of the three
components of the triple `X`. -/
def advected (u v : PField) (X : Panel) : Panel :=
  (transport u v X.1,transport u v X.2.1,transport u v X.2.2)

/-- For `K ≥ 0`, `w` and `y` in the comparison class and `t ∈ [0,T]`, the transport of the
damped difference `dif w y K t` by the velocity of `y` at time `t` consists of continuous
square-integrable fields. -/
lemma adv_reg (a : 0≤K) (u : ClassicalOn T w) (v : ClassicalOn T y)
    (i : t ∈ Icc 0 T) :
    regular (advected (slice y.U t) (slice y.V t) (dif w y K t)) := by
  have d := u.first.delta a v.first
  have e := u.second.delta a v.second
  have l := u.temp.delta a v.temp
  exact ⟨(adv_band v.bounded₁ v.bounded₂ d.x d.y).sq i,
    (adv_band v.bounded₁ v.bounded₂ e.x e.y).sq i,
    (adv_band v.bounded₁ v.bounded₂ l.x l.y).sq i⟩

/-- For a triple `X` of `C¹` fields on the plane and any fields `u`, `v`, the transport of the
pointwise square `|X|²` is `(u, v) · ∇|X|² = 2 X · ((u, v) · ∇X)` (pointwise dot product of
triples). -/
lemma adv_square {X : Panel} (d : ContDiff ℝ 1 X.1) (e : ContDiff ℝ 1 X.2.1)
    (l : ContDiff ℝ 1 X.2.2) (u v : PField) :
    transport u v (square X) = fun x => 2*pair X (advected u v X) x := by
  funext x
  have g := ((((d.differentiable one_ne_zero x).hasFDerivAt.pow 2).add
    ((e.differentiable one_ne_zero x).hasFDerivAt.pow 2)).add
      ((l.differentiable one_ne_zero x).hasFDerivAt.pow 2)).fderiv
  unfold transport dx dy
  change fderiv ℝ (square X) x = _ at g
  rw [g]
  simp only [pair,advected,transport,dx,dy,add_apply,smul_apply,smul_eq_mul,two_smul,
    show 2-1=1 by rfl,pow_one]
  ring

/-- Transport by a divergence-free field is `L²`-orthogonal to the transported triple: if `X`
is a triple of `C¹`, continuous, square-integrable fields, `(u, v)` is `Free`, and the
transported triple `(u, v) · ∇X` is continuous and square integrable, then
`∫ X · ((u, v) · ∇X) = 0`. It is `Free.orthogonal` applied to `p = |X|²`. -/
lemma adv_cancel {X : Panel} {u v : PField} (i : regular X) (j : regular (advected u v X))
    (b : Free u v) (d : ContDiff ℝ 1 X.1) (e : ContDiff ℝ 1 X.2.1)
    (l : ContDiff ℝ 1 X.2.2) :
    test X (advected u v X) = 0 := by
  have c : ContDiff ℝ 1 (square X) := ((d.pow 2).add (e.pow 2)).add (l.pow 2)
  have a : Integrable (transport u v (square X)) volume := by
    rw [adv_square d e l]
    exact (pair_int i j).const_mul 2
  have h := b.orthogonal c a
  rw [adv_square d e l,integral_const_mul] at h
  unfold test
  linarith only [h]

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- If `|r| ≤ M` then `-(u v r) ≤ M (u² + v²) / 2` for all real `u`, `v`. -/
lemma cross_le {r : ℝ} (m : |r| ≤ M) (u v : ℝ) :
    -(u*(v*r)) ≤ M*(u^2+v^2)/2 := by
  have e : -(u*(v*r)) ≤ |u*v*r| := by rw [mul_assoc]; exact neg_le_abs _
  rw [abs_mul] at e
  have h := mul_le_mul_of_nonneg_left m (abs_nonneg (u*v))
  linarith only [e,h,mul_le_mul_of_nonneg_left (young u v) ((abs_nonneg _).trans m)]

/-- The damping rate `K = 1 + 3M` associated with a gradient bound `M`. In the proof of `sign`,
`3M` absorbs the six terms of `d · (d_h · ∇)(U, V, H)` and `1` absorbs the buoyancy term
`d₂ d₃` (companion, Section 17.2). -/
def damping (M : ℝ) := 1+3*M

/-- If `M ≥ 0` then `damping M = 1 + 3M ≥ 0`. -/
lemma damping_nn (m : 0≤M) : 0 ≤ damping M := by unfold damping; positivity

/-- A real inequality, the pointwise form of `⟨d, R⟩ ≤ 0`. Let `M ≥ 0`, let the six reals `a`,
`b`, `c`, `d`, `e`, `f` have absolute value at most `M`, and let `K = 1 + 3M`. Then for all
reals `u`, `v`, `h`, `A`, `B`, `C`,
`u (-K u - A - (u a + v b)) + v (h - K v - B - (u c + v d)) + h (-K h - C - (u e + v f))
+ (u A + v B + h C) ≤ 0`.
In its use in `drive_le`, `a, …, f` are the six spatial derivatives of `U`, `V`, `H` of the
reference solution, `(u, v, h)` is the damped difference and `A`, `B`, `C` are its advection
terms by the velocity of the competitor. -/
lemma sign {a b c d e f : ℝ} (m : 0 ≤ M)
    (p : |a|≤M ∧ |b|≤M) (q : |c|≤M ∧ |d|≤M) (s : |e|≤M ∧ |f|≤M)
    (u v h A B C : ℝ) :
    (u*(0-damping M*u-A-(u*a+v*b)) + v*(h-damping M*v-B-(u*c+v*d)) +
      h*(0-damping M*h-C-(u*e+v*f))) + (u*A+v*B+h*C) ≤ 0 := by
  unfold damping
  linarith only [cross_le p.1 u u,cross_le p.2 u v,cross_le q.1 v u,cross_le q.2 v v,
    cross_le s.1 h u,cross_le s.2 h v,sq_nonneg u,sq_nonneg v,sq_nonneg h,
    mul_nonneg m (sq_nonneg u),mul_nonneg m (sq_nonneg v),mul_nonneg m (sq_nonneg h),
    sq_nonneg (v-h)]

/-- Pointwise form of the sign inequality: if `w` satisfies `GradBound T w M`, then for any
fields `y`, `t ∈ [0,T]` and `x` in the plane, with `K = 1 + 3M`, `d = dif w y K t` and
`R = forcing w y K t`, one has `d · R + d · ((U_y, V_y) · ∇d) ≤ 0` at `x`. -/
lemma drive_le (m : GradBound T w M) (y : Fields) (i : t ∈ Icc 0 T) (x : Plane) :
    pair (dif w y (damping M) t) (forcing w y (damping M) t) x +
    pair (dif w y (damping M) t)
      (advected (slice y.U t) (slice y.V t) (dif w y (damping M) t)) x ≤ 0 :=
  sign m.pos (m.first (t,x) i) (m.second (t,x) i) (m.temp (t,x) i)
    (δ (damping M) w.U y.U (t,x)) (δ (damping M) w.V y.V (t,x)) (δ (damping M) w.H y.H (t,x))
    (adv y.U y.V (δ (damping M) w.U y.U) (t,x))
    (adv y.U y.V (δ (damping M) w.V y.V) (t,x))
    (adv y.U y.V (δ (damping M) w.H y.H) (t,x))

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- The sign of the forcing pairing: for `w`, `y` in the comparison class on `[0,T]`, a gradient
bound `M` for `w`, `K = 1 + 3M` and `t ∈ [0,T]`, the damped difference `d = dif w y K t` and
`R = forcing w y K t` satisfy `∫ d · R ≤ 0`. It follows from `drive_le` and the cancellation
`adv_cancel` of the transport term. -/
lemma drive (u : ClassicalOn T w) (v : ClassicalOn T y) (m : GradBound T w M)
    (t : ℝ) (i : t ∈ Icc 0 T) :
    test (dif w y (damping M) t) (forcing w y (damping M) t) ≤ 0 := by
  have a := damping_nn m.pos
  have h := (dif_reg a u v i).1
  have j := (source_control a u v m).2.1 t i
  have k := adv_reg a u v i
  have z := adv_cancel h k (v.free_slice i)
    ((u.first.delta a v.first).smooth.slice_c i)
    ((u.second.delta a v.second).smooth.slice_c i)
    ((u.temp.delta a v.temp).smooth.slice_c i)
  conv_lhs => rw [←add_zero (test _ _),←z]
  rw [test,test,←integral_add (pair_int h j) (pair_int h k)]
  exact integral_nonpos (drive_le m y i)

/-- For `w`, `y` in the comparison class on `[0,T]` and a gradient bound `M` for `w`, the damped
difference `dif`, the right-hand side `forcing` and the damped pressure difference, all with
`K = 1 + 3M`, satisfy the hypotheses `Laws` of the abstract energy argument for some bound `L` on
the energy of the forcing. -/
lemma laws (u : ClassicalOn T w) (v : ClassicalOn T y) (m : GradBound T w M) :
    ∃ L, Laws T (dif w y (damping M)) (forcing w y (damping M)) (δ (damping M) w.P y.P) L := by
  have a := damping_nn m.pos
  obtain ⟨c,r,L,b⟩ := source_control a u v m
  exact ⟨L,fun _ i => (dif_reg a u v i).1,fun _ i => (dif_reg a u v i).2,
    u.press.delta v.press _,c,r,b,drive u v m,dynamics u v _⟩

/-- Continuous dependence in `L²` on a slab. Let `w` and `y` be solutions in the comparison class
`ClassicalOn T`, and let the first spatial derivatives of `w` be bounded by `M` on the slab
(`GradBound`); only this one solution needs such pointwise bounds. Then, with `K = 1 + 3M`, the
energy `∫ e^{-2Kt} (|U_w - U_y|² + |V_w - V_y|² + |H_w - H_y|²) dx` of the damped difference is
nonincreasing in time: its value at `b` is at most its value at `a` whenever `0 ≤ a ≤ b ≤ T`. -/
theorem contract (u : ClassicalOn T w) (v : ClassicalOn T y) (m : GradBound T w M)
    (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T) (e : a≤b) :
    energy (dif w y (damping M) b) ≤ energy (dif w y (damping M) a) := by
  obtain ⟨L,h⟩ := laws u v m
  exact decay (E:=fun t => energy (dif w y (damping M) t)) (K:=2*L)
    (fun _ p _ q r => h.quadratic p q r) i j e

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit
variable {f g h p : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- `sameAt w y t` says that `w` and `y` have the same velocity and temperature at time `t`:
`U`, `V` and `H` agree at `(t, x)` for every `x` in the plane. The pressures are not compared. -/
def sameAt (w y : Fields) (t : ℝ) :=
  ∀ x : Plane, w.U (t,x)=y.U (t,x) ∧ w.V (t,x)=y.V (t,x) ∧ w.H (t,x)=y.H (t,x)

/-- The damped difference `δ K f g` vanishes at `z` if and only if `f z = g z` (the weight is
positive). -/
lemma eq_delta (K : ℝ) (z : ST) (f g : ST → ℝ) :
    δ K f g z = 0 ↔ f z = g z := by
  simp only [δ,weight,mul_eq_zero,(Real.exp_pos _).ne',false_or,sub_eq_zero]

/-- For every real `K`, the damped difference triple `dif w y K t` is zero if and only if `w` and
`y` have the same velocity and temperature at time `t`. -/
lemma dif_eq (K : ℝ) : dif w y K t = 0 ↔ sameAt w y t := by
  constructor
  · intro e x
    exact ⟨(eq_delta K _ _ _).mp (congrArg (fun d : Panel => d.1 x) e),
      (eq_delta K _ _ _).mp (congrArg (fun d : Panel => d.2.1 x) e),
      (eq_delta K _ _ _).mp (congrArg (fun d : Panel => d.2.2 x) e)⟩
  intro e
  exact Prod.ext (funext fun x => (eq_delta K _ _ _).mpr (e x).1)
    (Prod.ext (funext fun x => (eq_delta K _ _ _).mpr (e x).2.1)
      (funext fun x => (eq_delta K _ _ _).mpr (e x).2.2))

/-- Uniqueness on a closed time slab. If `w` and `y` are solutions in the comparison class
`ClassicalOn T`, the first spatial derivatives of `w` are bounded by some `M` on the slab
(`GradBound`), and `w`, `y` have the same velocity and temperature at time `0`, then they have the
same velocity and temperature at every `t ∈ [0,T]`. No assumption is made on the pressures. -/
theorem unique (u : ClassicalOn T w) (v : ClassicalOn T y) (m : GradBound T w M)
    (e : sameAt w y 0) (i : t ∈ Icc 0 T) : sameAt w y t := by
  obtain ⟨_,l⟩ := laws u v m
  exact (dif_eq (damping M)).mp (l.vanish ((dif_eq _).mpr e) i)

/-- If `f` satisfies `Band T` and `a ≤ T`, then `f` satisfies `Band a`. -/
lemma Band.restrict (u : Band T f) (b : a≤T) : Band a f := by
  have q : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right b
  obtain ⟨K,k⟩ := u.bound
  exact ⟨fun _ i => u.cts _ (q i),fun _ i => u.int _ (q i),K,fun _ i => k _ (q i)⟩

/-- If `f` is continuous and bounded on the slab up to time `T` and `a ≤ T`, then also on the
slab up to time `a`. -/
lemma Limited.restrict (u : Limited T f) (b : a≤T) : Limited a f := by
  have q : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right b
  obtain ⟨c,K,k⟩ := u
  exact ⟨fun _ i => c _ (q i),K,fun _ i => k _ (q i)⟩

/-- If `f` satisfies `Component T` and `a ≤ T`, then `f` satisfies `Component a`. -/
lemma Component.restrict (u : Component T f) (b : a≤T) : Component a f :=
  ⟨fun _ i => u.smooth _ (Icc_subset_Icc_right b i),u.value.restrict b,u.x.restrict b,
    u.y.restrict b⟩

/-- A solution in the comparison class on `[0,T]` is in the comparison class on `[0,a]` for
every `a ≤ T`. -/
lemma ClassicalOn.restrict (u : ClassicalOn T w) (b : a≤T) : ClassicalOn a w :=
  ⟨u.first.restrict b,u.second.restrict b,u.temp.restrict b,
    fun _ i => u.press _ (Icc_subset_Icc_right b i),u.bounded₁.restrict b,
    u.bounded₂.restrict b,fun _ i => u.eqs _ (Icc_subset_Icc_right b i)⟩

end
end BoussinesqWholePlane.Fiber.Uniqueness
