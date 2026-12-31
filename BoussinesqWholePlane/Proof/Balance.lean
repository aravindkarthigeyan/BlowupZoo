/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Frost

/-!
# The limiting material path is an exact solution

The stages `s.run i` of the construction live on parameter spaces that change with `i`. In
`Frost` their seven scalar components (displacement `d₁, d₂`, velocity `v₁, v₂`, acceleration
`a₁, a₂` and temperature `temp`, indexed by `Piece`) were restricted to the physical plane and to
a time interval `[0,T]` with `T < s.expiry`, and shown to converge, with all spatial derivatives,
to the smooth limit `profile t`. This module shows that the limit satisfies the exact material
(Lagrangian) Boussinesq equations on the plane itself, with no auxiliary angles left, that it
keeps the large temperature-gradient values produced at the starting times `τ_j = s.stamp j` of
the shear cycles (the return times), and that the undifferentiated fields converge on the closed
interval `[0, s.expiry]`, where `s.expiry = S_* = sup_j τ_j`.

It formalizes the companion subsections "The material equations survive" and, for the endpoint
values, the end of "Taking the limit on the actual material plane" and of "Summable estimates for
every fixed spatial order" (Section 14, "Passing to an exact smooth solution").

## Main definitions

* `Converge.restrictV`, `Converge.restrictM`, `Converge.restrictB`: restriction of vector, matrix
  and displacement-triple fields on a parameter space `P` to the physical plane along `ι`.
* `Converge.body`: the triple (displacement, velocity, acceleration) assembled from a family of
  scalars indexed by `Piece`.
* `Converge.Matches`: a family of smooth records (`L²` class and bounded continuous function of
  every translate) depicting a family of scalars.
* `Converge.vertical`: minus the second component of `(adj F)ᵀ ∇θ` at the label `0`.
* `Converge.total`, `Converge.full`, `Converge.terminal`, `Converge.allTime`: the stages restricted
  to `[0, s.expiry]`, their records, the limit record and the limit scalar.

## Main results

* `Converge.physical_exact`: an exact material solution over `P` restricts to one over the plane.
* `Converge.motion`, `Converge.frozen`, `Converge.initial`, `Converge.incompressible`,
  `Converge.momentum`: the individual equations for the limit, combined in `Converge.exactPath`.
* `Converge.peak`: at the time `τ_j = s.stamp j` the limit has `vertical ≥ G_j/2 - 2`.
* `Start.decay_closed`: for all large `i` the undifferentiated increments have multiplier and
  energy bounds `2^{-i}` on `[0, s.expiry]`.
* `Converge.terminal_view`, `Converge.compatible`: the limit on `[0, s.expiry]` is depicted by its
  record and restricts to `profile t` on every `[0,U]` with `U < s.expiry`.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T r A : ℝ} {ι : Hom Plane P} {f : Field P T}
namespace Converge

variable {θ : Field P T} {X : Body P T} {Γ : Set P} {ht : 0<T}

/-- Restriction of a vector field `v = (v₁, v₂)` on `P × [0,T]` to the physical plane along the
embedding `ι : ℝ² → P`: both components are composed with `ι` (`physical ι f = f ∘ ι`). -/
def restrictV (ι : Hom Plane P) (v : Vec P T) := on2 (physical ι) v
/-- Restriction of a 2×2 matrix field on `P × [0,T]` to the physical plane along `ι`: each of the
four entries is composed with `ι`. -/
def restrictM (ι : Hom Plane P) (v : Mat P T) := on4 (physical ι) v
/-- Restriction of a displacement triple (displacement, velocity, acceleration) on `P × [0,T]` to
the physical plane along `ι`: each of the three vector fields is composed with `ι`. -/
def restrictB (ι : Hom Plane P) (v : Body P T) := on3 (restrictV ι) v

/-- Chain rule for the restriction to the physical plane: for a smooth field `f` on `P` and a
direction `x ∈ ℝ²`, the derivative of `f ∘ ι` in the direction `x` is the restriction along `ι` of
the derivative of `f` in the direction `ι x`. -/
lemma physical_col (h : Reg f) (x : Plane) :
    column x (physical ι f) = physical ι (column (ι x) f) :=
  jet_physical h ι [x]

/-- For a vector field `x` on `P` with smooth components, the deformation gradient `1 + D x` of
the restricted field, computed with the identity embedding of the plane, is the restriction along
`ι` of the deformation gradient of `x` computed with the physical derivatives along `ι`. -/
lemma physical_frame {x : Vec P T} (h : Good x) :
    frame idP (restrictV ι x) = restrictM ι (frame ι x) := by
  have l : D idP (restrictV ι x) = restrictM ι (D ι x) :=
    Prod.ext (Prod.ext (physical_col h.x ex) (physical_col h.x ey))
      (Prod.ext (physical_col h.y ex) (physical_col h.y ey))
  rw [frame,l];rfl

/-- If on every fiber `p + ι(ℝ²)` and at every time the vector field `x` is realized by an element
of the subspace `S` of `L²(ℝ²;ℝ²)`, then on every translate of the plane the restriction of `x`
along `ι` is realized by an element of `S`. -/
lemma physical_located {x : Vec P T} {S : Submodule ℝ HV} (h : Located ι S x) :
    Located idP S (restrictV ι x) := by
  intro p t
  obtain ⟨v,i,j⟩ := h (ι p) t
  refine ⟨v,i,?_⟩
  apply EventuallyEq.trans j
  filter_upwards with y
  change spot x (ι p + ι y) t = spot x (ι (p+y)) t
  rw [map_add]

/-- An exact material solution restricts to the physical plane: if `(θ, X)` satisfies the exact
material equations `Exact ι Γ ht θ X` over the parameter space `P` and all components of `X` are
smooth, then `(θ ∘ ι, X ∘ ι)` satisfies them over the plane with the identity embedding and the
trivial period set `{0}`. -/
lemma physical_exact (h : Exact ι Γ ht θ X) (u : Nice X) :
    Exact idP {0} ht (physical ι θ) (restrictB ι X) := by
  have q (a : Scalar T) : Repeats ({0}:Set Plane) a := by
    rintro p (rfl : p=0) x
    rw [add_zero]
  refine ⟨⟨⟨fun p => h.path.pos.x (ι p),fun p => h.path.pos.y (ι p)⟩,
    ⟨fun p => h.path.vel.x (ι p),fun p => h.path.vel.y (ι p)⟩⟩,
    fun p => h.init (ι p),q _,⟨⟨q _,q _⟩,⟨q _,q _⟩,⟨q _,q _⟩⟩,?_,?_⟩
  · change det (frame idP (restrictV ι X.1)) = _
    rw [physical_frame u.a]
    exact congrArg (physical ι) h.area
  change Located idP _ (times (turn (frame idP (restrictV ι X.1))) _)
  rw [physical_frame u.a]
  exact physical_located h.mom

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Phase
namespace Converge
open Piece
variable {T : ℝ} {s : Start}

/-- The displacement triple assembled from a family `f` of scalar fields on the plane indexed by
`Piece`: displacement `(f d₁, f d₂)`, velocity `(f v₁, f v₂)` and acceleration `(f a₁, f a₂)`. The
entry `f temp` (the temperature) is not used. -/
def body (f : Piece → Scalar T) : Body Plane T :=
  ((f d₁, f d₂),(f v₁,f v₂),(f a₁,f a₂))

/-- For `T < s.expiry`, the six components of the limiting displacement, velocity and acceleration
on `[0,T]` are smooth in the label. -/
lemma nice (t : T<s.expiry) : Nice (body (profile t)) :=
  ⟨⟨reg t d₁,reg t d₂⟩,⟨reg t v₁,reg t v₂⟩,⟨reg t a₁,reg t a₂⟩⟩

/-- The seven scalar components of the `i`-th stage `s.run i`, restricted to the time interval
`[0,T]` (`T < s.expiry`) and to the physical plane, as a family indexed by `Piece`. -/
def stage (t : T<s.expiry) (i : ℕ) := fun h => scalar t h i
/-- For `0 < T < s.expiry`, every stage restricted to `[0,T]` and to the physical plane satisfies
the exact material equations on the plane (identity embedding, period set `{0}`), with its own
restricted temperature. -/
lemma stage_exact (ht : 0<T) (t : T<s.expiry) (i : ℕ) :
    Exact idP {0} ht (stage t i temp) (body (stage t i)) :=
  physical_exact ((s.run i).station.flow.exactPath.cut
    (s.run i).station.flow.energy.nice ht (s.within t i))
    ((s.run i).station.flow.energy.nice.cut _)

/-- For `0 < T < s.expiry`, the restricted temperature of every stage has time derivative zero on
`[0,T]` (in the integral sense of `Step`): it is constant in time at each label. -/
lemma stage_frozen (ht : 0<T) (t : T<s.expiry) (i : ℕ) :
    Step ht (stage t i temp) 0 :=
  fun p => ((s.run i).station.flow.steady.cut ht (s.within t i)) ((s.run i).ι p)

/-- For `0 < T < s.expiry`, the limiting triple consists of time derivatives on `[0,T]`: the
velocity slot is the time derivative of the displacement and the acceleration slot that of the
velocity, in the integral sense of `Step`. Obtained by passing to the limit in the stages. -/
lemma motion (ht : 0<T) (t : T<s.expiry) :
    Motion ht (body (profile t)) := by
  have a (i : ℕ) := (stage_exact ht t i).path
  exact ⟨⟨(point t d₁).step (point t v₁) fun i => (a i).pos.x,
      (point t d₂).step (point t v₂) fun i => (a i).pos.y⟩,
    ⟨(point t v₁).step (point t a₁) fun i => (a i).vel.x,
      (point t v₂).step (point t a₂) fun i => (a i).vel.y⟩⟩

/-- For `0 < T < s.expiry`, the limiting temperature `profile t temp` has time derivative zero on
`[0,T]` (in the integral sense of `Step`): it is constant in time at each label, i.e. transported
by the flow. -/
lemma frozen (ht : 0<T) (t : T<s.expiry) :
    Step ht (profile t temp) 0 :=
  (point t temp).step (Point.const 0) (stage_frozen ht t)

/-- For `0 < T < s.expiry`, the limiting displacement vanishes at time `0` at every label. -/
lemma initial (ht : 0<T) (t : T<s.expiry) :
    Vanishes (body (profile t)).1 (start ht) :=
  Vanishes.mk ((point t d₁).gone fun i => (stage_exact ht t i).init.fst)
    ((point t d₂).gone fun i => (stage_exact ht t i).init.snd)

/-- Area preservation in the limit: for `0 < T < s.expiry`, the deformation gradient `F = 1 + D X`
of the limiting displacement has determinant `1` at every label and every time in `[0,T]`. It
follows from the convergence of the first spatial derivatives of the stages. -/
lemma incompressible (ht : 0<T) (t : T<s.expiry) :
    area idP (body (profile t)).1 = 1 := by
  have a := (Point.const 1).add (slope t d₁ ex)
  have b := (Point.const 0).add (slope t d₁ ey)
  have c := (Point.const 0).add (slope t d₂ ex)
  have d := (Point.const 1).add (slope t d₂ ey)
  exact ((a.mul d).sub (b.mul c)).unique (Point.const 1) fun i => (stage_exact ht t i).area

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Phase
namespace Converge
open Piece
variable {T : ℝ} {s : Start}

/-- `Matches u f` says that for each of the seven pieces `h` the record `u h` is smooth in the
label and depicts the scalar field `f h`: at each label `p` and time, its first entry is the `L²`
class and its second entry the bounded continuous function `x ↦ f h (p + x)`. -/
def Matches (u : Piece → View T) (f : Piece → Scalar T) :=
  ∀ h, ContDiff ℝ ∞ (u h) ∧ Depicts (u h) (f h)

variable {u : Piece → View T} {f : Piece → Scalar T}

/-- The element of `L²(ℝ²;ℝ²)` whose two components are the `L²` entries of the records `u x` and
`u y` at the label `p` and time `t`. -/
def hvec (u : Piece → View T) (x y : Piece) (p : Plane) (t : Time T) : HV :=
  vector ((u x p).1 t) ((u y p).1 t)

/-- The `L²` vector field of the net force `H = W - (0, θ)` read from the records `u` at the label
`p` and time `t`: acceleration entries `(a₁, a₂)` minus the buoyancy `(0, temp)`. -/
def netV (u : Piece → View T) (p : Plane) (t : Time T) : HV :=
  hvec u a₁ a₂ p t - vector 0 ((u temp p).1 t)

/-- The gradient of the piece `x` as a pair of bounded continuous functions on the plane: the
bounded continuous entries, at the label `p` and time `t`, of the derivatives of the record `u x`
in the directions `ex = (1,0)` and `ey = (0,1)`. -/
def gradC (u : Piece → View T) (x : Piece) (p : Plane) (t : Time T) : Duo Coeff :=
  ((column ex (u x) p).2 t,(column ey (u x) p).2 t)

/-- The 2×2 matrix of bounded continuous functions with rows `gradC u x p t` and `gradC u y p t`:
the Jacobian matrix of the pair of pieces `(x, y)` read from the records `u`. -/
def diffC (u : Piece → View T) (x y : Piece) (p : Plane) (t : Time T) : Quad Coeff :=
  (gradC u x p t,gradC u y p t)

/-- The deformation gradient `F = 1 + D X` as a matrix of bounded continuous functions, read from
the records of the displacement pieces `d₁, d₂` at the label `p` and time `t`. -/
def frameC (u : Piece → View T) (p : Plane) (t : Time T) : Quad Coeff :=
  unit + diffC u d₁ d₂ p t

/-- The pulled back force `Fᵀ H ∈ L²(ℝ²;ℝ²)` read from the records `u` at the label `p` and time
`t`: the transpose of `frameC u p t` acting by multiplication on `netV u p t`. -/
def projected (u : Piece → View T) (p : Plane) (t : Time T) : HV :=
  op (turn (frameC u p t)) (netV u p t)

namespace Matches
variable (m : Matches u f) (p : Plane) (t : Time T)
include m

/-- If `u` matches `f`, then `hvec u x y p t` is the `L²` class of the translate
`a ↦ (f x (p + a) t, f y (p + a) t)` of the vector field `(f x, f y)`. -/
lemma pair (x y : Piece) :
    Realizes idP (f x,f y) p t (hvec u x y p t) :=
  Realizes.mk ((m x).2.square t p) ((m y).2.square t p)

/-- If `u` matches `f`, then `netV u p t` is the `L²` class of the translate by `p`, at time `t`,
of the net force `H = W - (0, θ)` of the triple `body f` with temperature `f temp`. -/
lemma net : Realizes idP (Fiber.net (f temp) (body f)) p t (netV u p t) := by
  have e : Realizes idP (forcing (f temp)) p t (vector 0 ((u temp p).1 t)) :=
    Realizes.mk (Lp.coeFn_zero ℝ 2 volume) ((m temp).2.square t p)
  exact (m.pair p t a₁ a₂).sub e

/-- If `u` matches `f`, the bounded continuous entry of the derivative of the record `u x` in the
direction `a`, at the label `p` and time `t`, takes at `z` the value of the derivative of `f x` in
the direction `a` at the label `p + z` and time `t`. -/
lemma derivative (x : Piece) (a z : Plane) :
    (column a (u x) p).2 t z = column a (f x) (p+z) t :=
  ((m x).2.col (m x).1 a).bounded p t z

/-- If `u` matches `f`, the value at `z` of the coefficient matrix `diffC u x y p t` is the
Jacobian matrix of the vector field `(f x, f y)` at the label `p + z` and time `t`. -/
lemma diff (x y : Piece) (z : Plane) :
    val (diffC u x y p t) z = entries (D idP (f x,f y)) (p+z) t :=
  Prod.ext (Prod.ext (m.derivative p t x ex z) (m.derivative p t x ey z))
    (Prod.ext (m.derivative p t y ex z) (m.derivative p t y ey z))

/-- If `u` matches `f`, the value at `z` of the coefficient matrix `frameC u p t` is the
deformation gradient `1 + D X` of the displacement of `body f` at the label `p + z` and time
`t`. -/
lemma frame (z : Plane) :
    val (frameC u p t) z = entries (Fiber.frame idP (body f).1) (p+z) t :=
  congrArg (fun F : Quad ℝ => unit+F) (m.diff p t d₁ d₂ z)

/-- If `u` matches `f`, then `projected u p t` is the `L²` class of the translate by `p`, at time
`t`, of the pulled back force `Fᵀ H` of the triple `body f` with temperature `f temp`. -/
lemma pull : Realizes idP (Fiber.pull idP (f temp) (body f)) p t (projected u p t) :=
  (m.net p t).op (fun z => congrArg turn (m.frame p t z))

end Matches

/-- The chosen smooth records of the seven scalar components of the `i`-th stage on `[0,T]`
(`T < s.expiry`), as a family indexed by `Piece`. -/
def approx (t : T<s.expiry) (i : ℕ) := fun h => series t h i

/-- For `T < s.expiry`, the records `approx t i` are smooth and depict the restricted `i`-th
stage `stage t i`. -/
lemma matches_stage (t : T<s.expiry) (i : ℕ) : Matches (approx t i) (stage t i) :=
  fun h => ⟨smooth t h i,displays t h i⟩

/-- For `T < s.expiry`, the limit records `data t` are smooth and depict the limiting scalars
`profile t`. -/
lemma matches_data (t : T<s.expiry) : Matches (data t) (profile t) :=
  fun h => ⟨data_smooth t h,represents t h⟩

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Phase
namespace Converge
open Piece
variable {T : ℝ} {s : Start}

variable (t : T<s.expiry) (p : Plane) (z : Time T)

/-- For `T < s.expiry`, a label `p` and a time `z ∈ [0,T]`, the `L²` entries of the records of the
piece `x` of the stages converge in `L²(ℝ²)` to the `L²` entry of the limit record. -/
lemma hlim (x : Piece) : Tendsto (fun n => (approx t n x p).1 z)
    atTop (𝓝 ((data t x p).1 z)) :=
  ((timeEval z).continuous.tendsto _).comp (data_limit t x p).fst_nhds

/-- For `T < s.expiry`, a label `p`, a time `z ∈ [0,T]` and a direction `a`, the bounded
continuous entries of the derivatives in the direction `a` of the records of the piece `x` of the
stages converge, in the supremum norm on the plane, to that of the limit record. -/
lemma dlim (x : Piece) (a : Plane) :
    Tendsto (fun n => (column a (approx t n x) p).2 z)
      atTop (𝓝 ((column a (data t x) p).2 z)) :=
  ((timeEval z).continuous.tendsto _).comp
    ((((applyDirection (Record T) a).continuous.tendsto _).comp
      (data_deriv t x p)).snd_nhds)

/-- For `T < s.expiry`, the net forces `H = W - (0, θ)` of the stages at the label `p` and time
`z` converge in `L²(ℝ²;ℝ²)` to the net force of the limit. -/
lemma net_lim : Tendsto (fun n => netV (approx t n) p z)
    atTop (𝓝 (netV (data t) p z)) :=
  (((pack.continuous.tendsto _).comp
    ((hlim t p z a₁).prodMk_nhds (hlim t p z a₂))).sub
    ((pack.continuous.tendsto _).comp
      ((tendsto_const_nhds (x:=(0:H))).prodMk_nhds (hlim t p z temp))))

/-- For `T < s.expiry`, the deformation gradients `1 + D X` of the stages at the label `p` and
time `z` converge, entrywise in the supremum norm on the plane, to that of the limit. -/
lemma frame_lim : Tendsto (fun n => frameC (approx t n) p z)
    atTop (𝓝 (frameC (data t) p z)) :=
  tendsto_const_nhds.add (((dlim t p z d₁ ex).prodMk_nhds (dlim t p z d₁ ey)).prodMk_nhds
    ((dlim t p z d₂ ex).prodMk_nhds (dlim t p z d₂ ey)))

/-- Joint continuity of a bounded bilinear map: if `L : E → (F → G)` is continuous linear with
continuous linear values, `u n → x` in `E` and `v n → y` in `F`, then `L (u n) (v n) → L x y`.
This is Mathlib's `ContinuousLinearMap.continuous₂` composed with the limit of the pair
`(u n, v n)`. -/
lemma apply_limit {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Hom E (Hom F G)) {u : ℕ → E} {v : ℕ → F} {x : E} {y : F}
    (h : Tendsto u atTop (𝓝 x)) (k : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => L (u n) (v n)) atTop (𝓝 (L x y)) :=
  (((L.continuous.comp continuous_fst).clm_apply continuous_snd).tendsto (x,y)).comp
    (h.prodMk_nhds k)

/-- For `T < s.expiry`, the pulled back forces `Fᵀ H` of the stages at the label `p` and time `z`
converge in `L²(ℝ²;ℝ²)` to the pulled back force of the limit: the matrix converges in the
multiplier (supremum) norm and the vector in `L²`. -/
lemma projected_lim : Tendsto (fun n => projected (approx t n) p z)
    atTop (𝓝 (projected (data t) p z)) := by
  have a := frame_lim t p z
  have w : Tendsto (fun n => turn (frameC (approx t n) p z))
      atTop (𝓝 (turn (frameC (data t) p z))) :=
    (a.fst_nhds.fst_nhds.prodMk_nhds a.snd_nhds.fst_nhds).prodMk_nhds
      (a.fst_nhds.snd_nhds.prodMk_nhds a.snd_nhds.snd_nhds)
  exact apply_limit op w (net_lim t p z)

/-- The momentum equation in the limit: for `0 < T < s.expiry`, at every label and every time in
`[0,T]` the translate of the pulled back force `Fᵀ H` of the limiting fields is the `L²`
representative of an element of `freeᗮ`, the orthogonal complement of the solenoidal fields.
It holds for every stage and `freeᗮ` is closed, so it passes to the `L²` limit. -/
theorem momentum (ht : 0<T) :
    Located idP freeᗮ (pull idP (profile t temp) (body (profile t))) := by
  intro p z
  refine ⟨_,?_,(matches_data t).pull p z⟩
  apply free.isClosed_orthogonal.mem_of_tendsto (projected_lim t p z)
  exact Eventually.of_forall fun i => (stage_exact ht t i).mom.member
    ((matches_stage t i).pull p z)

/-- The limiting fields solve the exact material Boussinesq equations on the plane: for
`0 < T < s.expiry`, the triple `body (profile t)` with temperature `profile t temp` satisfies
`Exact` on `[0,T]` with the identity embedding and the trivial period set `{0}`, i.e. the time
derivative relations, `X(0) = 0`, `det (1 + D X) = 1` and `Fᵀ H ∈ 𝒱^⊥` on every translate. -/
theorem exactPath (ht : 0<T) :
    Exact idP {0} ht (profile t temp) (body (profile t)) := by
  have q (a : Scalar T) : Repeats ({0}:Set Plane) a := by
    rintro p (rfl : p=0) x
    rw [add_zero]
  exact ⟨motion ht t,initial ht t,q _,⟨⟨q _,q _⟩,⟨q _,q _⟩,⟨q _,q _⟩⟩,
    incompressible ht t,momentum t ht⟩

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Phase
namespace Converge
open Piece
variable {T : ℝ} {s : Start}

/-- Minus the second component, at the label `0` and time `t`, of the covector `(adj F)ᵀ ∇θ`,
where `F = 1 + D X` is the deformation gradient of the displacement of `body f` and `θ = f temp`
(label derivatives on the plane); explicitly it is `F₁₂ ∂₁θ - F₁₁ ∂₂θ`. Algebraically
`(adj F)ᵀ = F⁻ᵀ` when `det F = 1`, so this is the candidate for minus the vertical derivative of
the temperature in physical position along the path of the label `0`; that identification needs
the inverse flow map and is not made in this module. -/
def vertical (f : Piece → Scalar T) (t : Time T) :=
  -(atPath idP (f temp) (body f) 0 t).g.2

/-- For `T < s.expiry` and a time `z ∈ [0,T]`, the quantity `vertical` of the restricted stages
at time `z` converges to that of the limiting fields; it is a polynomial in first label
derivatives at `0`, which converge. -/
lemma vertical_lim (t : T<s.expiry) (z : Time T) :
    Tendsto (fun i => vertical (stage t i) z) atTop (𝓝 (vertical (profile t) z)) := by
  have a := (Point.const 1).add (slope t d₁ ex)
  have b := (Point.const 0).add (slope t d₁ ey)
  have d := slope t temp ex
  have e := slope t temp ey
  have q := (((b 0).neg.mul (d 0)).add ((a 0).mul (e 0))).neg
  exact ((timeEval z).continuous.tendsto _).comp q

/-- For a triple `X` with smooth components and a smooth temperature `θ` on a parameter space
`P`, the covector `(adj F)ᵀ ∇θ` at the label `0` and time `z` is the same whether computed for the
restrictions to the physical plane along `ι` or for `(θ, X)` with the physical derivatives along
`ι`. -/
lemma physical_grad {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {X : Body P T} {θ : Field P T} (v : Nice X) (u : Reg θ) (ι : Hom Plane P) (z : Time T) :
    (atPath idP (physical ι θ) (restrictB ι X) 0 z).g =
      (atPath ι θ X 0 z).g := by
  have a : grad idP (physical ι θ) = restrictV ι (grad ι θ) :=
    Prod.ext (physical_col u ex) (physical_col u ey)
  change covec (entries (frame idP (restrictV ι X.1)) 0 z)
    (spot (grad idP (physical ι θ)) 0 z) = _
  rw [a,physical_frame v.a]
  change (atPath ι θ X (ι 0) z).g = _
  rw [map_zero]

/-- For a stage `a` and a time `z ∈ [0,T]` with `T ≤ a.T`, minus the second component of
`(adj F)ᵀ ∇θ` at the label `0`, computed for the fields of `a` cut to `[0,T]` and restricted to
the physical plane, equals `a.central z`, the same quantity along the original path of `a`. -/
lemma central (a : State s) (k : T≤a.T) (z : Time T) :
    -(atPath idP (physical a.ι (cut k a.θ)) (restrictB a.ι (cutB k a.X)) 0 z).g.2 =
      a.central z := by
  have u := a.station.flow
  rw [physical_grad (u.energy.nice.cut _) (Reg.cut u.heat.smooth _),
    cut_atPath _ u.energy.nice u.heat.smooth]
  exact congrArg (fun y : Scene => -y.g.2)
    (track_eq a.ht a.ι a.θ a.X (toTime k z)).symm

/-- The peaks persist in the limit: if `T < s.expiry` and the starting time `τ_j = s.stamp j` of
the `j`-th shear cycle satisfies `τ_j ≤ T`, then at that time the limiting fields on `[0,T]`
satisfy `G_j/2 - 2 ≤ vertical (profile t)`, where `G_j = g_j²` is the square of the speed `g_j` of
the `j`-th cycle; that is, `-((adj F)ᵀ ∇θ)₂ ≥ G_j/2 - 2` at the label `0`. It follows from the
bound `Start.lower` for all stages `i ≥ j` and `vertical_lim`. -/
theorem peak (t : T<s.expiry) {j : ℕ} (h : s.stamp j ≤ T) :
    (s.run j).c.G/2-2 ≤ vertical (profile t) ⟨s.stamp j,(s.run j).c.start,h⟩ := by
  let z : Time T := ⟨s.stamp j,(s.run j).c.start,h⟩
  apply ge_of_tendsto (vertical_lim t z)
  filter_upwards [eventually_ge_atTop j] with i k
  exact (s.lower k).trans (central (s.run i) (s.within t i) z).symm.le

end Converge

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Scales Phase
variable {s : Start} {a : State s} {U : ℝ}

/-- Under the phase control `b.Master q`, the undifferentiated increments `b.change h` of each
piece `h` between the stages of the family `b` and their children have order
`-(6/5) * b.ratioAt 19 = -(6/5) * (ratio 19)^b.depth` in the energy mode (`Order` with multiplier
and energy bounds) on the deck `b.child.top.deck`, whose time intervals are the whole existence
intervals of the child stages. No derivative is taken: the increments divided by the wavelength
have order `0` and multiplying back by the wavelength gives the stated rate. -/
lemma Phase.Family.Master.value {m : Horizon ℕ} {b : Family s m} {q : ℝ}
    (w : b.Master q) (h : Piece) :
    Order b.child.top.deck true (-(6/5)*b.ratioAt 19) (b.change h) := by
  have u := (w.change h).order.smul b.wave
  rw [add_zero] at u
  exact u.congr (Eventually.of_forall fun i => smul_inv_smul₀ (b.a i).wave_pos.ne' _)

namespace Start
variable (s)

/-- At order zero the geometric majorant holds up to and including the expiration time: for each
piece `h` (displacement, velocity, acceleration or temperature component) and all large `i`, the
increment `(s.run i).delta h` from stage `i` to stage `i+1`, restricted to the closed time interval
`[0, s.expiry]`, has multiplier and energy bounds `2^{-i}` (`fee i`) at some radius `r`, along the
embedding `(s.run i).extension` of the plane in the parameter space of stage `i+1`. No spatial
derivative is taken. -/
lemma decay_closed (h : Piece) : ∀ᶠ i in atTop, ∃ r,
    Mult (s.run i).extension r (fee i) (cut (s.stay i) ((s.run i).delta h)) ∧
    Energy (s.run i).extension r (fee i) (cut (s.stay i) ((s.run i).delta h)) := by
  let b := s.layer 0
  have v : b.Brief := s.brief
  obtain ⟨r,u,_,a,e⟩ := (Family.base v).value h
  have n := mul_neg_of_neg_of_pos (by norm_num : -(6/5:ℝ)<0) (b.ratio_pos 19)
  apply after_shift (k:=0)
  change ∀ᶠ i in atTop, _ at e
  filter_upwards [e,s.beats 0 a n] with i z y
  exact ⟨r i,(z.mult.mono y).cut (s.stay (i+1)),((z.en rfl).mono y).cut (s.stay (i+1))⟩
end Start

namespace Converge
open Endpoint Piece

/-- The component `h` of the `i`-th stage restricted to the closed time interval `[0, s.expiry]`
and to the physical plane. -/
def total (s : Start) (h : Piece) (i : ℕ) : Scalar s.expiry :=
  physical (s.run i).ι (cut (s.spare i).le ((s.run i).component h))

/-- Each `total s h i` is depicted by some record that is smooth in the label: a pair of an `L²`
class and a bounded continuous function for every translate, continuous on `[0, s.expiry]`. -/
lemma total_view (s : Start) (h : Piece) (i : ℕ) :
    ∃ v, ContDiff ℝ ∞ v ∧ Depicts v (total s h i) :=
  energy_view (((s.run i).component_energy h).cut (s.spare i).le)

/-- A chosen smooth record depicting `total s h i` on `[0, s.expiry]` (by `total_view`). -/
def full (s : Start) (h : Piece) (i : ℕ) := (total_view s h i).choose

/-- The record `full s h i` depicts the scalar `total s h i` on `[0, s.expiry]`. -/
lemma full_view (s : Start) (h : Piece) (i : ℕ) :
    Depicts (full s h i) (total s h i) := (total_view s h i).choose_spec.2

/-- Consecutive records on `[0, s.expiry]` have geometrically small differences (`Geometric`):
there is a constant `C` (the proof gives `C = 1`) such that for all large `i` and every label `x`,
`‖full s h (i+1) x - full s h i x‖ ≤ C * 2^{-i}`, the norm of a record being the larger of the
`L²` and supremum norms of its two entries, uniformly in time. A consequence of
`Start.decay_closed`. -/
lemma full_rate (s : Start) (h : Piece) : Geometric (full s h) := by
  refine ⟨1,?_⟩
  filter_upwards [s.decay_closed h] with i q
  obtain ⟨_,m,k⟩ := q
  intro p
  rw [one_mul]
  have d := (full_view s h (i+1)).sub (full_view s h i)
  have e : total s h (i+1) - total s h i =
      physical (s.run i).extension (cut (s.stay i) ((s.run i).delta h)) := rfl
  rw [e] at d
  exact view_norm d k m p

/-- The pointwise limit, as `i → ∞`, of the records `full s h i` of the piece `h` on the closed
interval `[0, s.expiry]`. -/
def terminal (s : Start) (h : Piece) : View s.expiry := Limit.lim (full s h)
/-- The limiting scalar field of the piece `h` on the plane and on the closed time interval
`[0, s.expiry]`: the value at `0` of the bounded continuous entry of `terminal s h`. -/
def allTime (s : Start) (h : Piece) : Scalar s.expiry := values (terminal s h)

/-- At every label `p`, the records `full s h i p` converge to `terminal s h p` as `i → ∞`, in the
norm of pairs of continuous paths on `[0, s.expiry]` with values in `L²` and in bounded continuous
functions. -/
lemma terminal_lim (s : Start) (h : Piece) (p : Plane) :
    Tendsto (fun i => full s h i p) atTop (𝓝 (terminal s h p)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (((full_rate s h).cauchy univ).cauchySeq (mem_univ p)))

/-- The limit record `terminal s h` depicts the limit scalar `allTime s h`: at every label `p` and
time in `[0, s.expiry]` its entries are the `L²` class and the bounded continuous function
`x ↦ allTime s h (p + x)`. In particular the limit has these two representations through the
endpoint `s.expiry`. -/
lemma terminal_view (s : Start) (h : Piece) :
    Depicts (terminal s h) (allTime s h) :=
  Depicts.limit (full_view s h) (terminal_lim s h)

/-- The limit on the closed interval extends the limits on its compact prefixes: for
`U < s.expiry`, the restriction of `allTime s h` to `[0,U]` is `profile t h`. -/
lemma compatible (t : U<s.expiry) (h : Piece) :
    cut t.le (allTime s h) = profile t h := by
  funext p
  have a : Tendsto (fun i => total s h i p) atTop (𝓝 (allTime s h p)) := by
    apply (((evaluateAt 0).continuous.tendsto _).comp (terminal_lim s h p)).congr'
    exact Eventually.of_forall fun n => congrFun (full_view s h n).recover p
  exact tendsto_nhds_unique (((cutLine t.le).continuous.tendsto _).comp a) (point t h p)

end Converge

end
end BoussinesqWholePlane.Fiber
