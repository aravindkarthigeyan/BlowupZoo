/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Eulerian

/-!
# Square integrability of all space-time derivatives of the solution

For a start datum `s` and a time `0 < T < s.expiry`, this module shows that every iterated
space-time derivative of the Eulerian velocity and temperature is square integrable over the plane
on each time slice `t ∈ (0, T)`; the conclusion `all_energy` is the energy clause of the solution.

The method is to carry, for a scalar field `f` on space-time `ST = ℝ × Plane` (coordinates
`(t, x)`), two smooth families of translates `x ↦ f (t, y + x)` on the open strip
`cylinder T = {0 < t < T}`: one valued in the bounded continuous functions `C_b(ℝ²)`
(`UniformRep`) and one valued in `L²(ℝ²)` (`SquareRep`). These representations hold for the
Lagrangian components (`stored_field`), are closed under sums, under products with a field having
the first representation, and under differentiation in a fixed space-time direction
(`Stored.col`). The chain rule through the flow map `chart s` transfers this to Eulerian fields
(`Pullback.col`), and since the flow map has unit Jacobian determinant (`changeVariables`),
square integrability in labels is square integrability in physical space.

## Main definitions

* `shiftBy`: spatial translation `(t, y) ↦ (t, y + x)`.
* `UniformRep`, `SquareRep`, `CBound`, `Stored`: the two representations of the translates.
* `Pullback`: a smooth Eulerian field whose composition with the flow map is `Stored`.
* `Slice`: a smooth map whose `n`-th space-time derivative is square integrable on every slice.

## Main results

* `stored_field`: the Lagrangian components are `Stored`.
* `Stored.col`, `Pullback.col`: stability under directional derivatives.
* `changeVariables`, `Pullback.integrable`: unit-Jacobian change of variables.
* `Pullback.slice`, `all_energy`: all derivatives of the solution are square integrable.

Companion: the subsection "All spatial derivatives are square integrable" (PDF p. 72), and
"Why the inverse is global" (p. 69) for the change of variables.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint Temporal Converge Piece
namespace Atlas
variable {T : ℝ} {ht : 0<T}
variable {s : Start} {z : ST}
variable {f g : ST → ℝ}

/-- Spatial translation of a space-time point: `shiftBy (t, y) x = (t, y + x)`. Space-time is
`ST = ℝ × Plane` with the time coordinate first. -/
def shiftBy (z : ST) (x : Plane) := (z.1,z.2+x)

/-- `UniformRep T v f` says that `v : ST → C_b(ℝ²)` (bounded continuous functions with the sup
norm) is smooth on the open strip `cylinder T = {(t, y) | 0 < t < T}` and that for every `(t, y)`
in the strip `v (t, y)` is the translate `x ↦ f (t, y + x)`, pointwise for all `x`. -/
def UniformRep (T : ℝ) (v : ST → Coeff) (f : ST → ℝ) :=
  ContDiffOn ℝ ∞ v (cylinder T) ∧ ∀ z ∈ cylinder T, ∀ x, v z x = f (shiftBy z x)
/-- `SquareRep T u f` says that `u : ST → L²(ℝ²)` is smooth on the open strip `cylinder T` and
that for every `(t, y)` in the strip the class `u (t, y)` is represented Lebesgue-almost everywhere
by the translate `x ↦ f (t, y + x)`. -/
def SquareRep (T : ℝ) (u : ST → H) (f : ST → ℝ) :=
  ContDiffOn ℝ ∞ u (cylinder T) ∧ ∀ z ∈ cylinder T, ⇑(u z) =ᵐ[volume] fun x => f (shiftBy z x)
/-- `CBound T f`: the translates of `f` admit a smooth `C_b(ℝ²)`-valued representation on
`cylinder T`, i.e. some `v` satisfies `UniformRep T v f`. -/
def CBound (T : ℝ) (f : ST → ℝ) := ∃ v, UniformRep T v f
/-- `Stored T f`: the translates `x ↦ f (t, y + x)` of the scalar field `f` depend smoothly on
`(t, y) ∈ cylinder T` both as elements of `C_b(ℝ²)` (`CBound T f`) and as elements of `L²(ℝ²)`
(some `u` satisfies `SquareRep T u f`). -/
def Stored (T : ℝ) (f : ST → ℝ) := CBound T f ∧ ∃ u, SquareRep T u f

/-- The strip `cylinder T` is invariant under spatial translation: if `z ∈ cylinder T` then
`shiftBy z x ∈ cylinder T` for every `x`. -/
lemma inside (b : z ∈ cylinder T) (x : Plane) : shiftBy z x ∈ cylinder T := b

/-- `CBound T` depends only on the values on the strip: if `CBound T f` and `f = g` on
`cylinder T`, then `CBound T g`. -/
lemma CBound.congr (i : CBound T f) (e : EqOn f g (cylinder T)) : CBound T g := by
  obtain ⟨v,a,b⟩ := i
  exact ⟨v,a,fun z k x => (b z k x).trans (e (inside k x))⟩

/-- `Stored T` depends only on the values on the strip: if `Stored T f` and `f = g` on
`cylinder T`, then `Stored T g`. -/
lemma Stored.congr (i : Stored T f) (e : EqOn f g (cylinder T)) : Stored T g := by
  obtain ⟨c,u,a,b⟩ := i
  exact ⟨c.congr e,u,a,fun z k => (b z k).trans (Eventually.of_forall fun x => e (inside k x))⟩

/-- A field with a `C_b` representation is smooth: `CBound T f` implies that `f` is `C^∞` on
`cylinder T` (evaluate the representative at `x = 0`). -/
lemma CBound.c (i : CBound T f) : ContDiffOn ℝ ∞ f (cylinder T) := by
  obtain ⟨v,a,b⟩ := i
  apply ((BoundedContinuousFunction.evalCLM ℝ (0:Plane)).contDiff.comp_contDiffOn a).congr
  intro z j
  change f z = v z 0
  simpa only [shiftBy,add_zero,Prod.mk.eta] using (b z j 0).symm

/-- For `0 < T < s.expiry`, every Lagrangian component `field s x` (displacement, velocity,
acceleration or temperature, as a function of time and label) is `Stored T`: the limit data
`data t x` of the construction supply both the `C_b` and the `L²` representation of its
translates, smooth on `cylinder T`. -/
lemma stored_field (ht : 0<T) (t : T<s.expiry) (x : Piece) : Stored T (field s x) := by
  let v := data t x
  have m := matches_data t
  have h (n : ℕ) := all_levels m (exactPath t ht) (frozen ht t) n x
  refine ⟨⟨realTime ht (Temporal.row (Temporal.sup v)),?_,?_⟩,
    realTime ht (Temporal.row (square v)),?_,?_⟩
  · exact contDiffOn_infty.mpr fun n => ((h n).sup m).joint
  · intro z a y
    rw [same t ht x (inside a y)]
    exact (m x).2.bounded z.2 (clampTime ht z.1) y
  · exact contDiffOn_infty.mpr fun n => Regular.joint (h n)
  · intro z a
    apply ((m x).2.square (clampTime ht z.1) z.2).trans
    exact Eventually.of_forall fun y => (same t ht x (inside a y)).symm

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
variable {f g : ST → ℝ}

namespace CBound

/-- Every constant field `fun _ => a` satisfies `CBound T`, for any `T`. -/
lemma const (T : ℝ) (a : ℝ) : CBound T (fun _ => a) :=
  ⟨fun _ => BoundedContinuousFunction.const Plane a,contDiffOn_const,fun _ _ _ => rfl⟩

/-- If `CBound T f` and `CBound T g`, then `CBound T (f + g)` (pointwise sum). -/
lemma add (h : CBound T f) (k : CBound T g) : CBound T (fun z => f z + g z) := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  exact ⟨fun z => u z + v z,a.add c,fun z i x => congrArg₂ (·+·) (b z i x) (d z i x)⟩

/-- If `CBound T f`, then `CBound T (-f)`. -/
lemma neg (h : CBound T f) : CBound T (fun z => -f z) := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨fun z => -u z,a.neg,fun z i x => congrArg Neg.neg (b z i x)⟩

/-- If `CBound T f` and `CBound T g`, then `CBound T (f - g)` (pointwise difference). -/
lemma sub (h : CBound T f) (k : CBound T g) : CBound T (fun z => f z - g z) :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

/-- If `CBound T f` and `CBound T g`, then `CBound T (f * g)` (pointwise product), since
multiplication in `C_b(ℝ²)` is smooth. -/
lemma mul (h : CBound T f) (k : CBound T g) : CBound T (fun z => f z * g z) := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  exact ⟨fun z => u z * v z,a.mul c,fun z i x => congrArg₂ (·*·) (b z i x) (d z i x)⟩

end CBound

/-- If `Stored T f` and `Stored T g`, then `Stored T (f + g)` (pointwise sum). -/
lemma Stored.add (h : Stored T f) (k : Stored T g) : Stored T (fun z => f z + g z) := by
  obtain ⟨i,u,a,b⟩ := h
  obtain ⟨j,v,c,d⟩ := k
  exact ⟨i.add j,fun z => u z+v z,a.add c,fun z l =>
    (Lp.coeFn_add _ _).trans ((b z l).add (d z l))⟩

/-- If `Stored T f` and `CBound T g`, then `Stored T (g * f)`: the `L²` representation of the
product is obtained by letting the `C_b` representative of `g` act by multiplication on that of
`f`. -/
lemma Stored.mul (h : Stored T f) (k : CBound T g) : Stored T (fun z => g z * f z) := by
  refine ⟨k.mul h.1,?_⟩
  obtain ⟨u,a,b⟩ := h.2
  obtain ⟨v,c,d⟩ := k
  refine ⟨fun z => multiply (v z) (u z),
    (multiply.contDiff.comp_contDiffOn c).clm_apply a,fun z j => ?_⟩
  apply (act_of_eq _ (b z j)).trans
  exact Eventually.of_forall fun x => congrArg (· * _) (d z j x)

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
variable {f g : ST → ℝ}

/-- If `z ∈ cylinder T` and `d` is any space-time vector, then `z + r • d ∈ cylinder T` for all
real `r` sufficiently close to `0` (the strip is open). -/
lemma line_in (a : z ∈ cylinder T) (d : ST) :
    ∀ᶠ r : ℝ in 𝓝 0, z+r • d ∈ cylinder T := by
  have e : Continuous (fun r : ℝ => z+r • d) := by fun_prop
  exact e.continuousAt.eventually ((cylinder_open T).eventually_mem (by simpa using a))

/-- Translation commutes with moving along a line:
`shiftBy (z + r • d) x = shiftBy z x + r • d`. -/
lemma shift_affine (z d : ST) (r : ℝ) (x : Plane) :
    shiftBy (z+r • d) x = shiftBy z x + r • d :=
  Prod.ext rfl (add_right_comm z.2 (r • d.2) x)

/-- If `u : ST → E` is `C^∞` on `cylinder T`, then so is its directional derivative
`column d u = fun z => fderiv ℝ u z d`, for every fixed direction `d`. -/
lemma col_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ST → E}
    (b : ContDiffOn ℝ ∞ u (cylinder T)) (d : ST) : ContDiffOn ℝ ∞ (column d u) (cylinder T) :=
  (b.fderiv_of_isOpen (cylinder_open _) (by simp)).clm_apply contDiffOn_const

/-- If `u : ST → E` is `C^∞` on `cylinder T` and `z ∈ cylinder T`, then `r ↦ u (z + r • d)` has
derivative `column d u z` at `r = 0`. This is `HasFDerivAt.hasLineDerivAt` specialized to a
function smooth on the open strip. -/
lemma der_on {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ST → E}
    (b : ContDiffOn ℝ ∞ u (cylinder T)) (d : ST) (a : z ∈ cylinder T) :
    HasDerivAt (fun r : ℝ => u (z+r • d)) (column d u z) 0 :=
  ((b.contDiffAt ((cylinder_open T).mem_nhds a)).differentiableAt
    (by simp)).hasFDerivAt.hasLineDerivAt d

/-- `CBound T` is preserved by differentiation in a fixed space-time direction: if `CBound T f`
then `CBound T (column d f)`, where `column d f z = fderiv ℝ f z d`; the representative is the
directional derivative of the `C_b`-valued representative of `f`. -/
lemma CBound.col (h : CBound T f) (d : ST) : CBound T (column d f) := by
  have c := h.c
  obtain ⟨v,a,b⟩ := h
  refine ⟨column d v,col_on a d,fun z i x => ?_⟩
  have j := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0 (der_on a d i)
  apply j.unique
  apply (der_on c d (inside i x)).congr_of_eventuallyEq
  filter_upwards [line_in i d] with r k
  change v (z+r • d) x = f (shiftBy z x + r • d)
  rw [b _ k,shift_affine]

/-- `Stored T` is preserved by differentiation in a fixed space-time direction: if `Stored T f`
then `Stored T (column d f)`. The directional derivative of the `L²`-valued representative is
identified almost everywhere with the pointwise derivative by `ae_time`. -/
lemma Stored.col (h : Stored T f) (d : ST) : Stored T (column d f) := by
  classical
  obtain ⟨c,u,a,b⟩ := h
  refine ⟨c.col d,column d u,col_on a d,fun z i => ?_⟩
  refine ae_time (der_on a d i)
    (g:=fun r x => if z+r • d ∈ cylinder T then f (shiftBy (z+r • d) x) else u (z+r • d) x)
    (fun x => ?_) ?_
  · apply (der_on c.c d (inside i x)).congr_of_eventuallyEq
    filter_upwards [line_in i d] with r k
    rw [ite_eq_left k,shift_affine]
  intro r
  by_cases k : z+r • d ∈ cylinder T
  · simpa only [ite_eq_left k] using b _ k
  simpa only [ite_eq_right k] using (EventuallyEq.rfl (f:=⇑(u (z+r • d))) (l:=ae volume))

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
variable {f g : ST → ℝ}

/-- Matrix times vector preserves `CBound T`: if the four entries of the `2 × 2` matrix field
`A` and the two components of the vector field `x` satisfy `CBound T`, then so do both components
of `times (A z) (x z)`. -/
lemma CBound.times {A : ST → Quad ℝ} {x : ST → Plane}
    (i : CBound T (fun z => (A z).1.1)) (j : CBound T (fun z => (A z).1.2))
    (k : CBound T (fun z => (A z).2.1)) (l : CBound T (fun z => (A z).2.2))
    (p : CBound T (fun z => (x z).1)) (q : CBound T (fun z => (x z).2)) :
    CBound T (fun z => (Fiber.times (A z) (x z)).1) ∧
    CBound T (fun z => (Fiber.times (A z) (x z)).2) :=
  ⟨(i.mul p).add (j.mul q),(k.mul p).add (l.mul q)⟩

/-- For `0 < T < s.expiry` and a fixed space-time vector `d = (a, w)`, both spatial components
of `down (J s z) (speed s z) d = (a, cof (J s z) (w - a • speed s z))` satisfy `CBound T` as
functions of `z`. Here `J s = 1 + ∇(displacement)` is the Jacobian matrix of the flow map,
`cof` its adjugate and `speed s` the Lagrangian velocity; at points of `cylinder s.expiry`, where
`det (J s z) = 1`, this map inverts the derivative of `chart s` (`chart_d`, `cancel_up`). -/
lemma down_bounds (ht : 0<T) (a : T<s.expiry) (d : ST) :
    CBound T (fun z => (down (J s z) (speed s z) d).2.1) ∧
    CBound T (fun z => (down (J s z) (speed s z) d).2.2) := by
  have r (h : Piece) := (stored_field ht a h).1
  have x := r d₁
  have y := r d₂
  have v := (CBound.const T d.2.1).sub ((CBound.const T d.1).mul (r v₁))
  have w := (CBound.const T d.2.2).sub ((CBound.const T d.1).mul (r v₂))
  have b := CBound.times (A:=fun z => cof (J s z)) (x:=fun z => d.2 - d.1 • speed s z)
    ((CBound.const T 1).add (y.col (0,ey))) ((CBound.const T 0).add (x.col (0,ey))).neg
    ((CBound.const T 0).add (y.col (0,ex))).neg ((CBound.const T 1).add (x.col (0,ex))) v w
  simp only [down_on,linear_on]
  exact b

/-- `Pullback s T f` says that the scalar field `f` (in physical coordinates) is `C^∞` on
`cylinder T` and that its composition with the flow map `chart s : (t, p) ↦ (t, pos s t p)`
(label to position) is `Stored T`. -/
def Pullback (s : Start) (T : ℝ) (f : ST → ℝ) :=
  ContDiffOn ℝ ∞ f (cylinder T) ∧ Stored T (f ∘ chart s)

/-- If `T < s.expiry`, then `cylinder T ⊆ cylinder s.expiry`. -/
lemma promote (t : T<s.expiry) (a : z ∈ cylinder T) : z ∈ cylinder s.expiry :=
  ⟨a.1,a.2.trans t⟩

/-- For `0 < T < s.expiry`, each Eulerian component `value s h = field s h ∘ label s` satisfies
`Pullback s T`: it is smooth on the strip and its composition with the flow map is the Lagrangian
component `field s h`, which is `Stored T` by `stored_field`. -/
lemma value_stored (ht : 0<T) (t : T<s.expiry) (h : Piece) : Pullback s T (value s h) :=
  ⟨fun _ k => (value_c h (promote t k)).contDiffWithinAt,
    (stored_field ht t h).congr fun _ k => (value_at (promote t k) h).symm⟩

/-- `Pullback s T` is preserved by differentiation in a fixed space-time direction, for
`0 < T < s.expiry`: if `Pullback s T f` then `Pullback s T (column d f)`. By the chain rule
through `chart s` and `det (J s) = 1`, `(column d f) ∘ chart s` is a combination of directional
derivatives of `f ∘ chart s` with the `CBound` coefficients of `down_bounds`. -/
lemma Pullback.col (a : Pullback s T f) (ht : 0<T) (t : T<s.expiry) (d : ST) :
    Pullback s T (column d f) := by
  obtain ⟨x,y⟩ := down_bounds ht t d
  have i := ((a.2.col (1,0)).mul (CBound.const T d.1)).add
    (((a.2.col (0,ex)).mul x).add ((a.2.col (0,ey)).mul y))
  refine ⟨col_on a.1 d,i.congr (fun z b => ?_)⟩
  have k := promote t b
  have c : DifferentiableAt ℝ f (chart s z) :=
    (a.1.contDiffAt ((cylinder_open _).mem_nhds
      (show chart s z ∈ cylinder T from b))).differentiableAt (by simp)
  let w := down (J s z) (speed s z) d
  have e := DFunLike.congr_fun (c.hasFDerivAt.comp z (chart_d k)).fderiv w
  rw [ContinuousLinearMap.comp_apply,show lift (J s z) (speed s z) w = d from
    cancel_up (det_one k) _ _,decomposition] at e
  refine Eq.trans ?_ e
  change d.1 * rate (f ∘ chart s) z + (w.2.1 * (grad (f ∘ chart s) z).1 +
    w.2.2 * (grad (f ∘ chart s) z).2) = d.1 * rate (f ∘ chart s) z +
    pair (grad (f ∘ chart s) z) w.2
  unfold pair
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
variable {f g : ST → ℝ}

variable {t : ℝ}

/-- If `Stored T f` and `t ∈ (0, T)`, then `x ↦ ‖f (t, x)‖²` is Lebesgue integrable over the
plane (it represents the `L²` class attached to the point `(t, 0)`). -/
lemma Stored.integrable (a : Stored T f) (h : t ∈ Ioo 0 T) :
    Integrable (fun x : Plane => ‖f (t,x)‖^2) := by
  obtain ⟨u,_,b⟩ := a.2
  have i : Integrable (fun x => ‖u (t,0) x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  apply i.congr
  filter_upwards [b (t,0) h] with x e
  rw [e]
  simp only [shiftBy,zero_add]

/-- For `t ∈ (0, s.expiry)` and any label `p`, the linear map `linear (J s (t, p))` on the plane
(the spatial derivative of the flow map `pos s t` at `p`) has determinant `1`. -/
lemma jacobian (a : t ∈ Ioo 0 s.expiry) (p : Plane) :
    (linear (J s (t,p))).det = 1 := (linear_det _).trans (det_one (s:=s) (z:=(t,p)) a)

/-- A global change of variables with exactly unit Lebesgue Jacobian: for `t ∈ (0, s.expiry)` and
any `g : Plane → ℝ`, `g` is Lebesgue integrable if and only if `g ∘ pos s t` is, where `pos s t` is
the flow map (label to position) at time `t`, a bijection of the plane with Jacobian determinant
`1`. -/
lemma changeVariables (a : t ∈ Ioo 0 s.expiry) (g : Plane → ℝ) :
    Integrable g ↔ Integrable (fun x => g (pos s t x)) := by
  have i := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f:=pos s t) (f':=fun p => linear (J s (t,p))) volume
    MeasurableSet.univ (fun p _ => (pos_d a p).hasFDerivWithinAt) (bij a).1.injOn g
  rw [Set.image_univ,(bij a).2.range_eq,integrableOn_univ,integrableOn_univ] at i
  simpa only [jacobian a,abs_one,one_smul] using i

/-- If `Pullback s T f`, `T < s.expiry` and `t ∈ (0, T)`, then `x ↦ ‖f (t, x)‖²` is Lebesgue
integrable over the plane in physical coordinates, by `Stored.integrable` and the unit-Jacobian
change of variables `changeVariables`. -/
lemma Pullback.integrable (p : Pullback s T f) (b : T<s.expiry) (a : t ∈ Ioo 0 T) :
    Integrable (fun x : Plane => ‖f (t,x)‖^2) :=
  (changeVariables (s:=s) (t:=t) ⟨a.1,a.2.trans b⟩ _).mpr (p.2.integrable a)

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
open Limit
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ST → E} {n : ℕ}

/-- `Slice T n u` says that `u : ST → E` is `C^∞` on `cylinder T` and that on every time slice
`t ∈ (0, T)` its `n`-th iterated space-time Fréchet derivative is square integrable over the plane
(`finiteAt t u n`, operator norm, time derivatives included). -/
structure Slice (T : ℝ) (n : ℕ) (u : ST → E) : Prop where
  /-- `u` is `C^∞` on the open strip `cylinder T`. -/
  smooth : ContDiffOn ℝ ∞ u (cylinder T)
  /-- For every `t ∈ (0, T)` the `n`-th space-time derivative of `u` is square integrable on
  the slice `t`. -/
  energy : ∀ t ∈ Ioo 0 T, finiteAt t u n

namespace Slice

/-- `Slice T n` depends only on the values on the strip: if `Slice T n u` and `u = v` on
`cylinder T`, then `Slice T n v`. -/
lemma congr (a : Slice T n u) (e : EqOn u v (cylinder T)) : Slice T n v := by
  refine ⟨a.smooth.congr e.symm,fun t h => ?_⟩
  induction n generalizing E with
  | zero =>
    change Integrable (fun x : Plane => ‖v (t,x)‖^2) volume
    have w : Integrable (fun x : Plane => ‖u (t,x)‖^2) volume := a.energy t h
    apply w.congr
    exact Eventually.of_forall fun x =>
      congrArg (fun p => ‖p‖^2) (e (show (t,x) ∈ cylinder T from h))
  | succ n ih =>
    exact ih (u:=fderiv ℝ u) (v:=fderiv ℝ v)
      ⟨a.smooth.fderiv_of_isOpen (cylinder_open _) (by simp),a.energy⟩
      fun _ i => (e.eventuallyEq_of_mem ((cylinder_open _).mem_nhds i)).fderiv_eq

/-- If `Slice T (n + 1) u`, then the Fréchet derivative satisfies `Slice T n (fderiv ℝ u)`. -/
lemma col (a : Slice T (n+1) u) : Slice T n (fderiv ℝ u) :=
  ⟨a.smooth.fderiv_of_isOpen (cylinder_open _) (by simp),a.energy⟩

/-- If `u` is `C^∞` on `cylinder T` and `Slice T n (fderiv ℝ u)`, then `Slice T (n + 1) u`. -/
lemma raise (h : ContDiffOn ℝ ∞ u (cylinder T)) (a : Slice T n (fderiv ℝ u)) :
    Slice T (n+1) u := ⟨h,a.energy⟩

/-- If `Slice T 0 u` and `t ∈ (0, T)`, then the slice `x ↦ u (t, x)` belongs to `L²` of the
plane with Lebesgue measure. This is `MeasureTheory.memLp_two_iff_integrable_sq_norm` applied to
the continuous slice. -/
lemma mem (a : Slice T 0 u) {t : ℝ} (h : t ∈ Ioo 0 T) :
    MemLp (fun x : Plane => u (t,x)) 2 volume := by
  have c : Continuous (fun x : Plane => u (t,x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (a.smooth.contDiffAt ((cylinder_open _).mem_nhds
        (show (t,x) ∈ cylinder T from h))).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)
  exact (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr (a.energy t h)

/-- If `u` is `C^∞` on `cylinder T` and every slice `x ↦ u (t, x)`, `t ∈ (0, T)`, belongs to
`L²` of the plane, then `Slice T 0 u`. -/
lemma zero (c : ContDiffOn ℝ ∞ u (cylinder T))
    (a : ∀ t ∈ Ioo 0 T, MemLp (fun x : Plane => u (t,x)) 2 volume) : Slice T 0 u :=
  ⟨c,fun t h => (memLp_two_iff_integrable_sq_norm (a t h).aestronglyMeasurable).mp (a t h)⟩

/-- If `Slice T n u`, then `u` is differentiable at every point of `cylinder T`. -/
lemma diff (a : Slice T n u) (h : z ∈ cylinder T) : DifferentiableAt ℝ u z :=
  (a.smooth.contDiffAt ((cylinder_open T).mem_nhds h)).differentiableAt (by simp)

end Slice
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
open Limit
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ST → E} {n : ℕ}

namespace Slice

/-- If `Slice T n u` and `Slice T n v`, then `Slice T n (u + v)`. -/
lemma add (a : Slice T n u) (b : Slice T n v) : Slice T n (u+v) := by
  have s := a.smooth.add b.smooth
  induction n generalizing E with
  | zero => exact zero s fun t h => (a.mem h).add (b.mem h)
  | succ n ih =>
    apply raise s
    have j := ih a.col b.col (a.col.smooth.add b.col.smooth)
    exact j.congr fun _ h => (((a.diff h).hasFDerivAt.add (b.diff h).hasFDerivAt).fderiv).symm

/-- If `Slice T n u` and `L : E →L[ℝ] F` is a continuous linear map, then
`Slice T n (L ∘ u)`. -/
lemma map (a : Slice T n u) (L : Hom E F) : Slice T n (⇑L ∘ u) := by
  induction n generalizing E F with
  | zero =>
    exact zero (L.contDiff.comp_contDiffOn a.smooth)
      (fun _ h => (a.mem h).continuousLinearMap_comp L)
  | succ n ih =>
    apply raise (L.contDiff.comp_contDiffOn a.smooth)
    have j := ih a.col (ContinuousLinearMap.compL ℝ ST E F L)
    exact j.congr fun x h => (L.hasFDerivAt.comp x (a.diff h).hasFDerivAt).fderiv.symm

end Slice

/-- If `Pullback s T f` with `0 < T < s.expiry`, then `Slice T n f` for every `n`: every
iterated space-time derivative of `f` is square integrable on each slice `t ∈ (0, T)`. The
induction writes `fderiv ℝ f` through the three directional derivatives of `f` along the time
axis and the two coordinate axes (`Pullback.col`). -/
lemma Pullback.slice {f : ST → ℝ} (a : Pullback s T f) (ht : 0<T)
    (b : T<s.expiry) (n : ℕ) : Slice T n f := by
  induction n generalizing f with
  | zero => exact ⟨a.1,fun _ h => a.integrable b h⟩
  | succ n ih =>
    apply Slice.raise a.1
    let R := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ST ℝ
    have r (v : ST) := ih (a.col ht b v)
    have w := ((r (1,0)).map (R dt)).add
      (((r (0,ex)).map (R first)).add ((r (0,ey)).map (R second)))
    apply w.congr
    intro z _
    apply ContinuousLinearMap.ext
    intro x
    change Temporal.total (rate f z) (grad f z).1 (grad f z).2 x = fderiv ℝ f z x
    rw [total_val,decomposition]
    simp only [pair,smul_eq_mul]
    ring

/-- For every `t ∈ (0, s.expiry)` the solution has finite energy of all orders at time `t`:
every iterated space-time derivative of the two velocity components and of the temperature of
`solution s` is square integrable over the plane on the slice `t` (`Fields.energy`; nothing is
asserted about the pressure). It supplies the energy clause for the time-translated solution in
`translated` (`Proof/Impact.lean`). -/
theorem all_energy {t : ℝ} (h : t ∈ Ioo 0 s.expiry) : (solution s).energy t := by
  obtain ⟨T,i,b⟩ := exists_between h.2
  have q (x : Piece) (n : ℕ) := ((value_stored (h.1.trans i) b x).slice
    (h.1.trans i) b n).energy t ⟨h.1,i⟩
  exact fun n => ⟨q v₁ n,q v₂ n,q temp n⟩

end Atlas

end
end BoussinesqWholePlane.Fiber
