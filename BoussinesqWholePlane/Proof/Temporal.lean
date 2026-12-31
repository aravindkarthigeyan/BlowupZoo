/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Balance

/-!
# Joint regularity in time and space of families of paths

A solution produced by the fixed-point construction is a map `u : Plane → Path T E`, smooth in
the spatial parameter with values in continuous paths on `[0,T]`. This module converts such
objects into functions on space-time `ST = ℝ × Plane` (coordinate order `(t,(x,y))`, sup norm)
and proves that they are jointly `C^n` on the open cylinder `(0,T) × ℝ²`, by induction on the
number `n` of derivatives: if `v p` is the time derivative of `u p` in the integrated sense
`Rate`, then the space-time derivative of `(t,p) ↦ u p t` is assembled from `v` and the two
spatial derivatives of `u` (`derivative`), so one more joint derivative is gained (`gain`).
It also builds the bounded linear map `collect`, which recovers the bounded continuous profile
of a field from the spatial 2-jet of its `L²` translation orbit, so that regularity of the
`L²` component transfers to the sup-norm component and to the scalar field itself. The results
are used in `Mass.lean` (`Fits`, `all_levels`, `jointly`) and `Atlas.lean`. Companion: the
subsection "An induction on time regularity" (PDF page 68).

## Main definitions

* `Temporal.Row`, `Temporal.ST`, `Temporal.cylinder`, `Temporal.realTime`: time-indexed
  families of functions on the plane, space-time, the open cylinder, and the function on
  space-time defined by a family.
* `Temporal.Order`, `Temporal.Regular`: joint `C^n` regularity on the cylinder of the spatial
  derivatives of order at most `k`, respectively of all orders.
* `Temporal.row`: the family `t ↦ (p ↦ u p t)` of a path-valued map `u`.
* `Temporal.total`: the linear map on space-time with prescribed partial derivatives.
* `Temporal.collect`: the readout of all point values of the translates of a 2-jet.
* `Temporal.square`, `Temporal.sup`: the `L²` and the bounded continuous component of a view.

## Main results

* `Temporal.Order.add`, `Temporal.Order.pair`, `Temporal.Order.app`, `Temporal.Order.compAt`
  and their `Temporal.Regular` versions: closure of joint regularity under sums, pairs,
  application of operator-valued families and composition with smooth maps.
* `Temporal.derivative`: the space-time Fréchet derivative of a family with a rate.
* `Temporal.gain`: if `row u` and the family `row v` of its rate are both `Regular` of order
  `n`, then `row u` is `Regular` of order `n+1`.
* `Temporal.Regular.sup`, `Temporal.Regular.scalar`: transfer of regularity from the `L²`
  component of a view to its bounded continuous component and to the depicted scalar field.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}

/-- A time-indexed family of `E`-valued functions on the plane: `u t p` is the value at time
`t ∈ [0,T]` and position `p ∈ ℝ²`. -/
abbrev Row (T : ℝ) (E : Type) := Time T → Plane → E
/-- Space-time `ℝ × ℝ²`, with points written `(t, p) = (t, (x, y))`: time is the first
coordinate. It carries the product (sup) norm. -/
abbrev ST := ℝ × Plane
/-- The open space-time cylinder `(0,T) × ℝ²`: the points `(t, p)` with `0 < t < T`. -/
def cylinder (T : ℝ) : Set ST := {z | z.1 ∈ Ioo 0 T}
/-- The cylinder `(0,T) × ℝ²` is an open subset of space-time. -/
lemma cylinder_open (T : ℝ) : IsOpen (cylinder T) := isOpen_Ioo.preimage continuous_fst
/-- The function on space-time defined by a family `u : Row T E`, given `0 < T`: at `(t, p)`
it is `u t' p`, where `t'` is `t` clamped to `[0,T]` (`clampTime`). On the cylinder it is simply
`(t, p) ↦ u t p`; for `t ≤ 0` it is `u 0 p` and for `t ≥ T` it is `u T p`. -/
def realTime (ht : 0<T) (u : Row T E) (z : ST) := u (clampTime ht z.1) z.2
/-- The spatial directional derivative of a family, time by time:
`directional x u t p = D(u t)(p) x`, the derivative of the slice `u t` at `p` in direction `x`. -/
def directional (x : Plane) (u : Row T E) : Row T E := fun t => column x (u t)
/-- `level ht n u` says that the space-time function `realTime ht u`, i.e. `(t, p) ↦ u t p`, is
jointly `C^n` on the open cylinder `(0,T) × ℝ²`. -/
def level (ht : 0<T) (n : ℕ) (u : Row T E) :=
  ContDiffOn ℝ n (realTime ht u) (cylinder T)

/-- `Order ht n k u`: joint `C^n` regularity on the open cylinder of all spatial derivatives of
order at most `k` of the family `u : Row T E`, together with smoothness of every time slice
(including the slices at the endpoints `t = 0` and `t = T` of the closed interval). -/
structure Order (ht : 0<T) (n k : ℕ) (u : Row T E) : Prop where
  /-- Every time slice `u t : ℝ² → E`, for `t` in the closed interval `[0,T]`, is `C^∞`. -/
  space : ∀ t, ContDiff ℝ ∞ (u t)
  /-- For every list `l` of at most `k` directions in the plane, the iterated spatial
  directional derivative `(t, p) ↦ Converge.jet l (u t) p` is jointly `C^n` on the open
  cylinder. -/
  joint : ∀ l : List Plane, l.length ≤ k → level ht n (fun t => Converge.jet l (u t))

/-- `Regular ht n u`: every time slice of `u` is `C^∞`, and every iterated spatial directional
derivative of `u`, of any order, is jointly `C^n` in `(t, p)` on the open cylinder
`(0,T) × ℝ²`; that is, `Order ht n k u` holds for all `k`. -/
def Regular (ht : 0<T) (n : ℕ) (u : Row T E) := ∀ k, Order ht n k u
variable {u w : Row T E} {v : Row T F}

namespace Order
/-- Under `Order ht n k u` the family `u` itself (no spatial derivative) is jointly `C^n` on the
cylinder. -/
lemma val (h : Order ht n k u) : level ht n u := h.joint [] (Nat.zero_le _)
/-- Order `k = 0`: if every time slice of `u` is `C^∞` and `u` is jointly `C^n` on the cylinder
then `Order ht n 0 u`. -/
lemma zero (s : ∀ t, ContDiff ℝ ∞ (u t)) (p : level ht n u) : Order ht n 0 u := by
  refine ⟨s,?_⟩
  rintro (_|⟨x,l⟩) q
  · exact p
  simp at q

/-- Lowering the spatial order: `Order ht n (k+1) u` implies `Order ht n k u`. -/
lemma lower (h : Order ht n (k+1) u) : Order ht n k u :=
  ⟨h.space,fun l e => h.joint l (e.trans (Nat.le_succ _))⟩

/-- A spatial derivative costs one spatial order: if `Order ht n (k+1) u` then, for every
direction `x`, the family of directional derivatives `directional x u` satisfies
`Order ht n k`. -/
lemma col (h : Order ht n (k+1) u) (x : Plane) : Order ht n k (directional x u) := by
  refine ⟨fun t => column_smooth (h.space t) x,fun l e => ?_⟩
  have q := h.joint (l++[x]) (by simpa using e)
  simp only [Converge.jet_snoc] at q
  exact q

/-- Converse of `Order.col`: if every time slice of `u` is `C^∞`, `u` is jointly `C^n` on the
cylinder, and `directional x u` satisfies `Order ht n k` for every direction `x`, then
`Order ht n (k+1) u`. -/
lemma succ (s : ∀ t, ContDiff ℝ ∞ (u t)) (p : level ht n u)
    (q : ∀ x, Order ht n k (directional x u)) : Order ht n (k+1) u := by
  refine ⟨s,?_⟩
  intro l e
  induction l using List.reverseRecOn with
  | nil => exact p
  | append_singleton l x _ =>
    simp only [Converge.jet_snoc]
    exact (q x).joint l (by simpa using e)

/-- If `u` and `w` both satisfy `Order ht n k`, so does the pointwise sum
`(t, p) ↦ u t p + w t p`. -/
lemma add (a : Order ht n k u) (b : Order ht n k w) :
    Order ht n k (fun t p => u t p + w t p) := by
  induction k generalizing u w with
  | zero => exact zero (fun t => (a.space t).add (b.space t)) (ContDiffOn.add a.val b.val)
  | succ k ih =>
    apply succ (fun t => (a.space t).add (b.space t)) (ContDiffOn.add a.val b.val)
    intro x
    have e : directional x (fun t p => u t p + w t p) =
        fun t p => directional x u t p + directional x w t p :=
      by
        funext t p
        unfold directional column
        change fderiv ℝ (u t + w t) p x = _
        rw [(((a.space t).differentiable (by simp) p).hasFDerivAt.add
          ((b.space t).differentiable (by simp) p).hasFDerivAt).fderiv]
        rfl
    rw [e]
    exact ih (a.col x) (b.col x)

end Order
end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}
variable {u w : Row T E} {v : Row T F} {L : Row T (Hom E F)}

namespace Order
/-- If `u : Row T E` and `v : Row T F` both satisfy `Order ht n k`, so does the pair
`(t, p) ↦ (u t p, v t p)` with values in `E × F`. -/
lemma pair (a : Order ht n k u) (b : Order ht n k v) :
    Order ht n k (fun t p => (u t p, v t p)) := by
  induction k generalizing u v with
  | zero => exact zero (fun t => (a.space t).prodMk (b.space t)) (ContDiffOn.prodMk a.val b.val)
  | succ k ih =>
    apply succ (fun t => (a.space t).prodMk (b.space t)) (ContDiffOn.prodMk a.val b.val)
    intro x
    have e : directional x (fun t p => (u t p,v t p)) =
        fun t p => (directional x u t p,directional x v t p) := by
      funext t p
      unfold directional column
      rw [(((a.space t).differentiable (by simp) p).hasFDerivAt.prodMk
        ((b.space t).differentiable (by simp) p).hasFDerivAt).fderiv]
      rfl
    rw [e]
    exact ih (a.col x) (b.col x)

/-- Application of an operator-valued family: if `L : Row T (E →L[ℝ] F)` and `u : Row T E` both
satisfy `Order ht n k`, so does `(t, p) ↦ L t p (u t p)`. -/
lemma app (a : Order ht n k L) (b : Order ht n k u) :
    Order ht n k (fun t p => L t p (u t p)) := by
  induction k generalizing L u with
  | zero =>
    exact zero (fun t => (a.space t).clm_apply (b.space t)) (ContDiffOn.clm_apply a.val b.val)
  | succ k ih =>
    apply succ (fun t => (a.space t).clm_apply (b.space t)) (ContDiffOn.clm_apply a.val b.val)
    intro x
    have e : directional x (fun t p => L t p (u t p)) =
        fun t p => L t p (directional x u t p) + directional x L t p (u t p) := by
      funext t p
      unfold directional column
      rw [(((a.space t).differentiable (by simp) p).hasFDerivAt.clm_apply
        ((b.space t).differentiable (by simp) p).hasFDerivAt).fderiv]
      rfl
    rw [e]
    exact (ih a.lower (b.col x)).add (ih (a.col x) b.lower)

/-- Composition with a map smooth along the range: if `Order ht n k u` and `g : E → F` is
`C^∞` at every value `u t p` (`t ∈ [0,T]`, `p ∈ ℝ²`), then `(t, p) ↦ g (u t p)` satisfies
`Order ht n k`. -/
lemma compAt {g : E → F} (a : Order ht n k u)
    (b : ∀ t p, ContDiffAt ℝ ∞ g (u t p)) :
    Order ht n k (fun t p => g (u t p)) := by
  induction k generalizing F with
  | zero =>
    apply zero
    · exact fun t => contDiff_iff_contDiffAt.mpr fun p =>
        (b t p).comp p (a.space t).contDiffAt
    exact fun z m => ((b _ _).of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp_contDiffWithinAt
      z (a.val z m)
  | succ k ih =>
    apply succ
    · exact fun t => contDiff_iff_contDiffAt.mpr fun p =>
        (b t p).comp p (a.space t).contDiffAt
    · exact fun z m => ((b _ _).of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).comp_contDiffWithinAt
        z (a.val z m)
    intro x
    have e : directional x (fun t p => g (u t p)) =
        fun t p => fderiv ℝ g (u t p) (directional x u t p) := by
      funext t p
      unfold directional column
      change fderiv ℝ (g ∘ u t) p x = _
      rw [(((b t p).differentiableAt (by simp)).hasFDerivAt.comp p
        ((a.space t).differentiable (by simp) p).hasFDerivAt).fderiv]
      rfl
    rw [e]
    exact (ih (g:=fderiv ℝ g) a.lower
      (fun t p => (b t p).fderiv_right (by simp))).app (a.col x)

end Order

namespace Regular
/-- Every time slice `u t`, `t ∈ [0,T]`, of a `Regular` family is `C^∞` on the plane. -/
lemma space (a : Regular ht n u) (t : Time T) : ContDiff ℝ ∞ (u t) := (a 0).space t
/-- A `Regular ht n` family is jointly `C^n` on the open cylinder: `realTime ht u` is `C^n` on
`(0,T) × ℝ²`. -/
lemma joint (a : Regular ht n u) : ContDiffOn ℝ n (realTime ht u) (cylinder T) :=
  (a 0).val
/-- `Regular ht n` is preserved by spatial directional derivatives: if `u` is `Regular ht n`
then so is `directional x u` for every direction `x`. -/
lemma col (a : Regular ht n u) (x : Plane) : Regular ht n (directional x u) :=
  fun _ => (a _).col x
/-- If `u : Row T E` and `v : Row T F` are `Regular ht n`, so is the pair
`(t, p) ↦ (u t p, v t p)`. -/
lemma pair (a : Regular ht n u) (b : Regular ht n v) :
    Regular ht n (fun t p => (u t p,v t p)) := fun k => (a k).pair (b k)
/-- If `u` is `Regular ht n` and `g : E → F` is `C^∞` at every value `u t p`, then
`(t, p) ↦ g (u t p)` is `Regular ht n`. -/
lemma compAt {g : E → F} (a : Regular ht n u) (b : ∀ t p, ContDiffAt ℝ ∞ g (u t p)) :
    Regular ht n (fun t p => g (u t p)) := fun k => (a k).compAt b
/-- If `u` is `Regular ht n` and `g : E → F` is `C^∞`, then `(t, p) ↦ g (u t p)` is
`Regular ht n`. -/
lemma comp {g : E → F} (a : Regular ht n u) (b : ContDiff ℝ ∞ g) :
    Regular ht n (fun t p => g (u t p)) := a.compAt (fun _ _ => b.contDiffAt)
/-- If `u` is `Regular ht n` and `g : E →L[ℝ] F` is a continuous linear map, then
`(t, p) ↦ g (u t p)` is `Regular ht n`. -/
lemma map (a : Regular ht n u) (g : Hom E F) : Regular ht n (fun t p => g (u t p)) :=
  a.comp g.contDiff
/-- `Regular ht n` transfers along pointwise equality: if `u` is `Regular ht n` and
`u t p = w t p` for all `t ∈ [0,T]` and `p`, then `w` is `Regular ht n`. -/
lemma congr (a : Regular ht n u) (e : ∀ t p, u t p = w t p) : Regular ht n w :=
  (funext fun t => funext (e t) : u=w) ▸ a
/-- The first component of a `Regular ht n` family with values in `E × F` is `Regular ht n`. -/
lemma fst {x : Row T (E × F)} (a : Regular ht n x) :
    Regular ht n (fun t p => (x t p).1) := a.comp contDiff_fst
/-- The second component of a `Regular ht n` family with values in `E × F` is
`Regular ht n`. -/
lemma snd {x : Row T (E × F)} (a : Regular ht n x) :
    Regular ht n (fun t p => (x t p).2) := a.comp contDiff_snd
end Regular
end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}
variable {u v : Plane → Path T E}

/-- The time-indexed family of a path-valued map `u : ℝ² → C([0,T], E)`, obtained by exchanging
the arguments: `row u t p = u p t`. -/
def row (u : Plane → Path T E) : Row T E := fun t p => u p t

/-- If `u : ℝ² → C([0,T], E)` is `C^∞` (for the sup norm on paths), then every time slice
`p ↦ u p t`, `t ∈ [0,T]`, is `C^∞`. -/
lemma row_space (h : ContDiff ℝ ∞ u) (t : Time T) :
    ContDiff ℝ ∞ (row u t) :=
  (timeEval t).contDiff.comp h

/-- For `C^∞` `u : ℝ² → C([0,T], E)`, iterated spatial directional derivatives commute with
evaluation in time: the `jet l` of each slice of `row u` is the slice of `row (jet l u)`. -/
lemma row_jet (h : ContDiff ℝ ∞ u) (l : List Plane) :
    (fun t => Converge.jet l (row u t)) = row (Converge.jet l u) :=
  funext fun t => Converge.jet_map h (timeEval t) l

/-- For `C^∞` `u : ℝ² → C([0,T], E)` and a direction `x`, the directional derivative of the
family `row u` is the family of the path-valued derivative: `directional x (row u) =
row (column x u)`. -/
lemma row_col (h : ContDiff ℝ ∞ u) (x : Plane) :
    directional x (row u) = row (column x u) := row_jet h [x]

/-- Base case of the regularity induction: for `0 < T` and `C^∞` `u : ℝ² → C([0,T], E)`, the
family `row u` is `Regular ht 0`, i.e. all its spatial derivatives are jointly continuous on
the open cylinder. -/
lemma row_zero (ht : 0<T) (h : ContDiff ℝ ∞ u) : Regular ht 0 (row u) := by
  refine fun _ => ⟨row_space h,fun l _ => ?_⟩
  rw [row_jet h]
  unfold level
  rw [Nat.cast_zero,contDiffOn_zero]
  exact (((Converge.jet_smooth h l).continuous.comp continuous_snd).eval
    (continuous_projIcc.comp continuous_fst)).continuousOn

/-- A time-independent family is regular to every order: if `u : ℝ² → C([0,T], E)` is `C^∞`
and `u p t = u p 0` for all `p` and `t ∈ [0,T]`, then `row u` is `Regular ht n` for every
`n`. -/
lemma row_constant (ht : 0<T) (n : ℕ) (h : ContDiff ℝ ∞ u)
    (c : ∀ p t, u p t = u p (start ht)) : Regular ht n (row u) := by
  refine fun _ => ⟨row_space h,fun l _ => ?_⟩
  have e : row u = fun _ => row u (start ht) := funext fun t => funext fun p => c p t
  rw [e]
  exact (((Converge.jet_smooth (row_space h (start ht)) l).comp
    (contDiff_snd (E:=ℝ))).of_le (by simp)).contDiffOn

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- Lipschitz bound in time from a rate: if the path `y` is the time derivative of the path
`x` in the integrated sense `Rate ht x y`, then `‖x s - x t‖ ≤ ‖y‖ * |s - t|` for all
`s, t ∈ [0,T]`, where `‖y‖` is the sup norm of `y`. -/
lemma diff_bound {x y : Path T E} (h : Rate ht x y) (s t : Time T) :
    ‖x s-x t‖ ≤ ‖y‖*|s.val-t.val| := by
  have g : x s-x t = ∫ r in t.val..s.val, Endpoint.extend ht y r := by
    have b : (Endpoint.anti ht y t + ∫ r in t.val..s.val, Endpoint.extend ht y r) =
        Endpoint.anti ht y s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((extend_c ht y).intervalIntegrable _ _) ((extend_c ht y).intervalIntegrable _ _)
    rw [←h t,←h s] at b
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_left_inj (a:=x (start ht)),←b]; abel)
  rw [g]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => y.norm_coe_le_norm _

/-- Pointwise time derivative in the interior: for paths `x, y` in a real Banach space with
`Rate ht x y` and `s ∈ (0,T)`, the extension `Endpoint.extend ht x` of `x` to `ℝ` (constant
outside `[0,T]`) has derivative `Endpoint.extend ht y s`, i.e. `y s`, at `s`. -/
lemma time_derivative {x y : Path T E} (h : Rate ht x y) {s : ℝ} (t : s∈Ioo 0 T) :
    HasDerivAt (Endpoint.extend ht x) (Endpoint.extend ht y s) s := by
  let z : Time T := ⟨s,t.1.le,t.2.le⟩
  rw [Endpoint.extend_eq ht y s z.property]
  apply (contPath_d x y ht z).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds t] with r a
  rw [Endpoint.extend_eq _ _ _ (Ioo_subset_Icc_self a)]
  exact (h.eq ⟨r,Ioo_subset_Icc_self a⟩).symm

/-- The mixed second difference of `u : ℝ² → C([0,T], E)` between the space-time points
`z = (s, p)` and `w = (t, q)`, with times clamped to `[0,T]`:
`crossed ht u z w = (u q t - u p t) - (u q s - u p s)`. It is the remainder left after
subtracting from `u q t - u p s` the pure time increment at `p` and the pure space increment
at time `s`. -/
def crossed (ht : 0<T) (u : Plane → Path T E) (z w : ST) :=
  (u w.2 - u z.2) (clampTime ht w.1) - (u w.2 - u z.2) (clampTime ht z.1)

/-- The mixed second difference is of second order: if `v p` is the rate of `u p` for every
`p` (`Rate`, values in a real Banach space), `v : ℝ² → C([0,T], E)` is continuous, and `z` lies
in the open cylinder, then `w ↦ crossed ht u z w` has Fréchet derivative `0` at `w = z`. -/
lemma crossed_zero (h : ∀ p, Rate ht (u p) (v p)) (b : Continuous v)
    {z : ST} (p : z ∈ cylinder T) :
    HasFDerivAt (crossed ht u z) (0 : Hom ST E) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε e
  have i : Tendsto (fun a : ST => z+a) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x:=z)).add (tendsto_id (α:=ST) (x:=𝓝 0))
  have k : Tendsto (fun a : ST => v (z+a).2-v z.2) (𝓝 0) (𝓝 0) := by
    simpa using ((b.tendsto _).comp i.snd_nhds).sub_const (v z.2)
  filter_upwards [i.eventually ((cylinder_open T).mem_nhds p),
    k.norm.eventually (gt_mem_nhds (show ‖(0:Path T E)‖ < ε by simpa using e))] with a l j
  have q := diff_bound ((h (z+a).2).sub (h z.2))
    (clampTime ht (z+a).1) (clampTime ht z.1)
  have w : |(clampTime ht (z+a).1).val - (clampTime ht z.1).val| ≤ ‖a‖ := by
    rw [show (clampTime ht (z+a).1).val = (z+a).1 from
      congrArg Subtype.val (clamp_eq ht ⟨_,Ioo_subset_Icc_self l⟩),
      show (clampTime ht z.1).val = z.1 from
        congrArg Subtype.val (clamp_eq ht ⟨_,Ioo_subset_Icc_self p⟩),Prod.fst_add,
      add_sub_cancel_left]
    exact le_max_left _ _
  have c : crossed ht u z z = 0 := sub_self _
  rw [c,sub_zero,zero_apply,sub_zero]
  exact q.trans (mul_le_mul j.le w (abs_nonneg _) e.le)

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}
variable {u v : Plane → Path T E}

/-- The time coordinate `(t, p) ↦ t`, as a continuous linear functional on space-time. -/
def dt : Hom ST ℝ := ContinuousLinearMap.fst ℝ _ _
/-- The spatial projection `(t, p) ↦ p`, as a continuous linear map from space-time to the
plane. -/
def ds : Hom ST Plane := ContinuousLinearMap.snd ℝ _ _
/-- The first spatial coordinate `(t, (x, y)) ↦ x`, as a continuous linear functional on
space-time. -/
def first : Hom ST ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ds
/-- The second spatial coordinate `(t, (x, y)) ↦ y`, as a continuous linear functional on
space-time. -/
def second : Hom ST ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ds

/-- The continuous linear map from space-time to `E` with partial derivatives `a` in time and
`b`, `c` in the two spatial coordinates: `total a b c (τ, (ξ, η)) = τ • a + (ξ • b + η • c)`. -/
def total (a b c : E) : Hom ST E :=
  dt.smulRight a + (first.smulRight b + second.smulRight c)

/-- Evaluation formula for `total`: `total a b c z = z.1 • a + (z.2.1 • b + z.2.2 • c)`. -/
lemma total_val (a b c : E) (z : ST) :
    total a b c z = z.1 • a + (z.2.1 • b + z.2.2 • c) := rfl

/-- A continuous linear map `L : ℝ² → E` is determined by its values on the coordinate vectors
`ex = (1,0)`, `ey = (0,1)`: `L z = z.1 • L ex + z.2 • L ey`. -/
lemma split (L : Hom Plane E) (z : Plane) : L z = z.1 • L ex + z.2 • L ey := by
  rw [← map_smul,←map_smul,←map_add,show z.1 • ex + z.2 • ey = z by simp [ex,ey]]

variable [CompleteSpace E]

/-- The space-time derivative of a family with a rate. Let `E` be a real Banach space, let
`u, v : ℝ² → C([0,T], E)` be `C^∞`, and suppose `v p` is the time derivative of `u p` in the
integrated sense `Rate` for every `p`. Then at every point `z = (t, p)` of the open cylinder
the function `(t, p) ↦ u p t` is Fréchet differentiable, with derivative
`total (v p t) (∂ₓu p t) (∂ᵧu p t)`: time derivative `v`, spatial derivatives those of `u`. -/
lemma derivative (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v) (h : ∀ p, Rate ht (u p) (v p))
    {z : ST} (p : z ∈ cylinder T) :
    HasFDerivAt (realTime ht (row u))
      (total (realTime ht (row v) z) (realTime ht (row (column ex u)) z)
        (realTime ht (row (column ey u)) z)) z := by
  have x := (time_derivative (h z.2) p).hasFDerivAt.comp z dt.hasFDerivAt
  have y := ((timeEval (clampTime ht z.1)).hasFDerivAt.comp z.2
    (a.differentiable (by simp) z.2).hasFDerivAt).comp z ds.hasFDerivAt
  have e := ((x.add (y.sub_const (u z.2 (clampTime ht z.1)))).add
    (crossed_zero h b.continuous p))
  convert! e using 1
  · funext w
    change u w.2 (clampTime ht w.1) = u z.2 (clampTime ht w.1) +
      (u w.2 (clampTime ht z.1) - u z.2 (clampTime ht z.1)) + crossed ht u z w
    simp only [crossed,_root_.sub_apply]
    abel
  apply ContinuousLinearMap.ext
  intro w
  rw [total_val,add_zero]
  change w.1 • _ + _ = w.1 • _ + fderiv ℝ u z.2 w.2 (clampTime ht z.1)
  rw [split (fderiv ℝ u z.2) w.2]
  rfl

/-- One step of the induction for a single family. Under the hypotheses of `derivative` (`E`
Banach, `u, v` smooth, `v p` the rate of `u p`), if the two first spatial derivatives
`∂ₓu`, `∂ᵧu` and the rate `v` are jointly `C^n` on the open cylinder, then `u` is jointly
`C^(n+1)` there. -/
lemma regularity_step (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v)
    (h : ∀ p, Rate ht (u p) (v p))
    (x : level ht n (row (column ex u))) (y : level ht n (row (column ey u)))
    (w : level ht n (row v)) : level ht (n+1) (row u) := by
  unfold level
  rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (cylinder_open _)]
  refine ⟨fun _ p => (derivative a b h p).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have e : ContDiffOn ℝ n (fun z => total (realTime ht (row v) z)
      (realTime ht (row (column ex u)) z) (realTime ht (row (column ey u)) z))
      (cylinder T) := by
    unfold total
    exact (contDiffOn_const.smulRight w).add
      ((contDiffOn_const.smulRight x).add (contDiffOn_const.smulRight y))
  exact e.congr (fun _ p => (derivative a b h p).fderiv)

/-- Rates pass to all spatial derivatives: if `u, v : ℝ² → C([0,T], E)` are `C^∞` (`E` Banach)
and `v p` is the rate of `u p` for every `p`, then for every list `l` of directions
`jet l v p` is the rate of `jet l u p` for every `p`. -/
lemma jet_rate (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v)
    (h : ∀ p, Rate ht (u p) (v p)) (l : List Plane) :
    ∀ p, Rate ht (Converge.jet l u p) (Converge.jet l v p) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact Rate.col (Converge.jet_smooth a l) (Converge.jet_smooth b l) ih x

/-- Gain of one joint derivative. Let `E` be a real Banach space and `u, v : Plane → Path T E`
be smooth, with `v p` the time derivative of `u p` in the integrated sense `Rate` for every
`p`. If the families `row u` and `row v` are both `Regular` of order `n` (all their spatial
derivatives are jointly `C^n` on the open cylinder), then `row u` is `Regular` of order `n+1`.
This is the inductive step of the time-regularity induction (`Fits.step` in `Mass.lean`). -/
theorem gain (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v) (h : ∀ p, Rate ht (u p) (v p))
    (i : Regular ht n (row u)) (j : Regular ht n (row v)) :
    Regular ht (n+1) (row u) := by
  have c (l : List Plane) : level ht n (row (Converge.jet l u)) := by
    rw [←row_jet a]
    exact (i _).joint l le_rfl
  refine fun k => ⟨row_space a,fun l e => ?_⟩
  rw [row_jet a]
  apply regularity_step (Converge.jet_smooth a l) (Converge.jet_smooth b l)
    (jet_rate a b h l) (c (ex::l)) (c (ey::l))
  rw [←row_jet b]
  exact (j _).joint l le_rfl

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}
variable {u w : Row T E} {v : Row T F} {L : Row T (Hom E F)}

/-- The continuous linear map `ℝ² → E` with prescribed values on the coordinate vectors:
`combine (b, c) (ξ, η) = ξ • b + η • c`, so its columns at `ex`, `ey` are `b`, `c`. -/
def combine (p : E × E) : Hom Plane E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p.1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight p.2

/-- The map `(b, c) ↦ combine (b, c)` from `E × E` to continuous linear maps `ℝ² → E` is
`C^∞` (it is linear and continuous). -/
lemma combine_smooth : ContDiff ℝ ∞ (combine (E:=E)) :=
  (contDiff_const.smulRight contDiff_fst).add (contDiff_const.smulRight contDiff_snd)

/-- A continuous linear map `M : ℝ² → E` is recovered from its columns:
`combine (M ex, M ey) = M`. -/
lemma combine_eq (M : Hom Plane E) : combine (M ex,M ey) = M :=
  ContinuousLinearMap.ext fun z => (split M z).symm

/-- `Regular ht n` is preserved by the full spatial derivative: if `u` is `Regular ht n` then
so is `(t, p) ↦ D(u t)(p)`, with values in the continuous linear maps `ℝ² → E` (written
`Fiber.diff Converge.idP (u t) p`). -/
lemma Regular.diff (a : Regular ht n u) :
    Regular ht n (fun t p => Fiber.diff Converge.idP (u t) p) := by
  apply (((a.col ex).pair (a.col ey)).comp combine_smooth).congr
  intro t p
  exact combine_eq _

/-- Strong continuity of translations on `L²(ℝ²)`: for a fixed `x ∈ L²(ℝ²)`, the map
`a ↦ shift a x = x(· + a)` from the plane to `L²(ℝ²)` is continuous. -/
lemma shift_c (x : H) : Continuous (fun a => shift a x) := by
  let g : Plane → C(Plane,Plane) := fun z => ⟨fun x => x+z,continuous_id.add continuous_const⟩
  have c : Continuous g := by
    exact (ContinuousMap.curry (⟨_,continuous_snd.add continuous_fst⟩ :
      C(Plane × Plane, Plane))).continuous
  exact (continuous_const (y:=x)).compMeasurePreservingLp c
    (fun z => measurePreserving_add_right volume z) (by norm_num)

/-- For a fixed 2-jet `x ∈ H × Hess` (a value in `L²(ℝ²)` and an `L²`-valued bilinear form),
the translated jet `a ↦ carry a x` depends continuously on `a ∈ ℝ²`. -/
lemma carry_c (x : H × Hess) : Continuous (fun a => carry a x) :=
  (shift_c x.1).prodMk (plane_continuous _ fun v =>
    plane_continuous _ fun w => shift_c (x.2 v w))

/-- The space of spatial 2-jets `L²(ℝ²) × (ℝ² →L[ℝ] ℝ² →L[ℝ] L²(ℝ²))`, i.e. `H × Hess` with
the `Hess` factor unfolded, under the sup norm of the product. -/
abbrev PairH := H × Hom Plane (Hom Plane H)

/-- Translation does not increase the norm of a 2-jet: `‖carry a x‖ ≤ ‖x‖` for all `a ∈ ℝ²`
and `x ∈ PairH`. -/
lemma carry_bound (a : Plane) (x : PairH) : ‖carry a x‖ ≤ ‖x‖ := by
  refine max_le ?_ ?_
  · change ‖shift a x.1‖ ≤ max ‖x.1‖ ‖x.2‖
    rw [shift_norm]
    exact le_max_left _ _
  apply le_trans _ (le_max_right ‖x.1‖ ‖x.2‖)
  apply opNorm_le_bound _ (norm_nonneg x.2)
  exact fun w => (onJet_norm a _).trans (x.2.le_opNorm w)

/-- The point-value functional `evaluate` (of operator norm at most `2`), regarded as a
continuous linear functional on `PairH`. -/
def readPoint : Hom PairH ℝ := evaluate

/-- Assembles a family of functionals into a map to bounded continuous functions. Given
continuous linear functionals `L a` on `E` indexed by `a ∈ ℝ²` such that `a ↦ L a x` is
continuous and `|L a x| ≤ 2 ‖x‖` for all `x` and `a`, `liftPoint L` is the continuous linear map
`E → Coeff` sending `x` to the bounded continuous function `a ↦ L a x`; it is built with the
norm bound `2`. -/
def liftPoint (L : Plane → Hom E ℝ)
    (h : ∀ x : E, Continuous (fun a => L a x))
    (b : ∀ x : E, ∀ a, ‖L a x‖ ≤ 2*‖x‖) : Hom E Coeff :=
  let A : E →ₗ[ℝ] Coeff :=
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup
          (fun a => L a x) (h x) (2*‖x‖) (b x)
      map_add' := fun x y => BoundedContinuousFunction.ext fun a => map_add (L a) x y
      map_smul' := fun r x => BoundedContinuousFunction.ext fun a => map_smul (L a) r x }
  A.mkContinuous 2 fun x => (BoundedContinuousFunction.norm_le (by positivity)).mpr (b x)

/-- Translation of 2-jets by `a ∈ ℝ²` as a continuous linear map on `PairH`: the value is
translated by `shift a` and the Hessian is postcomposed with `onJet a`. Its underlying function
is `carry a`. -/
def translateOp (a : Plane) : Hom PairH PairH :=
  (shift a).prodMap ((compL ℝ Plane (Hom Plane H) (Hom Plane H)) (onJet a))

/-- The point value at `a`: the functional `x ↦ readPoint (translateOp a x)` on `PairH`, i.e.
`evaluate` applied to the 2-jet translated by `a`. -/
def readOp (a : Plane) : Hom PairH ℝ := readPoint.comp (translateOp a)

/-- The continuous linear map `PairH → Coeff` sending a 2-jet `x` to the bounded continuous
function `a ↦ evaluate (carry a x)` on the plane, of all point values of its translates. By
`lift_sup` it recovers the bounded continuous profile of a depicted field from the 2-jet of its
`L²` orbit. -/
def collect : Hom PairH Coeff :=
  liftPoint readOp (fun x => readPoint.continuous.comp (carry_c x)) (fun x a =>
    (evaluate.le_of_opNorm_le evaluate_norm _).trans
      (mul_le_mul_of_nonneg_left (carry_bound a x) (by norm_num)))

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} {ht : 0<T} {n k : ℕ}
variable {u v : Plane → Path T E}

open Converge
variable {v' : Converge.View T} {f : Scalar T}

/-- The `L²` component of a view: `square v p` is the path `t ↦ (v p).1 t` in `L²(ℝ²)`. -/
def square (v : Converge.View T) : Plane → Path T H := ⇑toH ∘ v
/-- The bounded continuous component of a view: `sup v p` is the path `t ↦ (v p).2 t` in
`Coeff`, the bounded continuous functions on the plane with the sup norm. -/
def sup (v : Converge.View T) : Plane → Path T Coeff := ⇑toC ∘ v

/-- If the smooth view `v'` depicts the scalar field `f` (`Depicts`: both components of `v' p`
at time `t` represent `x ↦ f (p + x) t`), then for all `p` and `t ∈ [0,T]` the bounded
continuous component is the image under `collect` of the spatial 2-jet of the `L²` component
at time `t`: `collect (slice idP (row (square v') t) p) = sup v' p t`. -/
lemma lift_sup (h : Depicts v' f) (e : ContDiff ℝ ∞ v') (p : Plane) (t : Time T) :
    collect (slice idP (row (square v') t) p) = sup v' p t := by
  have a : ContDiff ℝ ∞ (square v') := toH.contDiff.comp e
  have w := h.square.eq_lift a (h.smooth e).continuous
  apply BoundedContinuousFunction.ext
  intro x
  change evaluate (carry x (slice idP (row (square v') t) p)) = toC (v' p) t x
  have i := (h.square.covariant t).carry (row_space a t) p x
  refine (congrArg evaluate i.symm).trans ?_
  refine Eq.trans ?_ (h.bounded p t x).symm
  rw [w,lift_apply (toH.contDiff.comp e)]
  rfl

/-- Regularity passes from the `L²` component to the bounded continuous one: if the smooth
view `v'` depicts `f` and `row (square v')` is `Regular ht n`, then `row (sup v')` is
`Regular ht n`. -/
lemma Regular.sup (i : Regular ht n (row (square v'))) (h : Depicts v' f)
    (e : ContDiff ℝ ∞ v') : Regular ht n (row (Temporal.sup v')) := by
  apply ((i.pair i.diff.diff).map collect).congr
  intro t p
  exact lift_sup h e p t

/-- Regularity passes from the `L²` component to the scalar field: if the smooth view `v'`
depicts `f` and `row (square v')` is `Regular ht n`, then the family `(t, p) ↦ f p t` is
`Regular ht n`; in particular it is jointly `C^n` on the open cylinder. -/
lemma Regular.scalar (i : Regular ht n (row (square v'))) (h : Depicts v' f)
    (e : ContDiff ℝ ∞ v') : Regular ht n (row f) := by
  apply ((i.sup h e).map (BoundedContinuousFunction.evalCLM ℝ (0:Plane))).congr
  intro t p
  exact congrArg (fun l : Line T => l t) (congrFun h.recover p)

/-- Rates lift from scalar fields to `L²` components: if the views `v`, `w` depict the scalar
fields `a`, `b`, the view `w` is `C^∞`, and `b` is the time derivative of `a` (`Step ht a b`),
then for every `p` the path `square w p` is the rate of `square v p` in `L²(ℝ²)`. -/
lemma square_step {v w : Converge.View T} {a b : Scalar T}
    (e : ContDiff ℝ ∞ w) (i : Depicts v a) (j : Depicts w b) (h : Step ht a b) :
    ∀ p, Rate ht (square v p) (square w p) :=
  i.square.reverse j.square (toH.contDiff.comp e) (j.smooth e).continuous h

/-- If the view `v'` depicts `f` and `f` has zero time derivative (`Step ht f 0`), then the
`L²` component is constant in time: `square v' p t = square v' p 0` for all `p` and
`t ∈ [0,T]`. -/
lemma square_steady (i : Depicts v' f) (h : Step ht f 0) (p : Plane) (t : Time T) :
    square v' p t = square v' p (start ht) := by
  apply Lp.ext
  apply (i.square t p).trans
  apply EventuallyEq.trans _ (i.square (start ht) p).symm
  exact Eventually.of_forall fun z => h.time (p+idP z) t

end Temporal

end
end BoussinesqWholePlane.Fiber
