/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Leray

/-!
# The projected Jacobi inverse for fields over independent parameters

This module turns the abstract Hilbert-space inversion of the Jacobi two-point boundary problem
(`Endpoint.gevrey_jacobi`) into a single inverse acting on scalar, vector and matrix fields.
A *field* is a function `f p t` of a parameter `p` in a real normed space `P` and a time
`t ∈ [0,T]`. A continuous linear map `ι : ℝ² → P` embeds the physical plane, so that through each
`p` passes the plane (fiber) `a ↦ p + ι a`, and a field restricts on each fiber and at each time
to a function on `ℝ²`. For matrix fields `F`, `G = ∂ₜF`, `L = ∂ₜ²F` and `C`, and a forcing vector
field `u`, the problem solved is

`Π (Fᵀ (F x)ₜₜ - Cᵀ F x) = Π u`, with `x` divergence-free and `x = 0` at `t = 0` and `t = T`,

where on every fiber and at every time `Π` is the orthogonal projection of `L²(ℝ²;ℝ²)` onto
`free`, the orthogonal complement of the gradients, and "divergence-free" means lying in `free`.
The equation is solved on each fiber by `gevrey_jacobi`; translating a solution along a fiber
gives a solution on the translated fiber, so by uniqueness of the two-endpoint solve the
solutions on different base points of one plane agree, and they are the fiber restrictions of
continuous fields with the same Gevrey radius in the parameters as the forcing.

## Main definitions

* `Field`, `Vec`, `Mat`: scalar, vector and `2 × 2` matrix fields on `P × [0,T]`.
* `Realizes`, `View`, `Located`, `MatrixView`: the dictionary between fields and the `L²` classes
  or bounded continuous coefficients they restrict to on the fibers.
* `VectorBound`, `Allows`: the Gevrey hypotheses on vector fields (energy norm) and on matrix
  fields (multiplier norm).
* `Ready`: the standing hypotheses on the coefficient fields `F, G, L, C`.
* `Jacobi`: the statement that `(x, y, z)` solves the projected problem with force `u`, with
  `y = ∂ₜx` and `z = ∂ₜy`.
* `factor`: the loss constant `1184 K¹⁴`.

## Main results

* `Ready.model`, `Ready.data`: the coefficient fields define Jacobi data on every fiber, with
  small positive-order Gevrey sums.
* `Ready.solve`: the fiberwise solution with its Gevrey bounds.
* `Ready.inverse`: existence of the solution fields `x, y, z` with energy bound `1184 K¹⁴ A`.
* `Ready.unique`: uniqueness, even when the two solutions have different Gevrey radii.
* `Ready.periods`: the solution inherits every period shared by the coefficients and the force.

Companion: "Solving on each plane and matching the translates" (page 20 of the proof
companion).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

/-- A scalar field on `P × [0,T]`: a function `p ↦ f p` from the parameter space `P` to continuous
real functions of the time `t ∈ [0,T]`, with value `f p t`. -/
abbrev Field (P : Type) (T : ℝ) := P → Line T
/-- A vector field on `P × [0,T]`: a pair `(x.1, x.2)` of scalar fields, the two components of a
plane vector. -/
abbrev Vec (P : Type) (T : ℝ) := Duo (Field P T)
/-- A `2 × 2` matrix field on `P × [0,T]`: a pair of rows, each a pair of scalar fields, so that
`F.i.j` is the entry in row `i` and column `j`. -/
abbrev Mat (P : Type) (T : ℝ) := Quad (Field P T)

/-- `Both m v` says that the predicate `m` holds for both components of the pair `v`. -/
structure Both {R : Type*} (m : R → Prop) (v : Duo R) : Prop where
  /-- The predicate holds for the first component. -/
  x : m v.1
  /-- The predicate holds for the second component. -/
  y : m v.2

/-- `Each m A` says that the predicate `m` holds for all four entries of the `2 × 2` array `A`. -/
abbrev Each {R : Type*} (m : R → Prop) (A : Quad R) := Both (Both m) A

/-- `Coupled m u v` says that the relation `m` holds between corresponding components of the
pairs `u` and `v`. -/
structure Coupled {R S : Type*} (m : R → S → Prop) (u : Duo R) (v : Duo S) : Prop where
  /-- The relation holds between the first components. -/
  x : m u.1 v.1
  /-- The relation holds between the second components. -/
  y : m u.2 v.2

/-- `Step ht x y` says that the scalar field `y` is the time derivative of the scalar field `x`,
in integral form: `x p t - x p 0 = ∫₀ᵗ y p s ds` for every parameter `p` and every `t ∈ [0,T]`
(the relation `Rate` at each `p`). -/
def Step (ht : 0 < T) (x y : Field P T) := ∀ p, Rate ht (x p) (y p)
/-- `Moves ht x y` says that the vector field `y` is the time derivative of the vector field `x`:
the integral relation `Step` holds for each of the two components. -/
abbrev Moves (ht : 0<T) := Coupled (Step (P:=P) ht)
/-- `Evolves ht F G` says that the matrix field `G` is the time derivative of the matrix field `F`:
the integral relation `Step` holds for each of the four entries. -/
abbrev Evolves (ht : 0<T) := Coupled (Moves (P:=P) ht)

/-- The value in `ℝ²` of the vector field `v` at the parameter `p` and time `t`. -/
def spot (v : Vec P T) (p : P) (t : Time T) : Plane := (v.1 p t,v.2 p t)
/-- The real `2 × 2` matrix of values of the matrix field `F` at the parameter `p` and time `t`. -/
def entries (F : Mat P T) (p : P) (t : Time T) : Quad ℝ := (spot F.1 p t,spot F.2 p t)

/-- `Realizes ι x p t v` says that the class `v ∈ L²(ℝ²;ℝ²)` is the restriction of the vector field
`x` at time `t` to the plane through `p`: for almost every `a ∈ ℝ²`, `v a = x (p + ι a) t`
(both components). -/
def Realizes (ι : Hom Plane P) (x : Vec P T) (p : P) (t : Time T) (v : HV) :=
  pos v =ᵐ[volume] fun a => spot x (p+ι a) t

/-- `Located ι S x` says that at every parameter `p` and time `t` the restriction
`a ↦ x (p + ι a) t` of the vector field `x` is realized (`Realizes`) by an element of the
subspace `S` of `L²(ℝ²;ℝ²)`. It is used with `S = free` (divergence-free) and `S = freeᗮ`. -/
def Located (ι : Hom Plane P) (S : Submodule ℝ HV) (x : Vec P T) :=
  ∀ p t, ∃ v ∈ S, Realizes ι x p t v

/-- `View ι x u` says that the family `u p` of continuous paths in `L²(ℝ²;ℝ²)` consists of the
fiber restrictions of the vector field `x`: `u p t` realizes `x` at `(p, t)` for all `p` and
`t`. -/
def View (ι : Hom Plane P) (x : Vec P T) (u : P → Path T HV) :=
  ∀ p t, Realizes ι x p t (u p t)

/-- The Gevrey energy bound on a vector field: both components satisfy `Energy ι r A`, that is,
each is continuous in the parameter and its fiber restrictions form a family of paths in
`L²(ℝ²)` with Gevrey bound `A` at radius `r` in the parameter (`Bound r A`). -/
def VectorBound (ι : Hom Plane P) (r A : ℝ) (x : Vec P T) :=
  Both (Energy ι r A) x

/-- The multiplier hypothesis on a matrix field: each of the four entries `f` satisfies
`Mult ι r A f` (a Gevrey bound `A` at radius `r` for `f` in the sup norm over time, which in
particular gives `|f| ≤ A`, together with bounded continuous fiber restrictions) and
`High r B f` (the Gevrey sum over the parameter derivatives of positive order is at most `B`). -/
def Allows (ι : Hom Plane P) (r A B : ℝ) (F : Mat P T) :=
  Each (fun f => Mult ι r A f ∧ High r B f) F

/-- `MatrixView ι F U` says that `U p t`, a `2 × 2` array of bounded continuous functions on `ℝ²`,
is the restriction of the matrix field `F` at time `t` to the plane through `p`: its value at
every `a ∈ ℝ²` is the matrix `F (p + ι a) t`. -/
def MatrixView (ι : Hom Plane P) (F : Mat P T) (U : P → Path T (Quad Coeff)) :=
  ∀ p t a, val (U p t) a = entries F (p+ι a) t

/-- The fiber restrictions of a matrix field at the base points `p` and `p + ι a` differ by the
translation by `a`: the value of `U (p + ι a) t` at `y` is the value of `U p t` at `y + a`. -/
lemma MatrixView.adjacent {F : Mat P T} {U : P → Path T (Quad Coeff)}
    (h : MatrixView ι F U) (a : Plane) (p : P) (t : Time T) :
    Adjacent a (U p t) (U (p+ι a) t) := by
  intro y
  rw [h,h,map_add,add_comm (ι y),add_assoc]

/-- If `U` is a matrix view of `F`, then the transpose of `U p t` has the values of the transposed
matrix field on the plane through `p` at time `t`. -/
lemma MatrixView.turn {F : Mat P T} {U : P → Path T (Quad Coeff)}
    {p : P} {t : Time T} {a : Plane} (h : MatrixView ι F U) :
    val (Fiber.turn (U p t)) a = entries (Fiber.turn F) (p+ι a) t :=
  congrArg Fiber.turn (h p t a)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
variable {x y : Vec P T} {p : P} {t : Time T} {u v : HV} {S : Submodule ℝ HV}


namespace Realizes

/-- The class realizing a vector field at a given parameter and time is unique in `L²(ℝ²;ℝ²)`. -/
lemma unique (a : Realizes ι x p t u) (b : Realizes ι x p t v) : u = v :=
  pos_ext (a.trans b.symm)

/-- If `u` realizes `x` at `(p, t)`, the first component of `u` is almost everywhere
`z ↦ x.1 (p + ι z) t`. -/
lemma fst (a : Realizes ι x p t u) :
    ⇑u.fst =ᵐ[volume] fun z => x.1 (p+ι z) t := a.fun_comp Prod.fst

/-- If `u` realizes `x` at `(p, t)`, the second component of `u` is almost everywhere
`z ↦ x.2 (p + ι z) t`. -/
lemma snd (a : Realizes ι x p t u) :
    ⇑u.snd =ᵐ[volume] fun z => x.2 (p+ι z) t := a.fun_comp Prod.snd

/-- A class `u ∈ L²(ℝ²;ℝ²)` realizes `x` at `(p, t)` as soon as each of its two components agrees
almost everywhere with the corresponding component `z ↦ x.i (p + ι z) t`. -/
lemma mk (a : ⇑u.fst =ᵐ[volume] fun z => x.1 (p+ι z) t)
    (b : ⇑u.snd =ᵐ[volume] fun z => x.2 (p+ι z) t) : Realizes ι x p t u := by
  filter_upwards [a,b] with z l k
  exact Prod.ext l k

/-- If `u` realizes `x` and `v` realizes `y` at `(p, t)`, then `u + v` realizes `x + y` there. -/
lemma add (a : Realizes ι x p t u) (b : Realizes ι y p t v) :
    Realizes ι (x+y) p t (u+v) :=
  mk ((Lp.coeFn_add u.fst v.fst).trans (a.fst.add b.fst))
    ((Lp.coeFn_add u.snd v.snd).trans (a.snd.add b.snd))

/-- If `u` realizes `x` and `v` realizes `y` at `(p, t)`, then `u - v` realizes `x - y` there. -/
lemma sub (a : Realizes ι x p t u) (b : Realizes ι y p t v) :
    Realizes ι (x-y) p t (u-v) :=
  mk ((Lp.coeFn_sub u.fst v.fst).trans (a.fst.sub b.fst))
    ((Lp.coeFn_sub u.snd v.snd).trans (a.snd.sub b.snd))

/-- If `u` realizes `x` at `(p, t)`, then `r • u` realizes `r • x` there, for every real `r`. -/
lemma smul (a : Realizes ι x p t u) (r : ℝ) : Realizes ι (r • x) p t (r • u) :=
  mk ((Lp.coeFn_smul r u.fst).trans (a.fst.const_smul r))
    ((Lp.coeFn_smul r u.snd).trans (a.snd.const_smul r))

/-- Realization is compatible with multiplication by a matrix field: if `u` realizes `x` at
`(p, t)` and the coefficient array `U` has the values of `F` on the plane through `p` at time
`t`, then the multiplication operator `op U` applied to `u` realizes the pointwise product
`times F x` (matrix field times vector field) at `(p, t)`. -/
lemma op {F : Mat P T} {U : Quad Coeff} (a : Realizes ι x p t u)
    (e : ∀ z, val U z = entries F (p+ι z) t) :
    Realizes ι (times F x) p t (Fiber.op U u) := by
  apply (matrix_eq U u).trans
  filter_upwards [show pos u =ᵐ[volume] _ from a] with z h
  rw [e,h]
  rfl

/-- If `u` realizes `x` at `(p, t)`, then its translate `travel z u = u (· + z)` realizes `x` at
the base point `p + ι z` of the same plane. -/
lemma translate (a : Realizes ι x p t u) (z : Plane) :
    Realizes ι x (p+ι z) t (travel z u) := by
  have s : ∀ᵐ b : Plane ∂volume, pos u (b+z) = spot x (p+ι (b+z)) t :=
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae a
  apply (pos_travel z u).trans
  filter_upwards [s] with b l
  rw [l,map_add,add_comm (ι b),add_assoc]

end Realizes

namespace Located

/-- The zero vector field is located in every subspace `S` of `L²(ℝ²;ℝ²)`. -/
lemma zero (ι : Hom Plane P) (S : Submodule ℝ HV) :
    Located ι S (0 : Vec P T) := fun _ _ =>
  ⟨0,S.zero_mem,Realizes.mk (Lp.coeFn_zero ℝ 2 volume) (Lp.coeFn_zero ℝ 2 volume)⟩

/-- If `x` and `y` are located in the subspace `S`, so is `x + y`. -/
lemma add (a : Located ι S x) (b : Located ι S y) : Located ι S (x+y) := by
  intro p t
  obtain ⟨w,l,k⟩ := a p t
  obtain ⟨z,m,e⟩ := b p t
  exact ⟨_,S.add_mem l m,k.add e⟩

/-- If `x` and `y` are located in the subspace `S`, so is `x - y`. -/
lemma sub (a : Located ι S x) (b : Located ι S y) : Located ι S (x-y) := by
  intro p t
  obtain ⟨w,l,k⟩ := a p t
  obtain ⟨z,m,e⟩ := b p t
  exact ⟨_,S.sub_mem l m,k.sub e⟩

/-- If `x` is located in the subspace `S`, so is `r • x` for every real `r`. -/
lemma smul (a : Located ι S x) (r : ℝ) : Located ι S (r • x) := by
  intro p t
  obtain ⟨w,l,k⟩ := a p t
  exact ⟨_,S.smul_mem _ l,k.smul _⟩

/-- If `x` is located in `S`, then any class realizing `x` at some `(p, t)` belongs to `S`. -/
lemma member (a : Located ι S x) (b : Realizes ι x p t v) : v ∈ S := by
  obtain ⟨w,l,k⟩ := a p t
  rwa [b.unique k]

end Located

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
variable {x y : Vec P T} {p : P} {t : Time T} {u v : HV} {S : Submodule ℝ HV}


variable {f g : P → Path T HV}

/-- Translation covariance of a family `f p` of paths in `L²(ℝ²;ℝ²)`: moving the base point by
`ι z` translates the class, `f (p + ι z) t = travel z (f p t)` for all `z ∈ ℝ²`, `p` and `t`. -/
def Follows (ι : Hom Plane P) (f : P → Path T HV) :=
  ∀ z p t, f (p+ι z) t = travel z (f p t)

/-- The family of paths in `L²(ℝ²)` formed by the first components of `f p t ∈ L²(ℝ²;ℝ²)`. -/
def firstH (f : P → Path T HV) (p : P) := onPath (Time T) left (f p)
/-- The family of paths in `L²(ℝ²)` formed by the second components of `f p t ∈ L²(ℝ²;ℝ²)`. -/
def secondH (f : P → Path T HV) (p : P) := onPath (Time T) right (f p)

/-- The vector field read off from a family `f p` of paths in `L²(ℝ²;ℝ²)`: its components are the
scalar fields `lift ι` of the two component families. When `f` is translation covariant and
has a Gevrey bound, `f` is the family of fiber restrictions of this field (`Follows.output`). -/
def fromField (ι : Hom Plane P) (f : P → Path T HV) : Vec P T :=
  (lift ι (firstH f),lift ι (secondH f))

/-- A vector field `x` with energy bound `A` at radius `r` per component has fiber restrictions
`f p` (paths in `L²(ℝ²;ℝ²)` with `View ι x f`) satisfying the Gevrey bound `Bound r (4 * A) f`
in the parameter. -/
theorem VectorBound.input (b : VectorBound ι r A x) :
    ∃ f : P → Path T HV, View ι x f ∧ Bound r (4*A) f := by
  obtain ⟨a,h,u⟩ := b.x.rep
  obtain ⟨w,k,v⟩ := b.y.rep
  let L : Hom (Path T H × Path T H) (Path T HV) :=
    (show (Path T H × Path T H) →ₗ[ℝ] Path T HV from
    { toFun := fun z => ⟨fun t => vector (z.1 t) (z.2 t),pack.continuous.comp
        (z.1.continuous.prodMk z.2.continuous)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 2 (by
        intro z
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro t
        exact vector_norm (vector (z.1 t) (z.2 t))
          ((z.1.norm_coe_le_norm _).trans (le_max_left _ _))
          ((z.2.norm_coe_le_norm _).trans (le_max_right _ _)))
  have l : ‖L‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro z
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact vector_norm (vector (z.1 t) (z.2 t))
      ((z.1.norm_coe_le_norm _).trans (le_max_left _ _))
      ((z.2.norm_coe_le_norm _).trans (le_max_right _ _))
  refine ⟨_,?_,((h.pair k).map L l).mono (le_of_eq (by ring))⟩
  exact fun p t => Realizes.mk (u t p) (v t p)

/-- The family of fiber restrictions of a vector field is translation covariant. -/
theorem View.follows (e : View ι x f) : Follows ι f :=
  fun z p t => (e _ t).unique ((e p t).translate z)

/-- If `f` is translation covariant, so is the family of its first components (`Covariant`). -/
theorem Follows.first (e : Follows ι f) : Covariant ι (firstH f) := by
  intro t z p
  change (f (p+ι z) t).fst = _
  rw [e];rfl

/-- If `f` is translation covariant, so is the family of its second components (`Covariant`). -/
theorem Follows.second (e : Follows ι f) : Covariant ι (secondH f) := by
  intro t z p
  change (f (p+ι z) t).snd = _
  rw [e];rfl

/-- From fiber data back to a field: if the family `f p` of paths in `L²(ℝ²;ℝ²)` is translation
covariant and satisfies the Gevrey bound `Bound r A f`, then `fromField ι f` is a vector field
whose fiber restrictions are `f`, and it has energy bound `A` at radius `r` per component. -/
theorem Follows.output (e : Follows ι f) (b : Bound r A f) :
    View ι (fromField ι f) f ∧ VectorBound ι r A (fromField ι f) := by
  have i : Bound r A (firstH f) := b.contract _ (onPath_bound _ _ left_norm)
  have j : Bound r A (secondH f) := b.contract _ (onPath_bound _ _ right_norm)
  have a := lift_graph e.first i.smooth
  have d := lift_graph e.second j.smooth
  exact ⟨fun p t => Realizes.mk (a t p) (d t p),
    ⟨(lift_smooth i.smooth _).continuous,_,i,a⟩,
    ⟨(lift_smooth j.smooth _).continuous,_,j,d⟩⟩

/-- Time derivatives pass from fiber data to fields: if `f` and `g` satisfy Gevrey bounds at radius
`r` (with constants `A` and `C`) and `g p` is the time derivative of `f p` for every `p`
(`Rate`), then `fromField ι g` is the time derivative of `fromField ι f` (`Moves`). -/
theorem rates {C : ℝ} (b : Bound r A f) (c : Bound r C g)
    (h : ∀ p, Rate ht (f p) (g p)) : Moves ht (fromField ι f) (fromField ι g) :=
  ⟨Rate.lift ((onPath _ left).contDiff.comp b.smooth)
    ((onPath _ left).contDiff.comp c.smooth) (fun p => (h p).map left) ι,
   Rate.lift ((onPath _ right).contDiff.comp b.smooth)
    ((onPath _ right).contDiff.comp c.smooth) (fun p => (h p).map right) ι⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear map sending a pair of continuous paths `[0,T] → E` to the path of pairs
`t ↦ (z.1 t, z.2 t)`, for the sup norms and the max norm on pairs. -/
def couple (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Hom (Duo (Path T E)) (Path T (Duo E)) :=
  (show (Duo (Path T E)) →ₗ[ℝ] Path T (Duo E) from
    { toFun := fun z => z.1.prodMk z.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (by
        intro z
        rw [one_mul]
        apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        intro t
        exact max_le_max (z.1.norm_coe_le_norm _) (z.2.norm_coe_le_norm _))

/-- The pairing map `couple T E` has operator norm at most `1`. -/
lemma couple_le : ‖couple T E‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise pairing of two families of paths: `joinPaths f g p` is the path
`t ↦ (f p t, g p t)`. -/
def joinPaths (f g : P → Path T E) (p : P) := (f p).prodMk (g p)

/-- If the positive-order Gevrey sums at radius `r` of `f` and `g` are at most `A` and `B`, then
that of the paired family `joinPaths f g` is at most `A + B`. -/
lemma High.join {f g : P → Path T E} (h : High r A f) (k : High r B g) :
    High r (A+B) (joinPaths f g) :=
  (h.pair k).contract _ couple_le

end

/-- A matrix field `F` satisfying `Allows ι r A B F` has a matrix view `U` (its fiber
restrictions, as paths of `2 × 2` arrays of bounded continuous functions on `ℝ²`) whose
positive-order Gevrey sum in the parameter at radius `r` is at most `4 * B`. -/
lemma Allows.input (h : Allows ι r A B F) :
    ∃ U, MatrixView ι F U ∧ High r (4*B) U := by
  obtain ⟨a,e⟩ := h.x.x.1.path
  obtain ⟨b,f⟩ := h.x.y.1.path
  obtain ⟨c,g⟩ := h.y.x.1.path
  obtain ⟨d,l⟩ := h.y.y.1.path
  refine ⟨joinPaths (joinPaths a b) (joinPaths c d),?_,
    (((e.high h.x.x.2).join (f.high h.x.y.2)).join
      ((g.high h.y.x.2).join (l.high h.y.y.2))).mono (le_of_eq (by ring))⟩
  exact fun p t x => Prod.ext (Prod.ext (e p t x) (f p t x)) (Prod.ext (g p t x) (l p t x))

/-- The first component `t ↦ (z t).1` of a continuous path of pairs. -/
def proj1 {E : Type*} [NormedAddCommGroup E] (z : Path T (Duo E)) : Path T E :=
  ⟨fun t => (z t).1,z.continuous.fst⟩

/-- The second component `t ↦ (z t).2` of a continuous path of pairs. -/
def proj2 {E : Type*} [NormedAddCommGroup E] (z : Path T (Duo E)) : Path T E :=
  ⟨fun t => (z t).2,z.continuous.snd⟩

namespace MatrixView

/-- The `(1,1)` entry of a matrix view `U` of `F` records the values of the entry `F.1.1` along
the fibers (`Layer`). -/
lemma xx (h : MatrixView ι F U) : Layer ι (fun p => proj1 (proj1 (U p))) F.1.1 :=
  fun p t a => congrArg (fun z => z.1.1) (h p t a)

/-- The `(1,2)` entry of a matrix view `U` of `F` records the values of the entry `F.1.2` along
the fibers (`Layer`). -/
lemma xy (h : MatrixView ι F U) : Layer ι (fun p => proj2 (proj1 (U p))) F.1.2 :=
  fun p t a => congrArg (fun z => z.1.2) (h p t a)

/-- The `(2,1)` entry of a matrix view `U` of `F` records the values of the entry `F.2.1` along
the fibers (`Layer`). -/
lemma yx (h : MatrixView ι F U) : Layer ι (fun p => proj1 (proj2 (U p))) F.2.1 :=
  fun p t a => congrArg (fun z => z.2.1) (h p t a)

/-- The `(2,2)` entry of a matrix view `U` of `F` records the values of the entry `F.2.2` along
the fibers (`Layer`). -/
lemma yy (h : MatrixView ι F U) : Layer ι (fun p => proj2 (proj2 (U p))) F.2.2 :=
  fun p t a => congrArg (fun z => z.2.2) (h p t a)

/-- Time derivatives pass to matrix views: if `U` and `V` are matrix views of `F` and `G` and `G`
is the time derivative of `F` (`Evolves`), then for every `p` the path `V p` is the time
derivative of the path `U p` in the sup norm of coefficients (`Rate`). -/
lemma rate (h : MatrixView ι F U) (k : MatrixView ι G V) (b : Evolves ht F G) (p : P) :
    Rate ht (U p) (V p) :=
  (Rate.pair (u:=proj1 (U p)) (v:=proj1 (V p))
    (Rate.layer h.xx k.xx b.x.x p) (Rate.layer h.xy k.xy b.x.y p)
      (fun _ => rfl) (fun _ => rfl)).pair
    (Rate.pair (u:=proj2 (U p)) (v:=proj2 (V p))
      (Rate.layer h.yx k.yx b.y.x p) (Rate.layer h.yy k.yy b.y.y p)
      (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (fun _ => rfl)

/-- A `2 × 2` array in a normed group, with the max norm, has norm at most `A` if each of its four
entries has norm at most `A`. This is `norm_prod_le_iff` applied to the outer pair and to each
of its two components. -/
lemma quad_bound {E : Type*} [NormedAddCommGroup E] (v : Quad E)
    (a : ‖v.1.1‖ ≤ A) (b : ‖v.1.2‖ ≤ A) (c : ‖v.2.1‖ ≤ A) (d : ‖v.2.2‖ ≤ A) :
    ‖v‖ ≤ A :=
  max_le (max_le a b) (max_le c d)

/-- If `U` is a matrix view of `F` and the entries of `F` have multiplier bound `A`
(`Allows ι r A B F`), then the coefficient array `U p t` has sup norm at most `A` for all `p`
and `t`. -/
lemma bound (h : MatrixView ι F U) (b : Allows ι r A B F) (p : P) (t : Time T) :
    ‖U p t‖ ≤ A := by
  have m {u : P → Path T Coeff} {f : Field P T} (l : Layer ι u f) (d : Mult ι r A f) :
      ‖u p t‖ ≤ A := by
    exact ((u p).norm_coe_le_norm t).trans ((l.transfer d.sup).value p)
  apply quad_bound
  · have z := m h.xx b.x.x.1
    exact z
  · have z := m h.xy b.x.y.1
    exact z
  · have z := m h.yx b.y.x.1
    exact z
  · have z := m h.yy b.y.y.1
    exact z

/-- If `U` is a matrix view of `F` and the entries of `F` have multiplier bound `K / 4`, then
multiplication by `U p t`, restricted to the divergence-free subspace `free` of `L²(ℝ²;ℝ²)`,
has operator norm at most `K` for all `p` and `t`. -/
lemma restricted (h : MatrixView ι F U) (b : Allows ι r (K/4) B F) (p : P) (t : Time T) :
    ‖restrictSol (U p t)‖ ≤ K :=
  (restrictSol.le_of_opNorm_le restrictSol_norm _).trans
    ((mul_le_mul_of_nonneg_left (h.bound b p t) (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_of_eq (by ring)))

end MatrixView

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}

/-- The standing hypotheses of the Jacobi inversion for fields. `F`, `G`, `L`, `C` are matrix
fields on `P × [0,T]` with `G = ∂ₜF` and `L = ∂ₜG`; one constant `K` controls the time span,
the multiplier bounds and the pointwise lower bound of `F`; `F` and `C` satisfy a pointwise
curvature inequality; `r` is the Gevrey radius in the parameters and `B` bounds the
positive-order Gevrey sums of the entries, which must be small (`6000 K¹⁵ (64 B) ≤ 1`).
These are the hypotheses under which `Ready.inverse`, `Ready.unique` and `Ready.periods`
hold. -/
structure Ready (ι : Hom Plane P) (r K B : ℝ) (F G L C : Mat P T) : Prop where
  /-- The time span is positive. -/
  time : 0 < T
  /-- `1 ≤ K`. -/
  one : 1 ≤ K
  /-- `T ≤ K`. -/
  span : T ≤ K
  /-- `1 ≤ K T`, that is `T⁻¹ ≤ K`. -/
  inv : 1 ≤ K*T
  /-- Smallness of the positive-order Gevrey sums: `6000 K¹⁵ (64 B) ≤ 1`. -/
  small : 6000*K^15*(64*B) ≤ 1
  /-- Each entry of `F` has multiplier bound `K / 4` and positive-order Gevrey sum at most `B`. -/
  f : Allows ι r (K/4) B F
  /-- Each entry of `G` has multiplier bound `K / 4` and positive-order Gevrey sum at most `B`. -/
  g : Allows ι r (K/4) B G
  /-- Each entry of `L` has multiplier bound `K / 4` and positive-order Gevrey sum at most `B`. -/
  l : Allows ι r (K/4) B L
  /-- Each entry of `C` has multiplier bound `K / 4` and positive-order Gevrey sum at most `B`. -/
  c : Allows ι r (K/4) B C
  /-- `G` is the time derivative of `F` (entrywise, in the integral form `Step`). -/
  fg : Evolves time F G
  /-- `L` is the time derivative of `G` (entrywise, in the integral form `Step`). -/
  gl : Evolves time G L
  /-- Pointwise lower bound for `F`: `|v|² ≤ K² |F(p,t) v|²` for all `p`, `t` and `v ∈ ℝ²`. -/
  lower : ∀ p t v, sq v ≤ K^2*sq (times (entries F p t) v)
  /-- Pointwise curvature inequality: `-|F(p,t) v|² ≤ T² (F(p,t) v) · (C(p,t) v)` for all `p`, `t`
  and `v ∈ ℝ²`. -/
  pressure : ∀ p t v, -sq (times (entries F p t) v) ≤
    T^2*pair (times (entries F p t) v) (times (entries C p t) v)

/-- `Models D U V W Z` says that for every parameter `p` the Jacobi data `D p` (from the
divergence-free subspace `Sol = free` to `L²(ℝ²;ℝ²)`) has, at every time `t ∈ [0,T]`,
the coefficients `F, G, H, C` given by multiplication by the coefficient arrays `U p t`,
`V p t`, `W p t`, `Z p t` restricted to `free`. -/
structure Models (D : P → Data Sol HV T K)
    (U V W Z : P → Path T (Quad Coeff)) : Prop where
  /-- The coefficient `F` of `D p` on `[0,T]` is multiplication by `U p t` restricted to `free`. -/
  f : ∀ p (t : Time T), (D p).F t.val = restrictSol (U p t)
  /-- The coefficient `G` of `D p` on `[0,T]` is multiplication by `V p t` restricted to `free`. -/
  g : ∀ p (t : Time T), (D p).G t.val = restrictSol (V p t)
  /-- The coefficient `H` of `D p` on `[0,T]` is multiplication by `W p t` restricted to `free`. -/
  l : ∀ p (t : Time T), (D p).H t.val = restrictSol (W p t)
  /-- The coefficient `C` of `D p` on `[0,T]` is multiplication by `Z p t` restricted to `free`. -/
  c : ∀ p (t : Time T), (D p).C t.val = restrictSol (Z p t)

/-- Under `Ready`, matrix views `U, V, W, Z` of the four coefficient fields `F, G, L, C` define
Jacobi data on every fiber: there is a family `D p : Data Sol HV T K` whose coefficients on
`[0,T]` are the multiplication operators by `U p t`, `V p t`, `W p t`, `Z p t` restricted to
`free`. The norm bounds, the lower bound and the curvature inequality required by `Data` come
from the pointwise hypotheses of `Ready`. `Data` asks for coefficients defined and continuous
for all real times: in the construction `F` and `G` are continued by `contPath` (initial value
plus the primitive of the next coefficient, itself continued by its endpoint values) and `H`,
`C` by their endpoint values; the statement only records the coefficients on `[0,T]`. -/
lemma Ready.model (h : Ready ι r K B F G L C) (a : MatrixView ι F U)
    (b : MatrixView ι G V) (c : MatrixView ι L W) (d : MatrixView ι C Z) :
    ∃ D : P → Data Sol HV T K, Models D U V W Z := by
  let ht := h.time
  have ab := a.rate b h.fg
  have bc := b.rate c h.gl
  have u (p : P) (t : ℝ) (i : t ∈ Icc 0 T) :
      contPath ht (U p) (V p) t = U p ⟨t,i⟩ := (ab p).eq ⟨t,i⟩
  have v (p : P) (t : ℝ) (i : t ∈ Icc 0 T) :
      contPath ht (V p) (W p) t = V p ⟨t,i⟩ := (bc p).eq ⟨t,i⟩
  have w (p : P) (t : ℝ) (i : t ∈ Icc 0 T) :
      Endpoint.extend ht (W p) t = W p ⟨t,i⟩ := Endpoint.extend_eq ht _ t i
  have z (p : P) (t : ℝ) (i : t ∈ Icc 0 T) :
      Endpoint.extend ht (Z p) t = Z p ⟨t,i⟩ := Endpoint.extend_eq ht _ t i
  refine ⟨fun p => {
    F := fun t => restrictSol (contPath ht (U p) (V p) t)
    G := fun t => restrictSol (contPath ht (V p) (W p) t)
    H := fun t => restrictSol (Endpoint.extend ht (W p) t)
    C := fun t => restrictSol (Endpoint.extend ht (Z p) t)
    cF := restrictSol.continuous.comp (contPath_c _ _ _)
    cG := restrictSol.continuous.comp (contPath_c _ _ _)
    cH := restrictSol.continuous.comp (extend_c ht _)
    cC := restrictSol.continuous.comp (extend_c ht _)
    dF := ?_
    dG := ?_
    bF := ?_
    bG := ?_
    bH := ?_
    bC := ?_
    lower := ?_
    curvature := ?_
    time := ht
    one := h.one
    span := h.span
    inv := h.inv },⟨fun p t => congrArg (⇑restrictSol) (u p _ t.property),
      fun p t => congrArg (⇑restrictSol) (v p _ t.property),
      fun p t => congrArg (⇑restrictSol) (w p _ t.property),
      fun p t => congrArg (⇑restrictSol) (z p _ t.property)⟩⟩
  · intro t i
    rw [v p t i]
    exact restrictSol.hasFDerivAt.comp_hasDerivAt _ (contPath_d (U p) (V p) ht ⟨t,i⟩)
  · intro t i
    rw [w p t i]
    exact restrictSol.hasFDerivAt.comp_hasDerivAt _ (contPath_d (V p) (W p) ht ⟨t,i⟩)
  · intro t i
    rw [u p t i]
    exact a.restricted h.f p ⟨t,i⟩
  · intro t i
    rw [v p t i]
    exact b.restricted h.g p ⟨t,i⟩
  · intro t i
    rw [w p t i]
    exact c.restricted h.l p ⟨t,i⟩
  · intro t i
    rw [z p t i]
    exact d.restricted h.c p ⟨t,i⟩
  · intro t i x
    rw [u p t i]
    refine lower_op (U p ⟨t,i⟩) (zero_le_one.trans h.one) ?_ x.val
    intro y q
    rw [a]
    exact h.lower (p+ι y) ⟨t,i⟩ q
  · intro t i x
    rw [u p t i,z p t i]
    refine pressure_op (U p ⟨t,i⟩) (Z p ⟨t,i⟩) T ?_ x.val
    intro y q
    rw [a,d]
    exact h.pressure (p+ι y) ⟨t,i⟩ q

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The four entries of a `2 × 2` array listed as a function on `Fin 4`, in the order
`(1,1), (1,2), (2,1), (2,2)`. -/
def arrange (a : Quad E) : Fin 4 → E := ![a.1.1,a.1.2,a.2.1,a.2.2]

omit [NormedSpace ℝ E] in
/-- Listing the entries of a `2 × 2` array does not increase the norm: `‖arrange a‖ ≤ 1 * ‖a‖`
for the max norms. -/
lemma arrange_bound (a : Quad E) : ‖arrange a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul,pi_norm_le_iff_of_nonempty]
  have x : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
  have y : ‖a.2‖ ≤ ‖a‖ := le_max_right _ _
  intro i
  fin_cases i
  · exact (le_max_left _ _).trans x
  · exact (le_max_right _ _).trans x
  · exact (le_max_left _ _).trans y
  · exact (le_max_right _ _).trans y

/-- The listing `arrange` of the four entries of a `2 × 2` array, as a continuous linear map
from `Quad E` to `Fin 4 → E`. -/
def arrangeL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Hom (Quad E) (Fin 4 → E) :=
  (show Quad E →ₗ[ℝ] Fin 4 → E from
    { toFun := arrange
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro c a; funext i; fin_cases i <;> rfl }).mkContinuous 1 arrange_bound

/-- The linear map `arrangeL E` has operator norm at most `1`. -/
lemma arrange_le : ‖arrangeL E‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one arrange_bound

end

/-- The family of operator paths obtained from a family `A p` of paths of coefficient arrays:
`projected A p` is the path `t ↦` multiplication by `A p t` restricted to `free`. -/
def projected (A : P → Path T (Quad Coeff)) (p : P) := onPath (Time T) restrictSol (A p)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `D` is modelled by `U, V, W, Z`, the coefficient block `(F, G, H, C)` of `D p` on `[0,T]` is
the list of the four operator paths `projected U p`, `projected V p`, `projected W p`,
`projected Z p`. -/
lemma Models.block (h : Models D U V W Z) : (fun p => (D p).block) =
    fun p => arrange ((projected U p,projected V p),(projected W p,projected Z p)) := by
  funext p i
  apply ContinuousMap.ext
  intro t
  fin_cases i
  · exact h.f p t
  · exact h.g p t
  · exact h.l p t
  · exact h.c p t


local instance opPathGroup (T : ℝ) : NormedAddCommGroup (Path T (Hom Sol HV)) :=
  @ContinuousMap.instNormedAddCommGroup (Time T) _ _ (Hom Sol HV) _
local instance opPathSpace (T : ℝ) : NormedSpace ℝ (Path T (Hom Sol HV)) :=
  @ContinuousMap.normedSpace (Time T) (Hom Sol HV) _ _ _ ℝ _ _

/-- If `D` is modelled by `U, V, W, Z` and each of these four families has positive-order Gevrey
sum at most `4 * B` at radius `r`, then the coefficient block `p ↦ (D p).block` has
positive-order Gevrey sum at most `64 * B` at radius `r`. -/
lemma Models.high (h : Models D U V W Z) (a : High r (4*B) U) (b : High r (4*B) V)
    (c : High r (4*B) W) (d : High r (4*B) Z) : High r (64*B) (fun p => (D p).block) := by
  rw [h.block]
  have m {X : P → Path T (Quad Coeff)} (s : High r (4*B) X) :
      High r (4*(4*B)) (projected X) := s.map _ (onPath_bound (Time T) _ restrictSol_norm)
  have v := (((m a).pair (m b)).pair ((m c).pair (m d))).contract _ arrange_le
  exact v.mono (le_of_eq (by ring))

/-- `ModelFor ι F G L C D` says that the Jacobi data `D p` are the fiberwise multiplication
operators of the matrix fields `F, G, L, C`: there are matrix views `U, V, W, Z` of these
four fields by which `D` is modelled (`Models`). -/
structure ModelFor (ι : Hom Plane P) (F G L C : Mat P T) (D : P → Data Sol HV T K) : Prop where
  /-- Matrix views of `F`, `G`, `L`, `C` that model `D`. -/
  view : ∃ U V W Z, MatrixView ι F U ∧ MatrixView ι G V ∧ MatrixView ι L W ∧
    MatrixView ι C Z ∧ Models D U V W Z

/-- Under `Ready` there is a family of Jacobi data `D p : Data Sol HV T K` given on every fiber by
the multiplication operators of `F, G, L, C` (`ModelFor`), whose coefficient block has
positive-order Gevrey sum at most `64 * B` at radius `r` in the parameter. With the field
`small` of `Ready` this is the smallness hypothesis of `gevrey_jacobi`. -/
theorem Ready.data (h : Ready ι r K B F G L C) :
    ∃ D : P → Data Sol HV T K, ModelFor ι F G L C D ∧ High r (64*B) (fun p => (D p).block) := by
  obtain ⟨U,a,u⟩ := h.f.input
  obtain ⟨V,b,v⟩ := h.g.input
  obtain ⟨W,c,w⟩ := h.l.input
  obtain ⟨Z,d,z⟩ := h.c.input
  obtain ⟨D,m⟩ := h.model a b c d
  exact ⟨D,⟨_,_,_,_,a,b,c,d,m⟩,m.high u v w z⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}

/-- `Trace ht a b c` says that the path `a : [0,T] → Sol` has time derivative `b`, that `b` has
time derivative `c` (both in the integral form `Rate`), and that `a` vanishes at both
endpoints `t = 0` and `t = T`: position, velocity and acceleration of a two-point problem. -/
structure Trace (ht : 0 < T) (a b c : Path T Sol) : Prop where
  /-- `b` is the time derivative of `a`. -/
  first : Rate ht a b
  /-- `c` is the time derivative of `b`. -/
  second : Rate ht b c
  /-- `a` vanishes at the initial time `t = 0`. -/
  initial : a (start ht) = 0
  /-- `a` vanishes at the final time `t = T`. -/
  terminal : a (finish ht) = 0

namespace Trace

/-- Applying a continuous linear map `L : Sol → Sol` pointwise in time to position, velocity and
acceleration preserves `Trace`. -/
lemma map (h : Trace ht a b c) (L : Hom Sol Sol) :
    Trace ht (onPath _ L a) (onPath _ L b) (onPath _ L c) where
  first := h.first.map L
  second := h.second.map L
  initial := by rw [onPath_apply,h.initial,map_zero]
  terminal := by rw [onPath_apply,h.terminal,map_zero]

/-- The componentwise difference of two triples satisfying `Trace` satisfies `Trace`. -/
lemma sub (h : Trace ht a b c) (k : Trace ht a' b' c') :
    Trace ht (a-a') (b-b') (c-c') where
  first := h.first.sub k.first
  second := h.second.sub k.second
  initial := by rw [_root_.sub_apply,h.initial,k.initial,sub_self]
  terminal := by rw [_root_.sub_apply,h.terminal,k.terminal,sub_self]

/-- A triple satisfying `Trace` extends to a Dirichlet curve on the real line: the extensions
of `a`, `b` (by their initial value plus the primitive of the next path) and of `c` (by its
endpoint values) satisfy `Endpoint.Curve T`. -/
lemma curve (h : Trace ht a b c) :
    Curve T (contPath ht a b) (contPath ht b c) (Endpoint.extend ht c) where
  cv := contPath_c _ _ _
  cw := contPath_c _ _ _
  cf := extend_c _ _
  dv := by
    intro t i
    rw [show contPath ht b c t = b ⟨t,i⟩ from h.second.eq ⟨t,i⟩]
    exact contPath_d a b ht ⟨t,i⟩
  dw := by
    intro t i
    rw [Endpoint.extend_eq ht c t i]
    exact contPath_d b c ht ⟨t,i⟩
  left := (h.first.eq (start ht)).trans h.initial
  right := (h.first.eq (finish ht)).trans h.terminal

/-- Uniqueness for the two-point Jacobi problem on one fiber: if two triples satisfy `Trace` and
the Jacobi operator `d.value t` of Jacobi data `d : Data Sol HV T K` takes the same value on
both at every `t ∈ [0,T]`, then the two triples coincide. -/
lemma unique (h : Trace ht a b c) (k : Trace ht a' b' c')
    (d : Data Sol HV T K) (e : ∀ t : Time T,
      d.value t.val (a t) (b t) (c t) = d.value t.val (a' t) (b' t) (c' t)) :
    a=a' ∧ b=b' ∧ c=c' := by
  have g := h.sub k
  have s (t : Time T) :
      d.value t.val ((a-a') t) ((b-b') t) ((c-c') t) = 0 := by
    have w := sub_eq_zero.mpr (e t)
    simp only [_root_.sub_apply,Data.value,Data.accel,map_sub] at w ⊢
    rw [show ∀ x y z u v w i j : HV,
      (x-y)+(z-u)+((v-w)+(i-j)) = (x+z+(v+i))-(y+u+(w+j)) from
      fun _ _ _ _ _ _ _ _ => by abel,map_sub,sub_sub_sub_comm]
    exact w
  have j (t : ℝ) (i : t ∈ Icc 0 T) :
      d.value t (contPath ht (a-a') (b-b') t) (contPath ht (b-b') (c-c') t)
        (Endpoint.extend ht (c-c') t) = 0 := by
    have x := g.first.eq ⟨t,i⟩
    have y := g.second.eq ⟨t,i⟩
    change contPath _ _ _ t = _ at x y
    rw [x,y,Endpoint.extend_eq ht _ t i]
    exact s ⟨t,i⟩
  have q (t : Time T) : a t=a' t ∧ b t=b' t ∧ c t=c' t := by
    have l := d.homogeneous g.curve j t.val t.property
    rw [g.first.eq t,g.second.eq t,Endpoint.extend_eq ht _ _ t.property] at l
    exact ⟨sub_eq_zero.mp l.1,sub_eq_zero.mp l.2.1,sub_eq_zero.mp l.2.2⟩
  exact ⟨ContinuousMap.ext fun t => (q t).1,ContinuousMap.ext fun t => (q t).2.1,
    ContinuousMap.ext fun t => (q t).2.2⟩

/-- Every continuous acceleration `c : [0,T] → Sol` is the third member of a triple satisfying
`Trace`: the position `Endpoint.position ht c` (the second primitive of `c` that vanishes at
`t = 0` and `t = T`), its velocity `velocity ht c`, and `c` itself. -/
lemma realize (ht : 0<T) (c : Path T Sol) :
    Trace ht (Endpoint.position ht c) (velocity ht c) c := by
  have q := Endpoint.realize ht c
  refine ⟨rate_of_deriv (z:=Endpoint.pos ht c) (fun _ => rfl) (fun t => q.dv _ t.property),
    rate_of_deriv (z:=vel ht c) (fun _ => rfl) ?_,q.left,q.right⟩
  intro t
  have h := q.dw _ t.property
  rw [Endpoint.extend_eq ht c _ t.property] at h
  exact h

end Trace

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}

/-- The loss constant `P₀(K) = 1184 K¹⁴` of the Jacobi inverse for fields. -/
def factor (K : ℝ) := 1184*K^14

/-- `factor K = 1184 K¹⁴` is nonnegative for every real `K`. -/
lemma factor_nn (K : ℝ) : 0 ≤ factor K := by unfold factor; positivity

/-- `Solves ht D f X Y R` says that on every fiber the paths `X p`, `Y p`, `R p` in the
divergence-free subspace solve the projected Jacobi problem with force `f p`: they form a
`Trace` (velocity `Y`, acceleration `R`, zero endpoint values of `X`), and the Jacobi
operator of `D p` applied to them equals the orthogonal projection of `f p t` onto `free` at
every time. -/
structure Solves (ht : 0<T) (D : P → Data Sol HV T K) (f : P → Path T HV)
    (X Y R : P → Path T Sol) : Prop where
  /-- For every `p`, `(X p, Y p, R p)` are position, velocity and acceleration with `X p`
  vanishing at `t = 0` and `t = T`. -/
  traces : ∀ p, Trace ht (X p) (Y p) (R p)
  /-- For every `p` and `t ∈ [0,T]`, the Jacobi operator of `D p` at `(X p t, Y p t, R p t)` is the
  projection of `f p t` onto `free`. -/
  eq : ∀ p (t : Time T), (D p).value t.val (X p t) (Y p t) (R p t) =
    free.orthogonalProjectionOnto (f p t)

/-- Under `Ready` and `0 ≤ A`, the three constants produced by `gevrey_jacobi` for a force of
size `4 * A` are absorbed by `factor K * A`: `148 K¹² (4A)`, `2 T² · 148 K¹² (4A)` and
`2 T · 148 K¹² (4A)` are all at most `1184 K¹⁴ A` (using `1 ≤ K` and `T ≤ K`). -/
lemma Ready.cost (h : Ready ι r K B F G L C) (a : 0 ≤ A) :
    148*K^12*(4*A) ≤ factor K*A ∧ 2*T^2*(148*K^12*(4*A)) ≤ factor K*A ∧
    2*T*(148*K^12*(4*A)) ≤ factor K*A := by
  have n := zero_le_one.trans h.one
  have v := h.time
  have d := h.span
  have g := h.one
  have sk : 1 ≤ K^2 := one_le_pow₀ g
  have t : T ≤ K^2 := d.trans (by nlinarith)
  have m : 2*K^2*(148*K^12*(4*A)) = factor K*A := by unfold factor;ring
  rw [← m]
  have nn : 0 ≤ 148*K^12*(4*A) := by positivity
  exact ⟨le_mul_of_one_le_left nn (by linarith),
    mul_le_mul_of_nonneg_right (by nlinarith) nn,mul_le_mul_of_nonneg_right (by linarith) nn⟩

attribute [local instance] opPathGroup opPathSpace

/-- The fiberwise solve. Under `Ready`, let `f p` be paths in `L²(ℝ²;ℝ²)` with Gevrey bound
`4 * A` at radius `r` in the parameter. Then there are Jacobi data `D` given by the
multiplication operators of `F, G, L, C` and families `X, Y, R` of paths in the
divergence-free subspace that solve the projected Jacobi problem with force `f` on every
fiber (`Solves`), each with Gevrey bound `factor K * A = 1184 K¹⁴ A` at the same radius `r`.
This is `gevrey_jacobi` applied to the projected force. -/
theorem Ready.solve (h : Ready ι r K B F G L C) (b : Bound r (4*A) f) :
    ∃ (D : P → Data Sol HV T K) (X Y R : P → Path T Sol),
      ModelFor ι F G L C D ∧ Solves h.time D f X Y R ∧
      Bound r (factor K*A) X ∧ Bound r (factor K*A) Y ∧ Bound r (factor K*A) R := by
  obtain ⟨D,d,e⟩ := h.data
  let g (p : P) := onPath (Time T) free.orthogonalProjectionOnto (f p)
  have bg : Bound r (4*A) g :=
    b.contract _ (onPath_bound (Time T) _ free.orthogonalProjectionOnto_norm_le)
  obtain ⟨a,k,l⟩ := e.jets
  obtain ⟨w,u,v⟩ := bg.jets
  have small (N : ℕ) : 6000*K^15 * Gevrey.size r N (Gevrey.positive a) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (l N) (by have := zero_le_one.trans h.one; positivity)).trans h.small
  obtain ⟨z,_,eq,_,sz,_,_,q,_,j,m⟩ :=
    gevrey_jacobi (D:=D) (g:=g) h.time b.rad.le e.smooth (fun p n _ => k p n) small
      bg.smooth u
  have bz : Bound r (148*K^12*(4*A)) z := by
    refine ⟨b.rad,sz,q,fun p n => (j p n).1,fun n => (m n).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (v n) (by positivity)
  obtain ⟨s,t,y⟩ := h.cost (A:=A) (by linarith [b.nn])
  refine ⟨D,_,_,z,d,⟨fun p => Trace.realize h.time (z p),?_⟩,
    (bz.map _ (pos_norm h.time)).mono t,(bz.map _ (vel_norm h.time)).mono y,bz.mono s⟩
  intro p t
  have q' := eq p t.val t.property
  rw [Endpoint.extend_eq h.time _ _ t.property,Endpoint.extend_eq h.time _ _ t.property] at q'
  exact q'

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}

/-- Translation intertwines the Jacobi operators on one plane: if `D` is given by the
multiplication operators of `F, G, L, C`, then the Jacobi operator of `D (p + ι z)` applied
to the translates by `z` of `x, y, v ∈ Sol` is the translate by `z` of the Jacobi operator of
`D p` applied to `x, y, v`, at every time `t ∈ [0,T]`. -/
lemma ModelFor.move (m : ModelFor ι F G L C D) (p : P) (z : Plane)
    (t : Time T) (x y v : Sol) :
    (D (p+ι z)).value t.val (carrySol z x) (carrySol z y) (carrySol z v) =
      carrySol z ((D p).value t.val x y v) := by
  obtain ⟨U,V,W,Z,a,b,c,d,h⟩ := m.view
  have i := a.adjacent z p t
  have j := b.adjacent z p t
  have k := c.adjacent z p t
  have e := d.adjacent z p t
  simp only [Data.value,Data.accel,h.f,h.g,h.l,h.c,i.op_move,j.op_move,k.op_move,
    ← map_add,i.adjoint_move,e.adjoint_move,map_sub]

/-- A family of paths in the divergence-free subspace `Sol`, regarded as a family of paths in
`L²(ℝ²;ℝ²)` through the inclusion. -/
def unproject (a : P → Path T Sol) (p : P) : Path T HV :=
  onPath (Time T) free.subtypeL (a p)

/-- Matching the translates: if `X, Y, R` solve the projected Jacobi problem with force `f` for
data `D` given by the multiplication operators of `F, G, L, C`, and `f` is translation
covariant, then `X`, `Y` and `R` (as families in `L²(ℝ²;ℝ²)`) are translation covariant. The
translate of the solution at `p` solves the problem at `p + ι z`, and `Trace.unique`
applies. -/
lemma Solves.follows (h : Solves ht D f X Y R) (m : ModelFor ι F G L C D) (e : Follows ι f) :
    Follows ι (unproject X) ∧ Follows ι (unproject Y) ∧ Follows ι (unproject R) := by
  have q (p : P) (z : Plane) :
      X (p+ι z) = onPath _ (carrySol z) (X p) ∧
      Y (p+ι z) = onPath _ (carrySol z) (Y p) ∧
      R (p+ι z) = onPath _ (carrySol z) (R p) := by
    apply (h.traces _).unique ((h.traces p).map _) (D (p+ι z))
    intro t
    rw [h.eq,e,carrySol_projection,onPath_apply,onPath_apply,onPath_apply,m.move,h.eq]
  refine ⟨?_,?_,?_⟩ <;> intro z p t <;> unfold unproject
  · rw [(q p z).1];rfl
  · rw [(q p z).2.1];rfl
  · rw [(q p z).2.2];rfl

/-- The inclusion of `Sol` into `L²(ℝ²;ℝ²)` preserves a Gevrey bound `Bound r A` in the
parameter. -/
lemma unproject_bound (h : Bound r A X) : Bound r A (unproject X) :=
  h.contract _ (onPath_bound (Time T) _ free.norm_subtypeL_le)

/-- A vector field whose fiber restrictions come from a family of paths in `Sol` is located in
the divergence-free subspace `free`. -/
lemma unproject_in {x : Vec P T} (h : View ι x (unproject X)) : Located ι free x :=
  fun p t => ⟨_,(X p t).property,h p t⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}

/-- The second time derivative of a product, with the derivatives supplied as arguments:
`acc F G L x y z = L x + 2 G y + F z` (matrix times vector, written with `G y` twice). It
equals `(F x)ₜₜ` when `G = Fₜ`, `L = Fₜₜ`, `y = xₜ` and `z = xₜₜ`. -/
def acc {S : Type*} [Mul S] [Add S] (F G L : Quad S) (x y z : Duo S) :=
  times L x + times G y + (times G y + times F z)

/-- The Jacobi expression `jac F G L C x y z = Fᵀ (L x + 2 G y + F z) - Cᵀ (F x)`, which is
`Fᵀ (F x)ₜₜ - Cᵀ F x` when `G = Fₜ`, `L = Fₜₜ`, `y = xₜ` and `z = xₜₜ`. It is defined for
arrays over any type with multiplication, addition and subtraction, here matrix fields. -/
def jac {S : Type*} [Mul S] [Add S] [Sub S] (F G L C : Quad S) (x y z : Duo S) :=
  times (turn F) (acc F G L x y z) - times (turn C) (times F x)

/-- If `U` is a matrix view of `F`, then at every `a ∈ ℝ²` the transpose of `U p t` takes the
value of the transposed matrix field at `(p + ι a, t)`. -/
lemma MatrixView.transpose {p : P} {t : Time T} (e : MatrixView ι F U) :
    ∀ a, val (Fiber.turn (U p t)) a = entries (Fiber.turn F) (p+ι a) t := fun _ => e.turn

/-- The field equation is the fiberwise equation. Let `D` be given by the multiplication
operators of `F, G, L, C`, let `f` be the fiber restrictions of the force `u`, and let the
vector fields `x, y, z` have fiber restrictions `X, Y, R` in the divergence-free subspace.
Then `jac F G L C x y z - u` is located in `freeᗮ` (it is a gradient on every fiber, at every
time) if and only if the Jacobi operator of `D p` at `(X p t, Y p t, R p t)` equals the
projection of `f p t` onto `free` for all `p` and `t`. -/
lemma ModelFor.equation (m : ModelFor ι F G L C D) (i : View ι u f)
    (a : View ι x (unproject X)) (b : View ι y (unproject Y)) (c : View ι z (unproject R)) :
    Located ι freeᗮ (jac F G L C x y z - u) ↔
    ∀ p (t : Time T), (D p).value t.val (X p t) (Y p t) (R p t) =
      free.orthogonalProjectionOnto (f p t) := by
  obtain ⟨U,V,W,Z,h,k,l,n,e⟩ := m.view
  let w (p : P) (t : Time T) : HV :=
    op (turn (U p t)) ((D p).accel t.val (X p t) (Y p t) (R p t)) -
      op (turn (Z p t)) ((D p).F t.val (X p t)) - f p t
  have q (p : P) (t : Time T) : Realizes ι (jac F G L C x y z - u) p t (w p t) := by
    have j := (a p t).op (l p t)
    have r' := (b p t).op (k p t)
    have s' := (c p t).op (h p t)
    have v := ((j.add r').add (r'.add s')).op (h.transpose (p:=p) (t:=t))
    have w' := ((a p t).op (h p t)).op (n.transpose (p:=p) (t:=t))
    unfold w Data.accel
    rw [e.l,e.g,e.f]
    exact (v.sub w').sub (i p t)
  have j (p : P) (t : Time T) : w p t ∈ freeᗮ ↔
      (D p).value t.val (X p t) (Y p t) (R p t) = free.orthogonalProjectionOnto (f p t) := by
    unfold w
    rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff,map_sub,map_sub,sub_eq_zero,
      Data.value,e.f,e.c,restrictSol_adj,restrictSol_adj]
  exact ⟨fun k p t => (j p t).mp (k.member (q p t)),
    fun k p t => ⟨w p t,(j p t).mpr (k p t),q p t⟩⟩

/-- The vector field `x` vanishes at time `t` for every parameter `p`. -/
def Vanishes (x : Vec P T) (t : Time T) := ∀ p, spot x p t = 0

/-- If the vector field `x` has an energy bound and fiber restrictions `X` in `Sol`, and
`X p t = 0` for every `p` at some time `t`, then `x` vanishes identically at time `t`. -/
lemma VectorBound.vanishes (h : VectorBound ι r A x) (v : View ι x (unproject X)) (t : Time T)
    (e : ∀ p, X p t = 0) : Vanishes x t := by
  intro p
  have u : unproject X p t = 0 := by unfold unproject;rw [onPath_apply,e,map_zero]
  exact Prod.ext
    (represents_zero (a:=fun q => x.1 q t) (v p t).fst
      (h.x.smooth.continuous.eval continuous_const) (congrArg (fun a : HV => a.fst) u))
    (represents_zero (a:=fun q => x.2 q t) (v p t).snd
      (h.y.smooth.continuous.eval continuous_const) (congrArg (fun a : HV => a.snd) u))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}

/-- `Jacobi ι ht F G L C u x y z` says that the vector fields `(x, y, z)` solve the projected
Jacobi two-point problem with coefficient matrix fields `F, G, L, C` and force `u`:
`y = ∂ₜx`, `z = ∂ₜy`, `x` vanishes at `t = 0` and `t = T`, the three fields are divergence-free
on every fiber, and `jac F G L C x y z - u` lies in `freeᗮ` on every fiber, i.e. the equation
`Fᵀ (F x)ₜₜ - Cᵀ F x = u` holds up to a gradient (pressure) term. -/
structure Jacobi (ι : Hom Plane P) (ht : 0<T) (F G L C : Mat P T)
    (u x y z : Vec P T) : Prop where
  /-- `y` is the time derivative of `x` (componentwise, in the integral form `Step`). -/
  first : Moves ht x y
  /-- `z` is the time derivative of `y` (componentwise, in the integral form `Step`). -/
  second : Moves ht y z
  /-- `x` vanishes at the initial time `t = 0`, for every parameter. -/
  initial : Vanishes x (start ht)
  /-- `x` vanishes at the final time `t = T`, for every parameter. -/
  terminal : Vanishes x (finish ht)
  /-- On every fiber and at every time, `x` restricts to an element of `free`. -/
  one : Located ι free x
  /-- On every fiber and at every time, `y` restricts to an element of `free`. -/
  two : Located ι free y
  /-- On every fiber and at every time, `z` restricts to an element of `free`. -/
  three : Located ι free z
  /-- On every fiber and at every time, the residual `jac F G L C x y z - u` restricts to an
  element of `freeᗮ`, the orthogonal complement of the divergence-free subspace. -/
  pressure : Located ι freeᗮ (jac F G L C x y z - u)

/-- The projected Jacobi inverse for fields, with independent parameters. Under `Ready`, let the
force `u` be a vector field with energy bound `A` at radius `r` per component. Then there are
vector fields `x`, `y = ∂ₜx`, `z = ∂ₜy` solving the projected two-point problem `Jacobi` with
coefficients `F, G, L, C` and force `u`, each with energy bound `factor K * A = 1184 K¹⁴ A` per
component. The three outputs are Gevrey in the parameters with the same radius `r` as the
force, and the constant `factor K` does not depend on the embedding `ι` of the plane. -/
theorem Ready.inverse (h : Ready ι r K B F G L C) (b : VectorBound ι r A u) :
    ∃ x y z, Jacobi ι h.time F G L C u x y z ∧
    VectorBound ι r (factor K*A) x ∧ VectorBound ι r (factor K*A) y ∧
    VectorBound ι r (factor K*A) z := by
  obtain ⟨f,i,k⟩ := b.input
  obtain ⟨D,X,Y,R,m,e,bx,by',bz⟩ := h.solve k
  obtain ⟨a,c,d⟩ := e.follows m i.follows
  have ax := unproject_bound bx
  have ay := unproject_bound by'
  have az := unproject_bound bz
  obtain ⟨x,sx⟩ := a.output ax
  obtain ⟨y,sy⟩ := c.output ay
  obtain ⟨z,sz⟩ := d.output az
  exact ⟨_,_,_,⟨rates ax ay (fun p => (e.traces p).first.map free.subtypeL),
    rates ay az (fun p => (e.traces p).second.map free.subtypeL),
    sx.vanishes x _ (fun p => (e.traces p).initial),
    sx.vanishes x _ (fun p => (e.traces p).terminal),
    unproject_in x,unproject_in y,unproject_in z,(m.equation i x y z).mpr e.eq⟩,sx,sy,sz⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}


variable {a b : P → Path T H} {f g : Field P T}

/-- If a family `a p` of paths in `L²(ℝ²)` is translation covariant, so is the family of
primitives `t ↦ ∫₀ᵗ a p`. -/
lemma Covariant.integrate (e : Covariant ι a) (ht : 0<T) :
    Covariant ι (fun p => Endpoint.integrate ht (a p)) := by
  intro t z p
  have m : a (p+ι z) = onPath (Time T) (shift z) (a p) :=
    ContinuousMap.ext fun i => e i z p
  change Endpoint.anti ht (a (p+ι z)) t = shift z (Endpoint.anti ht (a p) t)
  rw [m,anti_map]

/-- In a real Banach space, every continuous path `w` on `[0,T]` is the time derivative
(`Rate`) of its primitive `t ↦ ∫₀ᵗ w`. -/
lemma Rate.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ht : 0<T) (w : Path T E) : Rate ht (Endpoint.integrate ht w) w := by
  refine rate_of_deriv (z:=Endpoint.anti ht w) (fun _ => rfl) ?_
  intro t
  have e := Endpoint.anti_d ht w t.val
  rw [Endpoint.extend_eq ht w _ t.property] at e
  exact e

/-- If the paths `a p` in `L²(ℝ²)` are the fiber restrictions of the scalar field `f`
(`Graph ι a f`), then the increment `a p t - a p s` is almost everywhere the increment
`y ↦ f (p + ι y) t - f (p + ι y) s`. -/
lemma Graph.gap (h : Graph ι a f) (t s : Time T) (p : P) :
    ⇑(a p t - a p s) =ᵐ[volume] fun y => f (p+ι y) t - f (p+ι y) s :=
  (Lp.coeFn_sub _ _).trans ((h t p).sub (h s p))

/-- Time derivatives pass from scalar fields to their fiber restrictions. Let `a`, `b` be the
fiber restrictions of the scalar fields `f`, `g`, with `b` smooth in the parameter and `g`
continuous. If `g` is the time derivative of `f` (`Step`), then `b p` is the time derivative
of `a p` in `L²(ℝ²)` for every `p`. -/
lemma Graph.reverse (e : Graph ι a f) (d : Graph ι b g)
    (sb : ContDiff ℝ ∞ b) (cg : Continuous g) (k : Step ht f g) (p : P) :
    Rate ht (a p) (b p) := by
  let v (p : P) := Endpoint.integrate ht (b p)
  have sv : ContDiff ℝ ∞ v := (Endpoint.integrate (V:=H) ht).contDiff.comp sb
  have ev : Graph ι v (lift ι v) := lift_graph (d.covariant.integrate ht) sv
  have j : ∀ p, Rate ht (v p) (b p) := fun p => Rate.integral _ _
  have m := Rate.graph ev d sv sb (lift_smooth sv ι).continuous cg j
  intro t
  rw [← j p t]
  apply Lp.ext
  apply (e.gap t (start ht) p).trans
  refine EventuallyEq.trans ?_ (ev.gap t (start ht) p).symm
  exact Eventually.of_forall fun y => (k (p+ι y) t).trans (m (p+ι y) t).symm

/-- A path `y` in `L²(ℝ²;ℝ²)` is the time derivative (`Rate`) of a path `x` as soon as this holds
for the first and for the second components. -/
lemma Rate.vector {x y : Path T HV}
    (e : Rate ht (onPath _ left x) (onPath _ left y))
    (d : Rate ht (onPath _ right x) (onPath _ right y)) : Rate ht x y := by
  intro t
  apply vector_ext
  · have m := e t
    rw [anti_map] at m
    exact m
  · have m := d t
    rw [anti_map] at m
    exact m

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}

variable {g : P → Path T HV}

/-- The first components of the fiber restrictions of a vector field `x` are the fiber
restrictions of its first component `x.1` (`Graph`). -/
lemma View.first (a : View ι x f) : Graph ι (firstH f) x.1 := fun t p => (a p t).fst
/-- The second components of the fiber restrictions of a vector field `x` are the fiber
restrictions of its second component `x.2` (`Graph`). -/
lemma View.second (a : View ι x f) : Graph ι (secondH f) x.2 := fun t p => (a p t).snd

/-- Two vector fields with the same fiber restrictions `f` are equal, provided each has an
energy bound (the radii `r`, `s` and the constants `A`, `B` may differ). -/
lemma View.unique (a : View ι x f) (b : View ι y f) (l : VectorBound ι r A x)
    (m : VectorBound ι s B y) : x=y :=
  Prod.ext (a.first.unique_continuous b.first l.x.smooth.continuous m.x.smooth.continuous)
    (a.second.unique_continuous b.second l.y.smooth.continuous m.y.smooth.continuous)

/-- If `f` is the family of fiber restrictions of `x` and `x` vanishes at time `t`, then
`f p t = 0` for every `p`. -/
lemma View.zero (a : View ι x f) {t : Time T} (e : Vanishes x t) (p : P) : f p t = 0 := by
  have g : Realizes ι (0:Vec P T) p t (f p t) := by
    apply (show pos (f p t) =ᵐ[volume] _ from a p t).trans
    exact Eventually.of_forall fun _ => e _
  exact g.unique (Realizes.mk (Lp.coeFn_zero ℝ 2 volume) (Lp.coeFn_zero ℝ 2 volume))

/-- Time derivatives pass from vector fields to their fiber restrictions: if `f` and `g` are
the fiber restrictions of `x` and `y`, `y` has an energy bound and `y` is the time derivative
of `x` (`Moves`), then `g p` is the time derivative of `f p` in `L²(ℝ²;ℝ²)` for every `p`. -/
lemma View.rate (a : View ι x f) (b : View ι y g) (v : VectorBound ι r A y)
    (h : Moves ht x y) (p : P) : Rate ht (f p) (g p) := by
  obtain ⟨u,q,k⟩ := v.x.rep
  obtain ⟨w,i,j⟩ := v.y.rep
  have e : u = firstH g := k.unique b.first
  have d : w = secondH g := j.unique b.second
  subst u w
  have q1 := a.first.reverse b.first q.smooth v.x.smooth.continuous h.x p
  have q2 := a.second.reverse b.second i.smooth v.y.smooth.continuous h.y p
  exact Rate.vector q1 q2

/-- A vector field with an energy bound that is located in the divergence-free subspace `free`
has fiber restrictions given by a family `X` of paths in `Sol`. -/
lemma Located.sol (e : Located ι free x) (b : VectorBound ι r A x) :
    ∃ X : P → Path T Sol, View ι x (unproject X) := by
  obtain ⟨f,w,_⟩ := b.input
  refine ⟨fun p => onPath (Time T) free.orthogonalProjectionOnto (f p),?_⟩
  intro p t
  let v : Sol := ⟨f p t,e.member (w p t)⟩
  change Realizes ι x p t (free.orthogonalProjectionOnto v.val).val
  rw [free.orthogonalProjectionOnto_mem_subspace_eq_self v]
  exact w p t

/-- The statement of `View.rate` for fiber restrictions in the divergence-free subspace: if `X`
and `Y` give the fiber restrictions of `x` and `y`, `y` has an energy bound and `y` is the
time derivative of `x`, then `Y p` is the time derivative of `X p` in `Sol` for every `p`. -/
lemma View.rate_sol (a : View ι x (unproject X)) (b : View ι y (unproject Y))
    (v : VectorBound ι r A y) (h : Moves ht x y) (p : P) : Rate ht (X p) (Y p) := by
  have l := (a.rate b v h p).map free.orthogonalProjectionOnto
  have q (Z : P → Path T Sol) : onPath _ free.orthogonalProjectionOnto (unproject Z p) = Z p :=
    ContinuousMap.ext fun t => free.orthogonalProjectionOnto_mem_subspace_eq_self (Z p t)
  rwa [q,q] at l

/-- If `X` gives the fiber restrictions of `x` in `Sol` and `x` vanishes at time `t`, then
`X p t = 0` for every `p`. -/
lemma View.zero_sol (a : View ι x (unproject X)) {t : Time T} (e : Vanishes x t) (p : P) :
    X p t = 0 :=
  Subtype.ext (a.zero e p)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}
variable {x' y' z' : Vec P T} {M N t : ℝ}

/-- A field solution is a fiberwise solution. If `(x, y, z)` satisfy `Jacobi` with force `u`,
each with an energy bound at radius `r`, `D` is given by the multiplication operators of
`F, G, L, C`, and `f` is the family of fiber restrictions of `u`, then `x, y, z` have fiber
restrictions `X, Y, R` in `Sol` which solve the projected Jacobi problem with force `f`
(`Solves`). -/
lemma Jacobi.solves (j : Jacobi ι ht F G L C u x y z)
    (m : ModelFor ι F G L C D) (i : View ι u f)
    (a : VectorBound ι r A x) (b : VectorBound ι r A y) (c : VectorBound ι r A z) :
    ∃ X Y R, View ι x (unproject X) ∧ View ι y (unproject Y) ∧ View ι z (unproject R) ∧
      Solves ht D f X Y R := by
  obtain ⟨X,h⟩ := j.one.sol a
  obtain ⟨Y,k⟩ := j.two.sol b
  obtain ⟨R,l⟩ := j.three.sol c
  exact ⟨X,Y,R,h,k,l,⟨fun p => ⟨h.rate_sol k b j.first p,k.rate_sol l c j.second p,
    h.zero_sol j.initial p,h.zero_sol j.terminal p⟩,(m.equation i h k l).mp j.pressure⟩⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Two fiberwise solutions `(X, Y, R)` and `(X', Y', R')` of the projected Jacobi problem for
the same data `D` and force `f` coincide. -/
lemma Solves.unique {X' Y' R' : P → Path T Sol}
    (h : Solves ht D f X Y R) (k : Solves ht D f X' Y' R') : X=X' ∧ Y=Y' ∧ R=R' := by
  have q (p : P) := (h.traces p).unique (k.traces p) (D p)
    (fun t => (h.eq p t).trans (k.eq p t).symm)
  exact ⟨funext fun p => (q p).1,funext fun p => (q p).2.1,funext fun p => (q p).2.2⟩

/-- Uniqueness of the Jacobi inverse for fields. Under `Ready` (at radius `r`), let the force `u`
have an energy bound at some radius `t`, and let `(x, y, z)` and `(x', y', z')` both satisfy
`Jacobi` with force `u`, the first triple with energy bounds at radius `r` and the second at
another radius `s`. Then `x = x'`, `y = y'` and `z = z'`. The three radii `r`, `s`, `t` are
unrelated, and so are the constants `A` (first triple), `N` (second triple) and `M` (force).
`Ready.periods` is deduced from this statement. -/
theorem Ready.unique (d : Ready ι r K B F G L C) (b : VectorBound ι t M u)
    (j : Jacobi ι ht F G L C u x y z) (k : Jacobi ι ht F G L C u x' y' z')
    (a : VectorBound ι r A x) (c : VectorBound ι r A y) (e : VectorBound ι r A z)
    (a' : VectorBound ι s N x') (c' : VectorBound ι s N y') (e' : VectorBound ι s N z') :
    x=x' ∧ y=y' ∧ z=z' := by
  obtain ⟨D,m,_⟩ := d.data
  obtain ⟨f,i,_⟩ := b.input
  obtain ⟨X,Y,R,g,h,l,q⟩ := j.solves m i a c e
  obtain ⟨X',Y',R',g',h',l',q'⟩ := k.solves m i a' c' e'
  obtain ⟨rfl,rfl,rfl⟩ := q.unique q'
  exact ⟨g.unique g' a a',h.unique h' c c',l.unique l' e e'⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}
variable {Γ : Set P} {S : Submodule ℝ HV}

/-- Translation of a function on the parameter space: `offset w f p = f (p + w)`. -/
def offset {E : Type*} (w : P) (f : P → E) (p : P) := f (p+w)
/-- The vector field `x` translated by `w` in the parameter: `p ↦ x (p + w)`. -/
def slide (w : P) (x : Vec P T) : Vec P T := (offset w x.1,offset w x.2)
/-- The matrix field `x` translated by `w` in the parameter: `p ↦ x (p + w)`. -/
def slides (w : P) (x : Mat P T) : Mat P T := (slide w x.1,slide w x.2)
/-- `Periods Γ x` says that every element of `Γ ⊆ P` is a period of both components of the
vector field `x`: `x (p + w) = x p` for all `w ∈ Γ` and all `p`. -/
abbrev Periods (Γ : Set P) (x : Vec P T) := Both (Repeats Γ) x
/-- `PeriodicMat Γ x` says that every element of `Γ ⊆ P` is a period of all four entries of the
matrix field `x`. -/
abbrev PeriodicMat (Γ : Set P) (x : Mat P T) := Both (Periods Γ) x

omit [NormedSpace ℝ P] in
/-- A vector field with periods `Γ` is unchanged by the translation by any `w ∈ Γ`. -/
lemma Periods.slide (h : Periods Γ x) {w : P} (e : w ∈ Γ) : Fiber.slide w x = x :=
  Prod.ext (funext (h.x w e)) (funext (h.y w e))

omit [NormedSpace ℝ P] in
/-- A vector field unchanged by the translation by every `w ∈ Γ` has periods `Γ`. -/
lemma Periods.of_slide (h : ∀ w ∈ Γ, Fiber.slide w x = x) : Periods Γ x :=
  ⟨fun w e p => congrFun (congrArg Prod.fst (h w e)) p,
    fun w e p => congrFun (congrArg Prod.snd (h w e)) p⟩

omit [NormedSpace ℝ P] in
/-- A matrix field with periods `Γ` is unchanged by the translation by any `w ∈ Γ`. -/
lemma PeriodicMat.slides (h : PeriodicMat Γ F) {w : P} (e : w ∈ Γ) : Fiber.slides w F = F :=
  Prod.ext (h.x.slide e) (h.y.slide e)

/-- A Gevrey bound `Bound r A` in the parameter is preserved by translating the parameter by
any `w ∈ P`. -/
lemma Bound.offset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} (h : Bound r A f) (w : P) : Bound r A (Fiber.offset w f) := by
  obtain ⟨a,d,m⟩ := h.jets
  refine ⟨h.rad,h.smooth.comp (contDiff_id.add contDiff_const),a,?_,m⟩
  intro p n
  unfold Fiber.offset
  rw [iteratedFDeriv_comp_add_right]
  exact d _ _

/-- The energy bound `Energy ι r A` of a scalar field is preserved by translating the parameter
by any `w ∈ P`. -/
lemma Energy.offset {f : Field P T} (h : Energy ι r A f) (w : P) :
    Energy ι r A (Fiber.offset w f) := by
  obtain ⟨u,d,e⟩ := h.rep
  refine ⟨h.smooth.continuous.comp (continuous_id.add continuous_const),_,d.offset w,?_⟩
  intro t p
  apply (e t (p+w)).trans
  exact Eventually.of_forall fun a => by dsimp only; rw [add_right_comm];rfl

/-- The energy bound `VectorBound ι r A` of a vector field is preserved by translating the
parameter by any `w ∈ P`. -/
lemma VectorBound.slide (h : VectorBound ι r A x) (w : P) :
    VectorBound ι r A (Fiber.slide w x) := ⟨h.x.offset w,h.y.offset w⟩

/-- If `x` is located in the subspace `S`, so is its translate by any `w ∈ P`. -/
lemma Located.slide (h : Located ι S x) (w : P) : Located ι S (Fiber.slide w x) := by
  intro p t
  obtain ⟨v,m,e⟩ := h (p+w) t
  refine ⟨v,m,(show pos v =ᵐ[volume] _ from e).trans ?_⟩
  exact Eventually.of_forall fun a => by dsimp only; rw [add_right_comm];rfl

omit [NormedSpace ℝ P] in
/-- If `y` is the time derivative of `x` (`Moves`), the same holds for their translates by any
`w ∈ P`. -/
lemma Moves.slide (h : Moves ht x y) (w : P) : Moves ht (Fiber.slide w x) (Fiber.slide w y) :=
  ⟨fun p => h.x (p+w),fun p => h.y (p+w)⟩

/-- The projected Jacobi problem is invariant under translation of the parameter: if
`(x, y, z)` satisfy `Jacobi` with coefficients `F, G, L, C` and force `u`, then their
translates by `w ∈ P` satisfy `Jacobi` with the translated coefficients and force. -/
lemma Jacobi.slide (h : Jacobi ι ht F G L C u x y z) (w : P) :
    Jacobi ι ht (slides w F) (slides w G) (slides w L) (slides w C)
      (Fiber.slide w u) (Fiber.slide w x) (Fiber.slide w y) (Fiber.slide w z) :=
  ⟨h.first.slide w,h.second.slide w,fun p => h.initial (p+w),fun p => h.terminal (p+w),
    h.one.slide w,h.two.slide w,h.three.slide w,h.pressure.slide w⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {F G L C : Mat P T} {U V W Z : P → Path T (Quad Coeff)}
variable {D : P → Data Sol HV T K}
variable {a b c a' b' c' : Path T Sol} {f : P → Path T HV} {X Y R : P → Path T Sol}
variable {x y z u : Vec P T}
variable {Γ : Set P} {S : Submodule ℝ HV}

/-- Periodicity of the Jacobi inverse for fields. Under `Ready`, suppose every element of
`Γ ⊆ P` is a period of the coefficient fields `F, G, L, C` and of the force `u`, that `u`
has an energy bound (at any radius), and that `(x, y, z)` satisfy `Jacobi` with force `u`
and have energy bounds at radius `r`. Then every element of `Γ` is a period of `x`, `y` and
`z`. The translated triple solves the same problem, so `Ready.unique` applies. -/
theorem Ready.periods {M : ℝ} (d : Ready ι r K B F G L C)
    (a : PeriodicMat Γ F) (b : PeriodicMat Γ G) (c : PeriodicMat Γ L) (l : PeriodicMat Γ C)
    (w : Periods Γ u) (v : VectorBound ι s M u) (h : Jacobi ι ht F G L C u x y z)
    (i : VectorBound ι r A x) (j : VectorBound ι r A y) (k : VectorBound ι r A z) :
    Periods Γ x ∧ Periods Γ y ∧ Periods Γ z := by
  have q (p : P) (e : p ∈ Γ) : slide p x = x ∧ slide p y = y ∧ slide p z = z := by
    have g := h.slide p
    rw [a.slides e,b.slides e,c.slides e,l.slides e,w.slide e] at g
    exact d.unique v g h (i.slide p) (j.slide p) (k.slide p) i j k
  exact ⟨Periods.of_slide fun p e => (q p e).1,
    Periods.of_slide fun p e => (q p e).2.1,Periods.of_slide fun p e => (q p e).2.2⟩

end
end BoussinesqWholePlane.Fiber
