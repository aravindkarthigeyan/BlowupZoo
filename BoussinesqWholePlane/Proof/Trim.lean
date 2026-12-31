/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Transit

/-!
# Time restriction, entry from rest and passage of bounds through one insertion

This module closes the induction of the construction. It has three parts.

* Restriction in time. For `T' ≤ T` the operators `cut`, `cutV`, `cutM`, `cutJ`, `cutB`, `cutT`
  restrict fields on `P × [0,T]` to `P × [0,T']`. All structures used for a stage (derivative
  relations, periodicity, Gevrey bounds, the exact equations, `Material`) survive restriction.
* The inductive state. `Station` packages a material solution positioned for a cycle, with the
  bounds needed for the next insertion; `Budget` turns it into an `Active` state.
* The two ways to obtain a station: from a completed insertion step on an `Active` solution
  (`Sprout.StepMade.station`) and from a completed insertion step on the fluid at rest
  (`Rest.station`, with the first beam supplied by `Rest.launch`).

## Main definitions

* `cut`: restriction of a field in time.
* `Station`, `Budget`: the inductive state and its smallness conditions.
* `Sprout.StepMade.RepeatFit`, `Rest.SeedFit`: numerical conditions on the parameters for a
  general step and for the first step.

## Main results

* `Material.cut`, `Station.cut`: material solutions and stations restrict in time.
* `Station.active`: a station restricted to the interval of its cycle is `Active`.
* `Sprout.StepMade.station`: the bounds pass through one insertion.
* `Rest.material`, `Rest.launch`, `Rest.station`: the fluid at rest is a material solution, the
  first beam exists, and the first insertion gives a station.

In the companion, `RepeatFit` and `Sprout.StepMade.station` belong to the subsection "Recovering
bounds for the next solution", and `Rest.launch`, `Rest.SeedFit`, `Rest.station` to "Closing the
central estimates and starting from rest".
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ} {ht' : 0<T'} {k' : T'≤T}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The inclusion `[0,T'] → [0,T]` of time intervals for `T' ≤ T`, as a continuous map (it sends `t`
to the same real number `t`). -/
def toTime (k' : T'≤T) : C(Time T',Time T) :=
  ⟨fun t => ⟨t.val,t.property.1,t.property.2.trans k'⟩,continuous_subtypeVal.subtype_mk _⟩

/-- Restriction of paths to a shorter time interval: for `T' ≤ T`, the continuous linear map
`C([0,T],E') → C([0,T'],E')`, `x ↦ x ∘ toTime k'`. This is `ContinuousMap.compCLM` specialized
to the inclusion `toTime k'`. -/
def cutLine (k' : T'≤T) : Hom (Path T E') (Path T' E') :=
  ContinuousMap.compCLM ℝ E' (toTime k')

/-- The restriction map `cutLine k'` from `C([0,T],E')` to `C([0,T'],E')` (sup norms) has operator
norm at most `1`. -/
lemma cutLine_le (k' : T'≤T) : ‖cutLine (E':=E') k'‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun t => f.norm_coe_le_norm (toTime k' t))

/-- Time restriction of a field: for `f : P → C([0,T],E')` and `T' ≤ T`, `cut k' f p` is the
restriction of the path `f p` to `[0,T']`. -/
def cut (k' : T'≤T) (f : P → Path T E') : P → Path T' E' := cutLine k' ∘ f

/-- Time restriction to `[0,T']` of a vector field: `cut` applied to both components. -/
def cutV (k' : T'≤T) := on2 (cut (P:=P) (E':=ℝ) k')
/-- Time restriction to `[0,T']` of a `2 × 2` matrix field: `cut` applied to the four entries. -/
def cutM (k' : T'≤T) := on4 (cut (P:=P) (E':=ℝ) k')
/-- Time restriction to `[0,T']` of a scalar triple `(f, f', f'')`: `cut` applied to the three
slots. -/
def cutJ (k' : T'≤T) := on3 (cut (P:=P) (E':=ℝ) k')
/-- Time restriction to `[0,T']` of a vector triple `(X, X', X'')`: `cutV` applied to the three
slots. -/
def cutB (k' : T'≤T) := on3 (cutV (P:=P) k')
/-- Time restriction to `[0,T']` of a matrix triple `(F, F', F'')`: `cutM` applied to the three
slots. -/
def cutT (k' : T'≤T) := on3 (cutM (P:=P) k')

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The restricted field has the same values: `cut k' f p t = f p t` for `t ∈ [0,T']`, where on the
right `t` is regarded as a point of `[0,T]` through `toTime k'`. -/
lemma cut_apply (k' : T'≤T) (f : P → Path T E') (p : P) (t : Time T') :
    cut k' f p t = f p (toTime k' t) := rfl

/-- Restriction preserves the integrated derivative relation: if `x t - x 0 = ∫₀ᵗ y` for all `t ∈
[0,T]` (`Rate`, values in a complete space) and `0 < T' ≤ T`, then the restrictions of `x` and `y`
to `[0,T']` satisfy the same relation on `[0,T']`. -/
lemma Rate.cut [CompleteSpace E'] {x y : Path T E'} (a : Rate ht x y) (ht' : 0<T')
    (k' : T'≤T) : Rate ht' (cutLine k' x) (cutLine k' y) := by
  intro t
  apply (a (toTime k' t)).trans
  apply intervalIntegral.integral_congr
  intro u i
  change u ∈ uIcc 0 t.val at i
  rw [uIcc_of_le t.property.1] at i
  have b : u ∈ Icc 0 T' := ⟨i.1,i.2.trans t.property.2⟩
  rw [Endpoint.extend_eq ht _ u ⟨b.1,b.2.trans k'⟩,Endpoint.extend_eq ht' _ u b]
  rfl

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves a Gevrey bound `Bound r A` in the
parameter, with the same radius `r` and constant `A`. -/
lemma Bound.cut {f : P → Path T E'} (a : Bound r A f) (k' : T'≤T) :
    Bound r A (Fiber.cut k' f) := by
  have b := a.map _ (cutLine_le k')
  rw [one_mul] at b
  exact b

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves a Gevrey bound `High r A` on the
derivatives of positive order, with the same radius `r` and constant `A`. -/
lemma High.cut {f : P → Path T E'} (a : High r A f) (k' : T'≤T) :
    High r A (Fiber.cut k' f) := by
  have b := a.map _ (cutLine_le k')
  rw [one_mul] at b
  exact b

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the `L²` Gevrey class `Energy ι r A` of a
scalar field, with the same radius and constant. -/
lemma Energy.cut (a : Energy ι r A f) (k' : T'≤T) :
    Energy ι r A (Fiber.cut k' f) := by
  obtain ⟨v,b,c⟩ := a.rep
  exact ⟨(cutLine k').continuous.comp a.cont,_,b.cut k',fun t => c (toTime k' t)⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the sup-norm (multiplier) Gevrey class
`Mult ι r A` of a scalar field, with the same radius and constant. -/
lemma Mult.cut (a : Mult ι r A f) (k' : T'≤T) : Mult ι r A (Fiber.cut k' f) := by
  obtain ⟨v,c⟩ := a.path
  exact ⟨a.sup.cut k',Fiber.cut k' v,fun p t => c p (toTime k' t)⟩

/-- If `f : P → C([0,T],E')` is `C^∞` in the parameter, so is its restriction to `[0,T']`,
`T' ≤ T`. -/
lemma Reg.cut (a : Reg f) (k' : T'≤T) : Reg (Fiber.cut k' f) :=
  (cutLine k').contDiff.comp a

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ} {ht' : 0<T'} {k' : T'≤T}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If the scalar field `g` is the time derivative of `f` on `[0,T]` in the integral sense `Step`,
then for `0 < T' ≤ T` the restriction of `g` is the time derivative of the restriction of `f` on
`[0,T']`. -/
lemma Step.cut (a : Step ht f g) (ht' : 0<T') (k' : T'≤T) :
    Step ht' (Fiber.cut k' f) (Fiber.cut k' g) := fun p => (a p).cut ht' k'

/-- If the vector field `y` is the time derivative of `x` on `[0,T]` (`Moves`), the same holds for
their restrictions to `[0,T']`, `0 < T' ≤ T`. -/
lemma Moves.cut (a : Moves ht x y) (ht' : 0<T') (k' : T'≤T) :
    Moves ht' (cutV k' x) (cutV k' y) := ⟨a.x.cut ht' k',a.y.cut ht' k'⟩

/-- If the vector triple `X = (X, X', X'')` consists of successive time derivatives on `[0,T]`
(`Motion`), so does its restriction to `[0,T']`, `0 < T' ≤ T`. -/
lemma Motion.cut (a : Motion ht X) (ht' : 0<T') (k' : T'≤T) :
    Motion ht' (cutB k' X) := ⟨a.pos.cut ht' k',a.vel.cut ht' k'⟩

/-- If the matrix triple `J = (F, F', F'')` consists of successive time derivatives on `[0,T]`
(`Changes`), so does its restriction to `[0,T']`, `0 < T' ≤ T`. -/
lemma Changes.cut (a : Changes ht J) (ht' : 0<T') (k' : T'≤T) :
    Changes ht' (cutT k' J) :=
  ⟨⟨a.pos.x.cut ht' k',a.pos.y.cut ht' k'⟩,
    ⟨a.vel.x.cut ht' k',a.vel.y.cut ht' k'⟩⟩

/-- If the scalar triple `a = (f, f', f'')` consists of successive time derivatives on `[0,T]`
(`Varies`), so does its restriction to `[0,T']`, `0 < T' ≤ T`. -/
lemma Varies.cut (m : Varies ht a) (ht' : 0<T') (k' : T'≤T) :
    Varies ht' (cutJ k' a) := ⟨m.pos.cut ht' k',m.vel.cut ht' k'⟩

end
section
omit [NormedSpace ℝ P]
/-- Periods survive restriction in time: if every `z ∈ Γ` is a period of the scalar field `f`, it is
a period of the restriction of `f` to `[0,T']`, `T' ≤ T`. -/
lemma Repeats.cut (a : Repeats Γ f) (k' : T'≤T) :
    Repeats Γ (Fiber.cut k' f) := fun z h p => congrArg (cutLine k') (a z h p)

/-- If every element of `Γ` is a period of the vector field `x`, the same holds for its restriction
to `[0,T']`, `T' ≤ T`. -/
lemma Periods.cut (a : Periods Γ x) (k' : T'≤T) :
    Periods Γ (cutV k' x) := ⟨a.x.cut k',a.y.cut k'⟩

/-- If every element of `Γ` is a period of the three slots of the vector triple `X`, the same holds
for its restriction to `[0,T']`, `T' ≤ T`. -/
lemma Cyclic.cut (a : Cyclic Γ X) (k' : T'≤T) :
    Cyclic Γ (cutB k' X) := ⟨a.a.cut k',a.b.cut k',a.c.cut k'⟩

end
/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the multiplier bound `Uniform ι r A` of a
vector field (both components in `Mult ι r A`). -/
lemma Uniform.cut (a : Uniform ι r A x) (k' : T'≤T) :
    Uniform ι r A (cutV k' x) := ⟨a.x.cut k',a.y.cut k'⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the multiplier bound `MatrixBound ι r A` of
a matrix field (all four entries in `Mult ι r A`). -/
lemma MatrixBound.cut (a : MatrixBound ι r A F) (k' : T'≤T) :
    MatrixBound ι r A (cutM k' F) := ⟨Uniform.cut a.x k',Uniform.cut a.y k'⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the multiplier bound `TensorSup ι r A` of a
matrix triple (all twelve entries in `Mult ι r A`). -/
lemma TensorSup.cut (a : TensorSup ι r A J) (k' : T'≤T) :
    TensorSup ι r A (cutT k' J) := ⟨a.a.cut k',a.b.cut k',a.c.cut k'⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the energy bound `VectorBound ι r A` of a
vector field (both components in `Energy ι r A`). -/
lemma VectorBound.cut (a : VectorBound ι r A x) (k' : T'≤T) :
    VectorBound ι r A (cutV k' x) := ⟨a.x.cut k',a.y.cut k'⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves the energy bound `BodyEnergy ι r A` of a
vector triple (all six components in `Energy ι r A`). -/
lemma BodyEnergy.cut (a : BodyEnergy ι r A X) (k' : T'≤T) :
    BodyEnergy ι r A (cutB k' X) := ⟨a.a.cut k',a.b.cut k',a.c.cut k'⟩

/-- If both components of the vector field `x` are `C^∞` in the parameter, so are those of its
restriction to `[0,T']`, `T' ≤ T`. -/
lemma Good.cut (a : Good x) (k' : T'≤T) :
    Good  (cutV k' x) := ⟨a.x.cut k',a.y.cut k'⟩

/-- If all components of the vector triple `X` are `C^∞` in the parameter, so are those of its
restriction to `[0,T']`, `T' ≤ T`. -/
lemma Nice.cut (a : Nice X) (k' : T'≤T) :
    Nice (cutB k' X) := ⟨a.a.cut k',a.b.cut k',a.c.cut k'⟩

/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves `Band ι r A J C x`: the multiplier bounds
with radius `r` and constant `A` on the matrix triple `J`, the matrix field `C` and the vector field
`x`. -/
lemma Band.cut (a : Band ι r A J C x) (k' : T'≤T) :
    Band ι r A (cutT k' J) (cutM k' C) (cutV k' x) :=
  ⟨a.flow.cut k',a.net.cut k',a.heat.cut k'⟩

/-- If at every parameter and time the fiber restriction of the vector field `x` is realized by an
element of the subspace `σ` of `L²(ℝ²;ℝ²)` (`Located ι σ x`), the same holds for the restriction of
`x` to `[0,T']`, `T' ≤ T`. -/
lemma Located.cut (a : Located ι σ x) (k' : T'≤T) : Located ι σ (cutV k' x) :=
  fun p t => a p (toTime k' t)

/-- For a smooth field `f`, the derivative in a fixed parameter direction `v` commutes with
restriction in time: `column v (cut k' f) = cut k' (column v f)`. -/
lemma cut_col (a : Reg f) (k' : T'≤T) (v : P) :
    column v (cut k' f) = cut k' (column v f) := column_map a (cutLine k') v

/-- For a smooth scalar field `f`, the gradient along the plane directions commutes with restriction
in time: `grad ι (cut k' f) = cutV k' (grad ι f)`. -/
lemma cut_grad (a : Reg f) (k' : T'≤T) (ι : Hom Plane P) :
    grad ι (cut k' f) = cutV k' (grad ι f) :=
  Prod.ext (cut_col a _ _) (cut_col a _ _)

/-- For a smooth vector field `x`, the Jacobian matrix along the plane directions commutes with
restriction in time: `D ι (cutV k' x) = cutM k' (D ι x)`. -/
lemma cut_D (a : Good x) (k' : T'≤T) (ι : Hom Plane P) :
    D ι (cutV k' x) = cutM k' (D ι x) := Prod.ext (cut_grad a.x _ _) (cut_grad a.y _ _)

/-- For a smooth displacement `x`, the deformation gradient `F = I + Dx` commutes with restriction
in time: `frame ι (cutV k' x) = cutM k' (frame ι x)`. -/
lemma cut_frame (a : Good x) (k' : T'≤T) (ι : Hom Plane P) :
    frame ι (cutV k' x) = cutM k' (frame ι x) := by rw [frame,cut_D a];rfl

/-- For a smooth vector triple `X`, the triple `(F, F_t, F_tt) = frames ι X` commutes with
restriction in time: `frames ι (cutB k' X) = cutT k' (frames ι X)`. -/
lemma cut_frames (a : Nice X) (k' : T'≤T) (ι : Hom Plane P) :
    frames ι (cutB k' X) = cutT k' (frames ι X) :=
  Prod.ext (cut_frame a.a _ _) (Prod.ext (cut_D a.b _ _) (cut_D a.c _ _))

/-- For a smooth vector triple `X = (X, X', X'')` and a smooth temperature `θ`, the Jacobian of the
net force `H = X'' - (0, θ)` (`net`) commutes with restriction in time: `D ι (net (cut k' θ) (cutB
k' X)) = cutM k' (D ι (net θ X))`. -/
lemma cut_net (a : Nice X) (b : Reg θ) (k' : T'≤T) (ι : Hom Plane P) :
    D ι (net (cut k' θ) (cutB k' X)) = cutM k' (D ι (net θ X)) :=
  cut_D (a.net b) k' ι

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ} {ht' : 0<T'} {k' : T'≤T}

/-- For a smooth vector triple `X` and any temperature `θ`, the pulled back force `Fᵀ H` commutes
with restriction in time: `pull ι (cut k' θ) (cutB k' X) = cutV k' (pull ι θ X)`. -/
lemma cut_pull (a : Nice X) (k' : T'≤T) (ι : Hom Plane P) (θ : Field P T) :
    pull ι (cut k' θ) (cutB k' X) = cutV k' (pull ι θ X) := by
  change times (turn (frame ι (cutV k' X.1))) _ = _
  rw [cut_frame a.a]
  rfl

/-- The exact material equations restrict in time: if `(θ, X)` satisfies `Exact ι Γ ht` on `[0,T]`
and `X` is smooth in the parameter, then for `0 < T' ≤ T` the restrictions satisfy `Exact ι Γ ht'`
on `[0,T']`. -/
lemma Exact.cut (a : Exact ι Γ ht θ X) (m : Nice X) (ht' : 0<T') (k' : T'≤T) :
    Exact ι Γ ht' (Fiber.cut k' θ) (cutB k' X) := by
  refine ⟨a.path.cut ht' k',fun p => a.init p,a.repeatT.cut k',a.repeatX.cut k',?_,?_⟩
  · change det (frame ι (cutV k' X.1)) = 1
    rw [cut_frame m.a]
    exact congrArg (Fiber.cut k') a.area
  rw [cut_pull m]
  exact a.mom.cut k'

/-- The multiplier bounds `Stored ι r A` on `(F, F_t, F_tt)`, `DH` and `∇θ` restrict in time: if
they hold for `(θ, X)` on `[0,T]` with `X` and `θ` smooth in the parameter, they hold with the same
`r`, `A` for the restrictions to `[0,T']`, `T' ≤ T`. -/
lemma cut_stored (a : Stored ι r A θ X) (m : Nice X) (h : Reg θ)
    (k' : T'≤T) : Stored ι r A (cut k' θ) (cutB k' X) := by
  unfold Stored
  rw [cut_frames m,cut_net m h,cut_grad h]
  exact a.cut k'

/-- A material solution restricts in time: if `(θ, X)` is a `Material ι Γ ht i' r A` solution on
`[0,T]` and `0 < T' ≤ T`, then its restriction to `[0,T']` is a `Material` solution with the same
embedding, periods, mesh exponent, radius and constant. -/
lemma Material.cut (a : Material ι Γ ht i' r A θ X) (ht' : 0<T') (k' : T'≤T) :
    Material ι Γ ht' i' r A (Fiber.cut k' θ) (cutB k' X) :=
  ⟨a.exactPath.cut a.energy.nice ht' k',a.steady.cut ht' k',a.mesh,a.energy.cut k',
    a.heat.cut k',cut_stored a.stored a.energy.nice a.heat.smooth k',a.rad⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The scene of restricted fields is the scene of the original fields: for `t ∈ [0,T']`, `scene
(cutT k' J) (cutM k' C) (cutV k' x) p t = scene J C x p t`, with `t` regarded in `[0,T]` on the
right. -/
lemma cut_scene (J : Tensor P T) (C : Mat P T) (x : Vec P T) (k' : T'≤T)
    (p : P) (t : Time T') :
    scene (cutT k' J) (cutM k' C) (cutV k' x) p t = scene J C x p (toTime k' t) := rfl

/-- For smooth `X` and `θ`, the scene `atPath` (values of `F, F_t, F_tt, DH, ∇θ`) of the restricted
pair at `p` and `t ∈ [0,T']` equals that of `(θ, X)` at `p` and the same time `t`. -/
lemma cut_atPath (ι : Hom Plane P) (a : Nice X) (b : Reg θ) (k' : T'≤T)
    (p : P) (t : Time T') :
    atPath ι (cut k' θ) (cutB k' X) p t = atPath ι θ X p (toTime k' t) := by
  rw [atPath,cut_frames a,cut_net a b,cut_grad b]
  rfl

/-- For smooth `X` and `θ` and `0 < T' ≤ T`, the scene on the central trajectory (`track`, the scene
at the parameter `0`) of the restricted pair agrees with that of `(θ, X)` at every real time `s ∈
[0,T']`. -/
lemma cut_track (ι : Hom Plane P) (a : Nice X) (b : Reg θ)
    (ht : 0<T) (ht' : 0<T') (k' : T'≤T) {s : ℝ} (h : s∈Icc 0 T') :
    track ht' ι (cut k' θ) (cutB k' X) s = track ht ι θ X s := by
  let t : Time T' := ⟨s,h⟩
  change track ht' _ _ _ t = track ht _ _ _ (toTime k' t)
  rw [track_eq,track_eq,cut_atPath ι a b]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ} {ht' : 0<T'} {k' : T'≤T}

/-- `Station ι Γ ht i r A θ X c M H D W` is the state from which one insertion is started: a
material solution `(θ, X)` on `[0,T]` with temperature `θ` and displacement triple `X`, positioned
for the cycle `c` (start time `c.t`, speed scale `c.g`, temperature scale `c.G = c.g²`, inclination
`c.δ`, unit vector `c.ν = (c.δ, c.L)`), together with a bound `M/4` on the initial velocity
gradient, a lower bound `-H` on the quadratic form of the matrix `Q` and bounds `D`, `W` on the
scene. Here `i` is the mesh exponent (number of phases), `r` the Gevrey radius and `A` the Gevrey
constant; a scene (`atPath`) collects the values `F = I + DX`, `F_t`, `F_tt`, `DH`, `∇θ` at one
parameter and time, and `adj F` denotes the adjugate of `F` (`cof` in Lean). A station is produced
from the fluid at rest by `Rest.station` and from an `Active` solution by one insertion in
`Sprout.StepMade.station`. -/
structure Station (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (i : ℕ)
    (r A : ℝ) (θ : Field P T) (X : Body P T) (c : Cycle) (M H D W : ℝ) : Prop where
  /-- `(θ, X)` is a material solution on `[0,T]`: the exact equations, a time independent
  temperature, mesh exponent `i`, and energy and multiplier bounds `A` at radius `r ≤ 1`. -/
  flow : Material ι Γ ht i r A θ X
  /-- The time interval of the cycle, which ends at `c.stop = c.t + 3/(c.δ c.ρ c.g)`, is contained
  in `[0,T]`. -/
  valid : c.stop ≤ T
  /-- The scene at the parameter `0` is `Dominant` for `c`: for clock times `x ∈ [0,3]`, at the
  time `c.t + x/(c.δ c.ρ c.g)`, the matrix `M` is within `c.δ¹⁰ c.g` of `c.g` times the model shear
  `c.target x`, and the vector `g` is within `c.δ¹⁰ c.G` of `-c.G c.ν`. -/
  drive : Dominant c (track ht ι θ X)
  /-- At time `0` and at every parameter, four times the norm of the scene matrix `F_t adj F` (the
  Eulerian velocity gradient, since `det F = 1`) is at most the constant `M` of the structure. -/
  speed : ∀ p, 4*‖(atPath ι θ X p (start ht)).M‖ ≤ M
  /-- At every parameter and time the matrix `Q = DH adj F` of the scene satisfies the lower bound
  `v · Q v ≥ -H |v|²` for all `v ∈ ℝ²`. -/
  pressure : ∀ p t, Lower H (atPath ι θ X p t).Q
  /-- At every parameter and time the scene satisfies `‖F‖ ≤ D` and `‖M‖, ‖Q‖, ‖g‖ ≤ W`, where `g =
  (adj F)ᵀ ∇θ` (`Scene.RealSize`). -/
  real : ∀ p t, (atPath ι θ X p t).RealSize D W

/-- `Budget T M H c`: the smallness conditions on the velocity bound `M` and the pressure bound `H`
of a `Station` over the time interval `[0,T]` which give `Admission` (`Station.admission`) and,
for `T = c.stop`, an `Active` state for the cycle `c` (`Station.active`). -/
structure Budget (T M H : ℝ) (c : Cycle) : Prop where
  /-- The velocity bound is nonnegative. -/
  speed_nn : 0≤M
  /-- The pressure bound is nonnegative. -/
  pres_nn : 0≤H
  /-- The total budget `M T + H T² ≤ 1/2` of `Admission`. -/
  whole : M*T+H*T^2 ≤ 1/2
  /-- The budget `M + H T ≤ c.δ c.g` of `Active`, relative to the inclination and speed scale of the
  cycle. -/
  incident : M+H*T ≤ c.δ*c.g

namespace Station
variable {D' W' : ℝ}
  (q' : Station ι Γ ht i' r A θ X c M H D' W')
include q'

/-- A station restricts in time: if `c.stop ≤ T' ≤ T`, the restriction of `(θ, X)` to `[0,T']` is a
`Station` for the same cycle `c` with the same constants. -/
lemma cut (h : c.stop≤T') (k : T'≤T) :
    Station ι Γ (c.positive.trans_le h) i' r A (Fiber.cut k θ) (cutB k X) c M H D' W' := by
  have v := c.positive.trans_le h
  have y := q'.flow
  have z := cut_atPath ι y.energy.nice y.heat.smooth k
  refine ⟨y.cut v k,h,?_,?_,?_,?_⟩
  · constructor
    · intro x m
      rw [cut_track ι y.energy.nice y.heat.smooth ht v k (c.time h (c.into m))]
      exact q'.drive.vel x m
    intro x m
    rw [cut_track ι y.energy.nice y.heat.smooth ht v k (c.time h (c.into m))]
    exact q'.drive.heat x m
  · intro p
    rw [z]
    exact q'.speed p
  · intro p t
    rw [z]
    exact q'.pressure _ _
  intro p t
  rw [z]
  exact q'.real _ _

/-- Under a `Budget T M H c` (only its first three fields are used), the fields `(F, F_t, F_tt)`,
`DH`, `∇θ` of a station on `[0,T]` with constants `M`, `H` satisfy `Admission Γ ht` with the same
`M`, `H`. -/
lemma admission (b : Budget T M H c) :
    Admission Γ ht (frames ι X) (D ι (net θ X)) (grad ι θ) M H :=
  ⟨q'.flow.sheet,q'.flow.sym,q'.speed,q'.pressure,b.speed_nn,b.pres_nn,b.whole⟩

/-- Under a `Budget c.stop M H c`, the restriction of a station to `[0, c.stop]` is `Active` for the
cycle `c` with the constants `M`, `H`: a material solution with admission, dominance and lifespan
exactly `c.stop`. -/
lemma active (b : Budget c.stop M H c) :
    Active ι Γ c.positive i' r A (θ:=Fiber.cut q'.valid θ) (X:=cutB q'.valid X) c M H := by
  have j := q'.cut le_rfl q'.valid
  exact ⟨j.flow,j.admission b,rfl,j.drive,b.incident⟩

end Station

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {ρ₁ : P → Clock T} {p q : P}

variable {R b' σ' : ℝ}

namespace Sprout
variable {i' : ℕ} {u' : 0<e} {L' : ℝ}
  (sh : Sprout d ι Γ θ X n u' f u v S r A N i' σ' L')
variable {G' W' H' D' ε : ℝ}

open Signal
variable {E' γ : ℝ}

namespace StepMade
variable {sh} (go : sh.StepMade B R K δ E' ε γ Q)

variable {c j' : Cycle}

variable {d₁ w₁ m₁ h₁ A₁ A₀ : ℝ}

/-- `Scene.RealSize` is monotone in both constants: if the scene `u` satisfies `RealSize D' W'` and
`D' ≤ d₁`, `W' ≤ w₁`, then it satisfies `RealSize d₁ w₁`. -/
lemma SceneBound {u : Scene} (a : u.RealSize D' W') (k : D' ≤ d₁) (l : W' ≤ w₁) :
    u.RealSize d₁ w₁ := ⟨a.frame.trans k,a.speed.trans l,a.pressure.trans l,a.heat.trans l⟩

/-- `RepeatFit c j' T l r A₀ B R K δ E γ D W L σ s A₁ d₁ w₁ i`: the numerical conditions on the
parameters under which one insertion carries a station for the cycle `c`, with scene bounds `D`, `W`
and Gevrey constant `A₀` at radius `r`, to a station for the next cycle `j'` with scene bounds `d₁`,
`w₁` and constant `A₁` at radius `s`. It is the last hypothesis of `Sprout.StepMade.station`, where
`T` is the final time, `γ` the tolerance of the step, `l` the size constant of the beam, `B`, `R`,
`K`, `δ`, `E` the constants of the insertion, `L`, `σ` the slope constant and the zone tolerance of
the `Sprout`, and `i` the old mesh exponent; `12 j'.G` is the bound for the central gain of the
inserted wave given by `Reentry.gain`. -/
structure RepeatFit (c j' : Cycle)
    (T l r A₀ B R K δ E γ D W L σ s A₁ d₁ w₁ : ℝ) (i : ℕ) : Prop where
  /-- The tolerance of the insertion is at most `1`. -/
  tiny : γ≤1
  /-- The temperature scale of the old cycle satisfies `4 ≤ c.G = c.g²`. -/
  beta : 4≤c.G
  /-- `l (2 j'.G / c.factor) (2 D²) ≤ 1` with `c.factor = exp (1/(32 √(c.δ)))`; combined
  with the amplitude bound `e ≤ l (2 j'.G / c.factor)` of `Reentry.amplitude` it gives `e (2 D²) ≤
  1` for the amplitude `e` of the inserted wave. -/
  pitch : l*(2*j'.G/c.factor)*(2*D*D) ≤ 1
  /-- The pressure cost `pressureCost G W T = 4G + 8(8GT)W` at gain `G = 12 j'.G`, times the slope
  constant `L`, is at most `σ`. -/
  price : L*pressureCost (12*j'.G) W T ≤ σ
  /-- The new frame bound: `nextF D G γ = D + (4G+1) D + γ ≤ d₁` for `G = 12 j'.G`. -/
  frame : nextF D (12*j'.G) γ ≤ d₁
  /-- The new bound on `M`, `Q` and `g`: `nextW W G T γ = W + (8GT + pressureCost G W T + 4G) + γ ≤
  w₁` for `G = 12 j'.G`. -/
  speed : nextW W (12*j'.G) T γ ≤ w₁
  /-- The new Gevrey radius is positive. -/
  pos : 0<s
  /-- The new Gevrey radius is at most the landing radius `landing r K` of the insertion. -/
  rad : s ≤ landing r K
  /-- The old Gevrey constant plus the energy `added r R B K δ` of the inserted wave and its
  correction is at most the new constant. -/
  nrg : A₀+added r R B K δ ≤ A₁
  /-- The constant `Scene.rebuilt d₁ w₁ = d₁ + 4 w₁ d₁`, plus the multiplier bound `principal B +
  discrepancy r R B K E δ i` of the new coefficients at the landing radius times the ratio `s /
  landing r K` of radii, is at most the new constant (the hypothesis `cap` of
  `Signal.Arrival.material`). -/
  cap : Scene.rebuilt d₁ w₁ + s/landing r K * (principal B + discrepancy r R B K E δ i) ≤ A₁

include go
/-- Passage of the bounds through one insertion. Let `sh` be a `Sprout` over `(θ, X)` on `[0,T]`
with beam `d` (constants `M`, `H`, `l`), wave covector `n`, amplitude `e`, zone tolerance `σ'` and
slope constant `L'`, and `go` a completed insertion step for it with tolerance `γ` and new
displacement `Q` over `P × ℝ`. Assume that `(θ, X)` is `Active` for the cycle `c` with constants
`A₀`, `M`, `H`, that its scenes satisfy `RealSize D' W'` everywhere, and that `n = c.direction` (the
vector `Fᵀ (1,0)` at the parameter `0` and time `c.t`). If the central ray `d.path` satisfies
`Reentry` for the next cycle `j'` with amplitude `e`, the cycles are `Spaced`, `M + 4γ ≤ m₁`, `H +
2σ' + 4γ ≤ h₁` and `RepeatFit` holds, then the new temperature and `Q` form a `Station` on `[0,T]`
for `j'` over the embedding `tower ι n δ`, with periods `nextPeriods Γ`, mesh exponent `i'+1`,
radius `s`, Gevrey constant `A₁` and bounds `m₁`, `h₁`, `d₁`, `w₁`. This is the step from one cycle
to the next in the construction (used in `Steps.lean`). -/
theorem station
    (a : Active ι Γ ht i' r A₀ θ X c M H)
    (y : ∀ p t, (atPath ι θ X p t).RealSize D' W')
    (j : n=c.direction (track ht ι θ X))
    (re : Reentry c j' (track ht ι θ X) d.path e)
    (sp : Spaced c j') (p : M+4*γ ≤ m₁) (o : H+2*σ'+4*γ ≤ h₁)
    (l' : RepeatFit c j' T l r A₀ B R K δ E' γ D' W' L' σ' s A₁ d₁ w₁ i') :
    Station (tower ι n δ) (nextPeriods Γ) ht (i'+1) s A₁
      (temp d ι θ X n u' f u v δ) Q j' m₁ h₁ d₁ w₁ := by
  have res := sh.ing.res
  rw [j] at res
  have k := a.passage d res
  have b : 2 ≤ β 0 := by linarith only [k.lower,l'.beta]
  have z : ‖n‖ ≤ D' := j ▸ (c.direction_norm _).trans
    (y 0 (clampTime ht c.t)).frame
  have g := re.gain a.stop
  have o₁ := (norm_nonneg _).trans z
  have m := go.real g y z b ((mul_le_mul_of_nonneg_right re.amplitude
    (show 0≤2*D'*D' from by positivity)).trans l'.pitch)
  have f' := fun p t => SceneBound (m p t) l'.frame l'.speed
  have ad := a.admission
  have n' := go.arrival.material a.material.energy a.material.heat l'.pos l'.rad l'.nrg
    f' l'.cap
  exact ⟨n',sp.finish.le.trans a.stop.ge,go.dominant l'.tiny k a.drive re sp,
    fun p' => (go.speed ad.speed p').trans p,
    fun p' t => (go.pressure g (fun x v => (y x v).speed) ad.pres l'.price p' t).mono o,
    f'⟩

end StepMade
end Sprout

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

variable {c j' : Cycle} {i' : ℕ} {p : P}

variable {T' T'' : ℝ} {ht' : 0<T'} {k' : T'≤T}

namespace Rest

/-- The identity embedding of the physical plane into the parameter space `P = ℝ²`: the fluid at
rest has no phase variables. -/
abbrev base : Hom Plane Plane := ContinuousLinearMap.id ℝ Plane

/-- The Jacobian matrix of the zero vector field is zero. -/
lemma matrix : D ι (0 : Vec P T) = 0 :=
  Prod.ext (grad_zero ι) (grad_zero ι)
/-- The deformation gradient of the zero displacement is the identity matrix. -/
lemma frame_eq : frame ι (0 : Vec P T) = unit := by rw [frame,matrix,add_zero]
/-- For the zero displacement triple, `(F, F_t, F_tt) = (I, 0, 0)`. -/
lemma trio : frames ι (0 : Body P T) = (unit,0,0) :=
  Prod.ext frame_eq (Prod.ext matrix matrix)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- With zero temperature and zero displacement the net force `H = X'' - (0, θ)` vanishes. -/
lemma net_eq : net 0 (0 : Body P T) = 0 :=
  show (0:Vec P T)-0=0 from sub_zero _

/-- The fluid at rest, `θ = 0` and `X = 0`, satisfies the exact material equations `Exact ι Γ ht`
for every embedding `ι`, period set `Γ` and time `T > 0`. -/
lemma exactPath (ht : 0<T) : Exact ι Γ ht 0 0 := by
  refine ⟨Motion.zero ht,Vanishes.zero,Repeats.zero,Cyclic.zero,?_,?_⟩
  · change det (frame ι (0 : Vec P T)) = 1
    rw [frame_eq]
    simp [det,unit]
  rw [pull,net_eq,times_zero]
  exact Located.zero _ _

/-- The fluid at rest on the plane is a material solution on `[0,T]` for every `T > 0`: `Material
base {0} ht 0 1 1 0 0`, with the trivial period set `{0}`, mesh exponent `0`, Gevrey radius `1` and
constant `1`. -/
lemma material (ht : 0<T) : Material base {0} ht 0 1 1 0 0 := by
  have h := zero_lt_one (α:=ℝ)
  refine ⟨exactPath ht,Step.zero ht,Mesh.base,(BodyEnergy.zero h).mono h.le,
    (Energy.zero h).mono h.le,?_,le_rfl⟩
  unfold Stored
  rw [trio,net_eq,matrix,grad_zero]
  have u : Uniform base 1 1 (0 : Vec Plane T) :=
    ⟨(Mult.zero h).mono h.le,(Mult.zero h).mono h.le⟩
  have m : MatrixBound base 1 1 (0 : Mat Plane T) := ⟨u,u⟩
  exact ⟨⟨MatrixBound.unit h,m,m⟩,m,u⟩

/-- The scene of the fluid at rest: `F = I` and `F_t = F_tt = DH = 0`, `∇θ = 0`. -/
def stillScene : Scene := ⟨unit,0,0,0,0⟩

/-- At every parameter and time the scene of the zero solution is `stillScene`. -/
lemma rest (ι : Hom Plane P) (p : P) (t : Time T) :
    atPath ι 0 0 p t = stillScene := by
  unfold atPath
  rw [trio,net_eq,matrix,grad_zero]
  rfl

/-- The matrix `M = F_t adj F` of the scene at rest is zero. -/
lemma speed : stillScene.M = 0 := by
  ext <;> simp [Scene.M,spatial,product,times,pair,stillScene]
/-- The matrix `Q = DH adj F` of the scene at rest is zero. -/
lemma pressure : stillScene.Q = 0 := speed
/-- The Eulerian temperature gradient `g = (adj F)ᵀ ∇θ` of the scene at rest is zero. -/
lemma heat : stillScene.g = 0 := by
  rw [Scene.g,covec]
  exact times_zero _
/-- At rest covectors are not deformed: `stillScene.k n = (adj F)ᵀ n = n` for every `n ∈ ℝ²`. -/
lemma normal (n : Plane) : stillScene.k n = n := by
  ext <;> simp [Scene.k,covec,turn,cof,times,pair,stillScene,unit]

/-- For the zero solution the matrix `Q` satisfies the lower bound `Lower 0`, that is `v · Q v ≥ 0`
for all `v`, at every parameter and time. -/
lemma press (ι : Hom Plane P) (p : P) (t : Time T) : Lower 0 (atPath ι 0 0 p t).Q := by
  rw [rest,pressure]
  intro v
  simp [pair,times]

/-- For the zero solution, `4‖M‖ ≤ 0` at time `0` and every parameter. -/
lemma init (ι : Hom Plane P) (ht : 0<T) (p : P) :
    4*‖(atPath ι 0 0 p (start ht)).M‖ ≤ 0 := by simp [rest,speed]

/-- The fluid at rest on the plane (embedding `base`) satisfies `Admission {0} ht` with velocity
bound `M = 0` and pressure bound `H = 0`, for every `T > 0`. -/
lemma admission (ht : 0<T) :
    Admission {0} ht (frames base 0) (D base (net 0 0)) (grad base 0) 0 0 :=
  ⟨(material ht).sheet,(material ht).sym,init base ht,press base,le_rfl,le_rfl,by norm_num⟩

end Rest

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T l r A B K R s δ ε γ σ L N E : ℝ} {ht : 0<T} {c : Cycle}
    {β : Plane → ℝ} {d : Beam ht 0 0 l β}
namespace Rest
variable (q : Resonance d (frames base 0) (grad base 0) (-c.ν))

/-- The covector `-c.ν = (-c.δ, -c.L)` of the first wave has squared Euclidean length `1`. -/
lemma minus_unit (c : Cycle) : sq (-c.ν) = 1 := by
  simpa [sq,pair] using c.unit

/-- The covector `-c.ν` of the first wave is not zero. -/
lemma minus_ne (c : Cycle) : -c.ν ≠ 0 := by
  intro i
  have h := minus_unit c
  rw [i] at h
  simp [sq,pair] at h

/-- The covector `-c.ν` has norm at most `1` in the sup norm of `ℝ × ℝ`. -/
lemma minus_norm (c : Cycle) : ‖-c.ν‖ ≤ 1 := by
  rw [norm_neg,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le ((abs_of_pos c.pos).le.trans c.le) ((abs_of_pos c.low).le.trans c.high)

include q
/-- Let `d` be a beam on `[0,T]` with constants `M = H = 0` over the parameter space `ℝ²` which is
in resonance (`Resonance`) with the fluid at rest and the covector `-c.ν`; this is the standing
hypothesis `q` of the lemmas below. Then the covector of every ray is constant: `d.vector p t =
-c.ν`. -/
lemma vector (p : Plane) (t : Time T) : d.vector p t = -c.ν := by
  have y : (atPath base 0 0 p t).k (-c.ν) = d.vector p t :=
    q.covec_eq (D base (net 0 0)) p t
  rw [rest,normal] at y
  exact y.symm

/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`, the squared length of
the wave vector (`mass`) is `1` on every ray at every time. -/
lemma mass (p : Plane) (t : Time T) : (d.ray p).mass t = 1 := by
  have y : (atPath base 0 0 p t).size (-c.ν) = (d.ray p).mass t :=
    q.mass_eq (D base (net 0 0)) p t
  rw [rest,Scene.size,normal,minus_unit] at y
  exact y.symm

/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`, the constant `β p` of
every ray vanishes: by `Resonance.beta_eq` it is the pitch `-(∇θ · n^⊥)` of the scene, and `∇θ =
0` at rest. -/
lemma level (p : Plane) : β p = 0 := by
  have y : (atPath base 0 0 p (start ht)).b (-c.ν) = β p :=
    q.beta_eq (D base (net 0 0)) p _
  rw [rest] at y
  simpa [Scene.b,stillScene,pair] using y.symm

/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`, the temperature
amplitude of every ray is constant: `d.amp p t = 1`. -/
lemma amplitude (p : Plane) (t : Time T) : d.amp p t = 1 := by
  have z : Step ht d.amp 0 := by
    intro x
    have y := (d.ray x).pulse.db
    have w : (d.ray x).quotient = 0 := by
      ext t
      change β x / _ = 0
      exact (congrArg (· / (d.ray x).mass t) (level q x)).trans (zero_div _)
    rw [w,zero_mul] at y
    exact y
  rw [z.time p t]
  exact (d.ray p).pulse.unit

/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`, the gain `e · amp ·
√mass` with `e = c.G` equals `c.G` on every ray at every time. -/
lemma gain (p : Plane) (t : Time T) : d.gain c.G p t = c.G := by
  rw [Beam.gain,amplitude q,mass q,Real.sqrt_one,mul_one,mul_one]

omit q in
/-- For the scene at rest, `Scene.rotation n = k · M k^⊥` (with `k = stillScene.k n`) vanishes for
every `n ∈ ℝ²`. -/
lemma rotation (n : Plane) : stillScene.rotation n = 0 := by
  rw [Scene.rotation,speed]
  simp [times,pair]

/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`, the pressure coefficient
`d.torque (frames base 0) (-c.ν) c.G` of the wave with amplitude `c.G` is nonpositive at every
parameter and time (it equals `-c.G c.L` there). In `Steps.lean` this gives the field `signed` of
the first `Sprout`. -/
lemma torque (p : Plane) (t : Time T) :
    d.torque (frames base 0) (-c.ν) c.G p t ≤ 0 := by
  have i := q.raw ((material ht).trueAt p t) c.G
  have h : (d.ray p).y t = -c.L := congrArg Prod.snd (vector q p t)
  have y := rest base p t
  unfold atPath at y
  rw [y,rotation,h,amplitude q,mul_one,mul_zero,sub_zero] at i
  exact i.le.trans (mul_nonpos_of_nonneg_of_nonpos c.magnitude.le (neg_nonpos.mpr c.low.le))

end Rest

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T l r A B K R s δ ε γ σ L N E : ℝ} {ht : 0<T} {c : Cycle}
    {β : Plane → ℝ} {d : Beam ht 0 0 l β}
namespace Rest
variable (q : Resonance d (frames base 0) (grad base 0) (-c.ν))

open Transverse.Positive

/-- Existence of the first beam: `Admission.prepare` for the fluid at rest, whose coefficients have
multiplier bound `1` at radius `1`. For `T > 0`, a cycle `c` and a radius `0 < s ≤ 1` such that `3 ·
Transverse.price T (constant (rayPrice T 1)) · (3 (s/1) arc 1) ≤ 1/2`, there is a beam `d` on
`[0,T]` with constants `M = H = 0`, size constant `rayPrice T 1` and pitch `inclination ht (grad
base 0) (-c.ν)`, which is in resonance with the fluid at rest and the covector `-c.ν` and satisfies
`d.Control s (arc 1) (s/1 * arc 1)`. -/
lemma launch (ht : 0<T) (c : Cycle) (p : 0<s) (h : s≤1)
    (k : 3*Transverse.price T (constant (rayPrice T 1))*(3*(s/1*arc 1)) ≤ 1/2) :
    ∃ d : Beam ht 0 0 (rayPrice T 1) (inclination ht (grad base 0) (-c.ν)),
      Resonance d (frames base 0) (grad base 0) (-c.ν) ∧
        d.Control s (arc 1) (s/1*arc 1) := by
  have w : |(pair (-c.ν) (-c.ν))⁻¹| ≤ 1 := by
    change |(sq (-c.ν))⁻¹| ≤ 1
    rw [minus_unit,inv_one,abs_one]
  exact (admission ht).prepare (minus_ne c) (material ht).stored (minus_norm c) w p h k

/-- The scene of the fluid at rest on the central trajectory is `stillScene` at every real time. -/
lemma plain (ht : 0<T) (t : ℝ) : track ht base 0 0 t = stillScene := rest base _ _

include q
/-- For a beam in resonance with the fluid at rest and the covector `-c.ν`: if the cycle `c` starts
at `c.t = 0` and `c.stop ≤ T`, then the central ray `d.path` with amplitude `e = c.G` satisfies
`After c` relative to the central scene at rest: it is transported by that scene, at time `c.t` it
has `A = 0`, `e |k| B = c.G` and unit covector `k/|k| = -c.ν`, and the bounds of `After` on `M` and
`g` hold because these vanish at rest. -/
lemma after (a : c.stop≤T) (y : c.t=0) : After c (track ht base 0 0) d.path c.G := by
  let w := start ht
  have i : (w:ℝ) = c.t := y.symm
  have k : d.path.length c.t = 1 := by
    rw [← i,d.path_length,mass q,Real.sqrt_one]
  have o := (d.path_k w).trans (vector q 0 w)
  rw [i] at o
  refine ⟨a,q.along (material ht),c.magnitude,y.symm ▸ d.path.initial,?_,?_,?_,?_,?_⟩
  · rw [← i,d.path_gain,gain q]
  · rw [k,div_one]
    exact congrArg Prod.fst o
  · rw [k,div_one]
    exact congrArg Prod.snd o
  · intro t _
    rw [plain,speed,norm_zero,mul_zero]
    exact mul_nonneg (pow_nonneg c.pos.le _) c.speed.le
  rw [plain,heat,norm_zero,mul_zero]
  exact mul_nonneg (pow_nonneg c.pos.le _) c.magnitude.le

/-- Dominance after the first insertion. For a beam in resonance with the fluid at rest and the
covector `-c.ν`, with `c.t = 0` and `c.stop ≤ T`: if a family of scenes `τ` has `M` and `g` within
`γ` of `gust d.path c.G t` and `liftHeat d.path c.G t` (the principal velocity and temperature
gradients of the wave, added to those at rest) for all `t ∈ [0,T]`, and `γ ≤ c.δ¹¹ c.g`, `γ ≤ c.δ¹¹
c.G`, then `τ` is `Dominant` for `c`. -/
lemma dominant (a : c.stop≤T) (y : c.t=0) (τ : ℝ → Scene)
    (u : ∀ t ∈ Icc 0 T, ‖(τ t).M-((track ht base 0 0 t).M+gust d.path c.G t)‖ ≤ γ ∧
    ‖(τ t).g-((track ht base 0 0 t).g+liftHeat d.path c.G t)‖ ≤ γ)
    (v : γ ≤ c.δ^11*c.g) (z : γ ≤ c.δ^11*c.G) : Dominant c τ := by
  refine Fitted.dominant (m:=d.path) (σ:=track ht base 0 0) (e:=c.G) (γ:=γ)
    ⟨after q a y,fun t b => (u t (c.time a b)).1,fun t b => (u t (c.time a b)).2,?_,?_⟩
  · intro t _
    rwa [plain,speed,norm_zero,zero_add]
  intro t _
  rwa [plain,heat,norm_zero,zero_add]

end Rest

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T l r A B K R s δ ε γ σ L N E : ℝ} {ht : 0<T} {c : Cycle}
    {β : Plane → ℝ} {d : Beam ht 0 0 l β}
namespace Rest
variable (q : Resonance d (frames base 0) (grad base 0) (-c.ν))

open Signal
/-- From material to Eulerian bounds: if the five entries `F, F_t, F_tt, DH, ∇θ` of a scene
have norm at most `A` (`Scene.Size A`), and `A ≤ D`, `2A² ≤ W`, then the scene satisfies
`RealSize D W`. -/
lemma ofSize {y : Scene} {D W : ℝ} (a : y.Size A) (b : A≤D) (j : 2*A*A ≤ W) :
    y.RealSize D W := by
  have o := (norm_nonneg _).trans a.flow
  have r : ∀ {x y : ℝ}, 0≤x → 0≤y → x≤A → y≤A → 2*x*y ≤ W :=
    fun _ n p q => (mul_le_mul (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤2)) q n
      (by positivity)).trans j
  exact ⟨a.flow.trans b,
    (spatial_norm _ _).trans (r (norm_nonneg _) (norm_nonneg _) a.vel a.flow),
    (spatial_norm _ _).trans (r (norm_nonneg _) (norm_nonneg _) a.net a.flow),
    (covec_norm _ _).trans (r (norm_nonneg _) (norm_nonneg _) a.flow a.heat)⟩

/-- `SeedFit c T r B R K δ E γ L σ s A₁ d₁ w₁`: the numerical conditions on the parameters under
which the first insertion, made on the fluid at rest with gain `c.G`, yields a station for the cycle
`c` with scene bounds `d₁`, `w₁` and Gevrey constant `A₁` at radius `s`. It is the last hypothesis
of `Rest.station`, the counterpart of `RepeatFit` for the first step; `T` is the final time, `γ` the
tolerance of the step, `r`, `B`, `R`, `K`, `δ`, `E` the constants of the insertion and `L`, `σ` the
slope constant and the zone tolerance of the `Sprout`. -/
structure SeedFit (c : Cycle) (T r B R K δ E γ L σ s A₁ d₁ w₁ : ℝ) : Prop where
  /-- The tolerance of the insertion is at most `c.δ¹¹ c.g`. -/
  tiny : γ≤c.δ^11*c.g
  /-- The tolerance of the insertion is at most `c.δ¹¹ c.G`. -/
  small : γ≤c.δ^11*c.G
  /-- The pressure cost `pressureCost G 0 T = 4G` at gain `G = c.G`, times the slope constant `L`,
  is at most `σ`. -/
  price : L*pressureCost c.G 0 T ≤ σ
  /-- The multiplier bound `principal B + discrepancy r R B K E δ 0` of the five coefficients of the
  new solution at the landing radius (`Signal.Arrival.stored`) is at most the frame bound `d₁`. -/
  frame : principal B + discrepancy r R B K E δ 0 ≤ d₁
  /-- The bound on `M`, `Q` and `g` satisfies `2 d₁² ≤ w₁`. -/
  speed : 2*d₁*d₁ ≤ w₁
  /-- The new Gevrey radius is positive. -/
  pos : 0<s
  /-- The new Gevrey radius is at most the landing radius `landing r K` of the insertion. -/
  rad : s ≤ landing r K
  /-- The energy `added r R B K δ` of the inserted wave and its correction, added to the zero energy
  of the rest state, is at most the new constant. -/
  nrg : 0+added r R B K δ ≤ A₁
  /-- The constant `Scene.rebuilt d₁ w₁ = d₁ + 4 w₁ d₁`, plus the multiplier bound `principal B +
  discrepancy r R B K E δ 0` of the new coefficients at the landing radius times the ratio `s /
  landing r K` of radii, is at most the new constant. -/
  cap : Scene.rebuilt d₁ w₁ + s/landing r K * (principal B + discrepancy r R B K E δ 0) ≤ A₁

/-- For the zero solution, `‖M‖ ≤ 0` at every parameter and time. -/
lemma noSpeed (p : Plane) (t : Time T) : ‖(atPath base 0 0 p t).M‖ ≤ 0 := by
  simp [rest,speed]

variable {S : Set Plane} {f : Field Plane T} {u v : Field (Plane × ℝ) T}
  {Q : Body (Plane × ℝ) T}
  {sh : Sprout d base {0} 0 0 (-c.ν) c.magnitude f u v S r A N 0 σ L}

/-- The first station. Let `go` be a completed insertion step with tolerance `γ` and new
displacement `Q` over `ℝ² × ℝ`, for a `Sprout` on the fluid at rest on `[0,T]` (periods `{0}`, mesh
exponent `0`) with covector `-c.ν`, amplitude `c.G`, zone tolerance `σ` and slope constant `L`, for
a cycle with `c.t = 0` and `c.stop ≤ T`. If `4γ ≤ m₁`, `2σ + 4γ ≤ h₁` and `SeedFit` holds, then the
new temperature and `Q` form a `Station` on `[0,T]` for `c` over the embedding `tower base (-c.ν)
δ`, with periods `nextPeriods {0}`, mesh exponent `1`, radius `s`, Gevrey constant `A₁` and bounds
`m₁`, `h₁`, `d₁`, `w₁`. This is the first step of the construction (used in `Steps.lean`). -/
theorem station (go : sh.StepMade B R K δ E ε γ Q) (a : c.stop≤T) (y : c.t=0)
    {m₁ h₁ d₁ w₁ A₁ : ℝ} (b : 0+4*γ ≤ m₁) (k : 0+2*σ+4*γ ≤ h₁)
    (i : SeedFit c T r B R K δ E γ L σ s A₁ d₁ w₁) :
    Station (tower base (-c.ν) δ) (nextPeriods {0}) ht 1 s A₁
      (Sprout.temp d base 0 0 (-c.ν) c.magnitude f u v δ) Q c m₁ h₁ d₁ w₁ := by
  have res := sh.ing.res
  have w := go.arrival
  have j := fun p t => w.stored.scene p t
  have z := fun p t => ofSize (j p t) i.frame (by
    have l := (norm_nonneg _).trans (j p t).flow
    exact (mul_le_mul (mul_le_mul_of_nonneg_left i.frame (by norm_num : (0:ℝ)≤2))
      i.frame l (mul_nonneg (by norm_num) (l.trans i.frame))).trans i.speed)
  have p := w.material (BodyEnergy.zero sh.base.pos) (Energy.zero sh.base.pos)
    i.pos i.rad i.nrg z i.cap
  refine ⟨p,a,dominant res a y _ (fun t h => go.coast t h) i.tiny i.small,
    fun p => (go.speed (init base ht) p).trans b,?_,z⟩
  exact fun p t => (go.pressure (fun t => (gain res 0 t).le) noSpeed (press base)
    i.price p t).mono k

end Rest

end
end BoussinesqWholePlane.Fiber
