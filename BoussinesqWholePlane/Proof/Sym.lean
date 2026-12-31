/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Choice

/-!
# Parity under central reflection and the stationary material label

Every object of the iteration is given a parity under the central reflection `p ↦ -p` of the whole
parameter space `P` (the physical plane together with all independent phases), implemented by
`Parity.rev`. This module proves that one stage of the construction preserves these parities and
that, along the physical family `x ↦ ι x`, the temperature keeps vanishing for `‖x‖ > 1`. It
formalizes the subsection "Parity and a stationary material label" of the companion (page 48 of
the PDF):

* the mask `f`, the profile `ψ` and its primitive `Ψ` may be replaced by their even, odd and even
  parts without losing any hypothesis (`sym_profile`, `sym_mask`, `sym_sprout`);
* for an odd displacement triple `X` and an odd temperature `θ` the coefficients `frames ι X`,
  `D ι (net θ X)` and `grad ι θ` are even, so the tone built from them is even (`even_tone`) and
  the trial `Signal` and its two defects are odd (`odd_sound`, `OddSignal.defect`,
  `OddSignal.error`);
* reflection of the physical variables is an isometry of `L²(ℝ²)` that preserves the gradient
  subspace, the solenoidal subspace `free` and its orthogonal complement (`swap_gradient`,
  `swap_free`, `swap_pressure`), so by uniqueness the projected Jacobi problem with even
  coefficients and odd right side has an odd solution (`odd_solve`);
* induction over the Newton steps and the pointwise limit make the next exact solution odd
  (`rounds_odd`, `output_odd`, `next_odd`);
* the invariant `Core` holds for the rest state and survives restriction in time and one stage of
  the construction (`rest`, `Core.cut_time`, `Core.more`).

## Main definitions

* `Parity.rev`, `Parity.rv`, `Parity.rb`, `Parity.rj`, `Parity.rm`, `Parity.rt`: the reflection
  `u ↦ u (-·)` on scalar fields and, componentwise, on vectors, bodies, jets, matrices and tensors.
* `Parity.avg`, `Parity.diff`: the even and odd parts of a field.
* `Parity.ClosedNeg`: a set closed under `p ↦ -p`.
* `Parity.EvenTone`, `Parity.OddSignal`: the parities of a `Tone` and of a `Signal`.
* `Parity.reflect`, `Parity.swapV`: reflection on `L²(ℝ²)` and on `L²(ℝ²; ℝ²)`.
* `Parity.Core`: the invariant carried through the iteration (oddness of `θ` and `X`, symmetric
  periods, and the temperature vanishing on `ι x` for `‖x‖ > 1`).

## Main results

* `Parity.sym_sprout`: symmetrizing the mask and the profile preserves `Sprout`.
* `Parity.odd_solve`: an odd right side gives an odd solution of the projected Jacobi problem.
* `Parity.next_odd`: the temperature and the exact solution produced by one stage are odd.
* `Parity.Core.more`: `Core` is preserved by one stage.
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

/-- Central reflection of a function on the parameter space: `rev u p = u (-p)`. All coordinates
of `P` are reversed, including the independent phases. A field is called even if `rev u = u` and
odd if `rev u = -u`. -/
def rev {Y : Type*} (u : P → Y) (p : P) := u (-p)

/-- The central reflection `p ↦ -p` of the normed space `P`, as a continuous linear map
(`-id`); `rev u` is `u` composed with it. -/
def inclusion (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Hom P P :=
  -ContinuousLinearMap.id ℝ P

/-- The reflection `inclusion P` has operator norm at most `1`. This is
`ContinuousLinearMap.norm_id_le` combined with `norm_neg`. -/
lemma inclusion_le : ‖inclusion P‖ ≤ 1 := by
  rw [inclusion,norm_neg]
  exact norm_id_le

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {u : P → Y}

/-- If `u : P → Y` is `C^∞`, so is its reflection `rev u`. -/
lemma reg_rev (a : Reg u) : Reg (rev u) :=
  a.comp (inclusion P).contDiff

/-- Reflection preserves the Gevrey bound with the same radius and size: `Bound r A u` gives
`Bound r A (rev u)`. -/
lemma bound_rev (a : Bound r A u) : Bound r A (rev u) :=
  a.restrict (inclusion P) a.rad (mul_le_of_le_one_right a.rad.le inclusion_le)

/-- Directional derivatives change sign under reflection: for `C^∞` `u` and `v : P`,
`column v (rev u) = -rev (column v u)`, i.e. `D(u(-·))(p) v = -Du(-p) v`. -/
lemma col_rev (a : Reg u) (v : P) : column v (rev u) = -rev (column v u) := by
  change column v (u ∘ inclusion P) = _
  rw [column_pull a]
  funext p
  exact map_neg (fderiv ℝ u (-p)) v

omit [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- If every element of `Γ` is a period of `u`, the same holds for `rev u` (no symmetry of `Γ` is
needed). -/
lemma repeats_rev (a : Repeats Γ u) : Repeats Γ (rev u) := by
  intro z hz p
  rw [rev,rev,← a z hz (-(p+z)),neg_add,neg_add_cancel_right]

end

omit [NormedSpace ℝ P] in
/-- If `g` is the time derivative of `f` (`Step ht f g`), then `rev g` is the time derivative of
`rev f`. -/
lemma step_rev (a : Step ht f g) : Step ht (rev f) (rev g) := fun p => a (-p)

/-- The even part of a field under reflection: `avg f p = (f p + f (-p)) / 2`. -/
def avg (f : Field P T) := (1/2:ℝ) • (f + rev f)
/-- The odd part of a field under reflection: `diff f p = (f p - f (-p)) / 2`. -/
def diff (f : Field P T) := (1/2:ℝ) • (f - rev f)

omit [NormedSpace ℝ P] in
/-- The even part is even: `rev (avg f) = avg f`. -/
lemma avg_even (f : Field P T) : rev (avg f) = avg f := by
  funext p
  simp only [rev,avg,Pi.smul_apply,Pi.add_apply,neg_neg,add_comm]

omit [NormedSpace ℝ P] in
/-- The odd part is odd: `rev (diff f) = -diff f`. -/
lemma diff_odd (f : Field P T) : rev (diff f) = -diff f := by
  funext p
  simp only [rev,diff,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,neg_neg,
    ← smul_neg,neg_sub]

/-- The even part keeps the Gevrey bound: `Bound r A f` gives `Bound r A (avg f)`. -/
lemma avg_bound (a : Bound r A f) : Bound r A (avg f) :=
  ((a.add (bound_rev a)).scale _).mono (by norm_num; linarith)

/-- The odd part keeps the Gevrey bound: `Bound r A f` gives `Bound r A (diff f)`. -/
lemma diff_bound (a : Bound r A f) : Bound r A (diff f) :=
  ((a.sub (bound_rev a)).scale _).mono (by norm_num; linarith)

omit [NormedSpace ℝ P] in
/-- If `f` is constant in time (`Step ht f 0`), so is its even part `avg f`. -/
lemma avg_step (a : Step ht f 0) : Step ht (avg f) 0 := by
  have z : Step ht (rev f) 0 := step_rev a
  simpa only [avg,zero_add,smul_zero] using (a.add z).scale (1/2:ℝ)

omit [NormedSpace ℝ P] in
/-- If `f` is constant in time (`Step ht f 0`), so is its odd part `diff f`. -/
lemma diff_step (a : Step ht f 0) : Step ht (diff f) 0 := by
  have z : Step ht (rev f) 0 := step_rev a
  simpa only [diff,sub_zero,smul_zero] using (a.sub z).scale (1/2:ℝ)

/-- For a `C^∞` field `u` on `P × ℝ`, the derivative in the new angle of the even part is the odd
part of the derivative: `dz (avg u) = diff (dz u)`. -/
lemma dz_avg (a : Reg u) : dz (avg u) = diff (dz u) := by
  unfold dz avg diff
  rw [col_smul _ _ (show Reg (u + rev u) from a.add (reg_rev a)),col_add _ a (reg_rev a),
    col_rev a,sub_eq_add_neg]

/-- For a `C^∞` field `u` on `P × ℝ`, the derivative in the new angle of the odd part is the even
part of the derivative: `dz (diff u) = avg (dz u)`. -/
lemma dz_diff (a : Reg u) : dz (diff u) = avg (dz u) := by
  unfold dz avg diff
  rw [col_smul _ _ (show Reg (u - rev u) from a.sub (reg_rev a)),col_sub _ a (reg_rev a),
    col_rev a,sub_neg_eq_add]

/-- A profile may be symmetrized: if `Profile Γ ht r B u v` (the profile `u` and its primitive `v`
in the new angle, with Gevrey bounds `B` at radius `r`, constant in time and `Γ × ℤ`-periodic),
then the odd part of `u` and the even part of `v` satisfy `Profile Γ ht r B (diff u) (avg v)` with
the same constants. -/
lemma sym_profile (a : Profile Γ ht r B u v) : Profile Γ ht r B (diff u) (avg v) where
  shape := diff_bound a.shape
  slope := by rw [dz_diff a.shape.smooth]; exact avg_bound a.slope
  integral := avg_bound a.integral
  primitive := by rw [dz_avg a.integral.smooth,a.primitive]
  fixed := diff_step a.fixed
  fixedI := avg_step a.fixedI
  per := (a.per.sub (repeats_rev a.per)).scale _
  perI := (a.perI.add (repeats_rev a.perI)).scale _

/-- The set `S ⊆ P` is closed under the central reflection: `p ∈ S` implies `-p ∈ S`. -/
def ClosedNeg (S : Set P) := ∀ p ∈ S, -p ∈ S

omit [NormedSpace ℝ P] in
/-- If the period set `Γ` is closed under negation, so is `nextPeriods Γ = Γ × ℤ`. -/
lemma next (b : ClosedNeg Γ) : ClosedNeg (nextPeriods Γ) := by
  intro p h
  refine ⟨b _ h.1,?_⟩
  obtain ⟨k,j⟩ := h.2
  exact ⟨-k,(Int.cast_neg k).trans (congrArg Neg.neg j)⟩

omit [NormedSpace ℝ P] in
/-- If `Γ` is closed under negation, so is `patchSet Γ r`, the set of points within distance `r`
of `Γ`, for every real `r`. -/
lemma patch (b : ClosedNeg Γ) (r : ℝ) : ClosedNeg (patchSet Γ r) := by
  rintro p ⟨w,i,j⟩
  exact ⟨-w,b _ i,by rw [neg_sub_neg,norm_sub_rev];exact j⟩

omit [NormedSpace ℝ P] in
/-- Pointwise value of the even part: `avg f p t = (f p t + f (-p) t) / 2`. -/
lemma avg_value (f : Field P T) (p : P) (t : Time T) :
    avg f p t = (1/2:ℝ)*(f p t+f (-p) t) := rfl

omit [NormedSpace ℝ P] in
/-- The even part of a mask is a mask: if `S` is closed under negation and `Mask S f` (`f`
vanishes outside `S`, takes values in `[0,1]` and equals `1` at the origin), then
`Mask S (avg f)`. -/
lemma sym_mask (b : ClosedNeg S) (a : Mask S f) : Mask S (avg f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p i
    have j : -p ∉ S := fun k => i (by simpa using b _ k)
    change (1/2:ℝ) • (f p + f (-p)) = 0
    rw [a.support p i,a.support _ j,zero_add,smul_zero]
  · intro p t
    rw [avg_value]
    linarith [a.nn p t,a.nn (-p) t]
  · intro p t
    rw [avg_value]
    linarith [a.le p t,a.le (-p) t]
  intro t
  rw [avg_value,neg_zero,a.one]
  norm_num

/-- The stage data may be symmetrized. If the set `S` is closed under negation and
`Sprout d ι Γ θ X n w f u v S r A N i σ L` holds for the mask `f`, the profile `u` and its primitive
`v`, then it also holds, with all other parameters unchanged, for the even part `avg f`, the odd
part `diff u` and the even part `avg v`. In particular the slope bounds on `dz u` and the
normalization `dz u = 1` at the origin survive, because `dz (diff u) = avg (dz u)`. -/
lemma sym_sprout {w : 0<e} {i : ℕ} {σ L : ℝ} (b : ClosedNeg S)
    (a : Sprout d ι Γ θ X n w f u v S r A N i σ L) :
    Sprout d ι Γ θ X n w (avg f) (diff u) (avg v) S r A N i σ L := by
  have j := a.ing
  have h := sym_mask b a.mask
  refine ⟨a.base,⟨j.res,j.dir,j.inv,j.ne,j.control,j.closed,j.nearby,j.gauge,h.support,
    avg_bound j.cut,avg_step j.steady,(j.repeats.add (repeats_rev j.repeats)).scale _,
    sym_profile j.profile⟩,h,a.tile,a.zone,a.nn,?_,?_,a.signed⟩
  · intro p t
    rw [dz_diff j.profile.shape.smooth,avg_value]
    have i := a.slope p t
    have k := a.slope (-p) t
    exact ⟨i.nn,by linarith [i.low,k.low],by linarith [i.high,k.high],i.small⟩
  intro t
  rw [dz_diff j.profile.shape.smooth,avg_value,neg_zero,a.axis]
  norm_num

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

/-- Reflection of a vector field: `rev` applied to both components. -/
def rv (x : Vec P T) := on2 rev x
/-- Reflection of a body (a triple of vector fields): `rv` applied to the three slots. -/
def rb (X : Body P T) := on3 rv X
/-- Reflection of a jet (a triple of scalar fields): `rev` applied to the three slots. -/
def rj (a : Jet P T) := on3 rev a
/-- Reflection of a matrix field: `rev` applied to the four entries. -/
def rm (F : Mat P T) := on2 rv F
/-- Reflection of a tensor (a triple of matrix fields): `rm` applied to the three slots. -/
def rt (J : Tensor P T) := on3 rm J

section
omit [NormedSpace ℝ P]
/-- Reflection of vector fields is additive: `rv (x + y) = rv x + rv y`. -/
lemma rv_add (x y : Vec P T) : rv (x+y) = rv x + rv y := rfl
/-- Reflection of vector fields commutes with subtraction: `rv (x - y) = rv x - rv y`. -/
lemma rv_sub (x y : Vec P T) : rv (x-y) = rv x - rv y := rfl
/-- Reflection of vector fields commutes with negation: `rv (-x) = -rv x`. -/
lemma rv_neg (x : Vec P T) : rv (-x) = -rv x := rfl
/-- Reflection of vector fields commutes with real scalars: `rv (c • x) = c • rv x`. -/
lemma rv_smul (c : ℝ) (x : Vec P T) : rv (c • x) = c • rv x := rfl
/-- Reflection of bodies is additive: `rb (X + Y) = rb X + rb Y`. -/
lemma rb_add (X Y : Body P T) : rb (X+Y) = rb X + rb Y := rfl
/-- Reflection of bodies commutes with subtraction: `rb (X - Y) = rb X - rb Y`. -/
lemma rb_sub (X Y : Body P T) : rb (X-Y) = rb X - rb Y := rfl
/-- Reflection of bodies commutes with negation: `rb (-X) = -rb X`. -/
lemma rb_neg (X : Body P T) : rb (-X) = -rb X := rfl
/-- Reflection of bodies commutes with real scalars: `rb (c • X) = c • rb X`. -/
lemma rb_smul (c : ℝ) (X : Body P T) : rb (c • X) = c • rb X := rfl
/-- Reflection commutes with the product of a matrix field and a vector field:
`rv (times F x) = times (rm F) (rv x)`. -/
lemma rv_times (F : Mat P T) (x : Vec P T) : rv (times F x) = times (rm F) (rv x) := rfl
/-- Reflection commutes with the transpose of a matrix field: `rm (turn F) = turn (rm F)`. -/
lemma rm_turn (F : Mat P T) : rm (turn F) = turn (rm F) := rfl
/-- Reflection of the net force `net θ X = X'' - (0, θ)` (acceleration slot minus buoyancy):
`rv (net θ X) = net (rev θ) (rb X)`. -/
lemma rv_net (θ : Field P T) (X : Body P T) : rv (net θ X) = net (rev θ) (rb X) := rfl
/-- If the temperature `θ` and the body `X` are odd, then the net force `net θ X` is odd. -/
lemma rv_net_neg (b : rev θ = -θ) (i : rb X = -X) : rv (net θ X) = -net θ X := by
  rw [rv_net,b,i]
  change -X.2.2 - (0,-θ) = -(X.2.2 - (0,θ))
  rw [show ((0 : Field P T),-θ) = -(0,θ) from Prod.ext (neg_zero.symm) rfl,
    neg_sub_neg,neg_sub]

/-- The first slot (displacement) of an odd body is an odd vector field. -/
lemma rb_one (i : rb X = -X) : rv X.1 = -X.1 := congrArg Prod.fst i
/-- The second slot (velocity) of an odd body is an odd vector field. -/
lemma rb_two (i : rb X = -X) : rv X.2.1 = -X.2.1 :=
  congrArg Prod.fst (congrArg Prod.snd i)
/-- The third slot (acceleration) of an odd body is an odd vector field. -/
lemma rb_three (i : rb X = -X) : rv X.2.2 = -X.2.2 :=
  congrArg Prod.snd (congrArg Prod.snd i)

/-- The first component of an odd vector field is an odd scalar field. -/
lemma rise (a : rv x = -x) : rev x.1 = -x.1 := congrArg Prod.fst a
/-- The second component of an odd vector field is an odd scalar field. -/
lemma fall (a : rv x = -x) : rev x.2 = -x.2 := congrArg Prod.snd a

omit [NormedAddCommGroup P]
/-- The matrix-vector product is odd in the vector: `times F (-x) = -times F x`. -/
lemma mirror_times (F : Mat P T) (x : Vec P T) : times F (-x) = -times F x := by
  simp only [times,pair,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add]
  rfl

/-- The Leibniz expression `acc F G L x y z = L x + 2 G y + F z` is odd in `(x, y, z)`:
`acc F G L (-x) (-y) (-z) = -acc F G L x y z`. -/
lemma mirror_acc (F G L : Mat P T) (x y z : Vec P T) :
    acc F G L (-x) (-y) (-z) = -acc F G L x y z := by
  simp only [acc,mirror_times,← neg_add]

/-- The Jacobi expression `jac F G L C x y z = Fᵀ (L x + 2 G y + F z) - Cᵀ (F x)` is odd in
`(x, y, z)`. -/
lemma mirror_jac (F G L C : Mat P T) (x y z : Vec P T) :
    jac F G L C (-x) (-y) (-z) = -jac F G L C x y z := by
  simp only [jac,mirror_acc,mirror_times,neg_sub_neg,neg_sub]

/-- The action of a tensor on a body (with its two time derivatives, `actOn`) is odd in the body:
`actOn J (-X) = -actOn J X`. -/
lemma mirror_act (J : Tensor P T) (X : Body P T) :
    actOn J (-X) = -actOn J X := by
  simp only [actOn,Prod.fst_neg,Prod.snd_neg,mirror_acc,mirror_times,← neg_add]
  rfl

/-- The Leibniz product of jets is odd in its first factor: `jetMul (-a) b = -jetMul a b`. -/
lemma mirror_mul_left (a b : Jet P T) : jetMul (-a) b = -jetMul a b := by
  simp only [jetMul,Prod.fst_neg,Prod.snd_neg,neg_mul,← neg_add]
  rfl

/-- The Leibniz product of jets is odd in its second factor: `jetMul a (-b) = -jetMul a b`. -/
lemma mirror_mul_right (a b : Jet P T) : jetMul a (-b) = -jetMul a b := by
  simp only [jetMul,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add]
  rfl

/-- Assembling two jets into a body commutes with negation: `rows (-a) (-b) = -rows a b`. -/
lemma mirror_rows (a b : Jet P T) : rows (-a) (-b) = -rows a b := rfl

/-- The Leibniz product of a jet with a body is odd in the body: `jetBy a (-X) = -jetBy a X`. -/
lemma mirror_by (a : Jet P T) (X : Body P T) : jetBy a (-X) = -jetBy a X := by
  change rows (jetMul a (-(parallel X))) (jetMul a (-(acrossRow X))) = _
  rw [mirror_mul_right,mirror_mul_right,mirror_rows]
  rfl
end

/-- Reflection anticommutes with directional derivatives, for an arbitrary field `f` and
direction `v : P`: `rev (column v f) = -column v (rev f)`. This is
`ContinuousLinearEquiv.comp_right_fderiv` specialized to `LinearIsometryEquiv.neg`. -/
lemma mirror_d (v : P) (f : Field P T) : rev (column v f) = -column v (rev f) := by
  let L := (LinearIsometryEquiv.neg ℝ (E:=P)).toContinuousLinearEquiv
  funext p
  change fderiv ℝ f (-p) v = -(fderiv ℝ (f ∘ L) p v)
  rw [L.comp_right_fderiv]
  change _ = -(fderiv ℝ f (-p) (-v))
  rw [map_neg,neg_neg]

/-- Every directional derivative of an odd field is even: `rev f = -f` gives
`rev (column v f) = column v f`. -/
lemma even_d (b : rev f = -f) (v : P) : rev (column v f) = column v f := by
  rw [mirror_d,b,col_neg,neg_neg]

/-- Every directional derivative of an even field is odd: `rev f = f` gives
`rev (column v f) = -column v f`. -/
lemma odd_d (b : rev f = f) (v : P) : rev (column v f) = -column v f := by
  rw [mirror_d,b]

/-- The gradient along `ι` of an odd scalar field is an even vector field. -/
lemma even_grad (b : rev f = -f) (ι : Hom Plane P) : rv (grad ι f) = grad ι f :=
  Prod.ext (even_d b _) (even_d b _)
/-- The gradient along `ι` of an even scalar field is an odd vector field. -/
lemma odd_grad (b : rev f = f) (ι : Hom Plane P) : rv (grad ι f) = -grad ι f :=
  Prod.ext (odd_d b _) (odd_d b _)
/-- The Jacobian matrix `D ι x` of an odd vector field `x` is even. -/
lemma even_D (b : rv x = -x) (ι : Hom Plane P) : rm (D ι x) = D ι x :=
  Prod.ext (even_grad (rise b) _) (even_grad (fall b) _)
/-- The divergence `div ι x` of an odd vector field `x` is even. -/
lemma even_div (b : rv x = -x) (ι : Hom Plane P) : rev (div ι x) = div ι x :=
  congrArg₂ (· + ·) (even_d (rise b) _) (even_d (fall b) _)
/-- The deformation gradient `frame ι x = 1 + D ι x` of an odd displacement `x` is even. -/
lemma even_frame (b : rv x = -x) (ι : Hom Plane P) : rm (frame ι x) = frame ι x :=
  congrArg (unit + ·) (even_D b ι)
/-- For an odd body `X`, the deformation gradient with its two time derivatives,
`frames ι X = (1 + D X, D X', D X'')`, is even. -/
lemma even_frames (b : rb X = -X) (ι : Hom Plane P) : rt (frames ι X) = frames ι X :=
  Prod.ext (even_frame (rb_one b) ι)
    (Prod.ext (even_D (rb_two b) ι) (even_D (rb_three b) ι))

/-- For an odd body `X`, the jet of divergences `jetDiv ι X` is even. -/
lemma even_jetDiv (b : rb X = -X) (ι : Hom Plane P) : rj (jetDiv ι X) = jetDiv ι X :=
  Prod.ext (even_div (rb_one b) ι)
    (Prod.ext (even_div (rb_two b) ι) (even_div (rb_three b) ι))

/-- For an odd jet `a` and a direction `v : P`, the jet of directional derivatives `jetCol v a` is
even. -/
lemma even_jetCol (b : rj a = -a) (v : P) : rj (jetCol v a) = jetCol v a :=
  Prod.ext (even_d (congrArg Prod.fst b) v)
    (Prod.ext (even_d (congrArg Prod.fst (congrArg Prod.snd b)) v)
      (even_d (congrArg Prod.snd (congrArg Prod.snd b)) v))

/-- For an odd body `X`, the quadratic flux with its two time derivatives, `jetFlux ι X` (first
slot `(X₁ ∂_y X₂, -(X₁ ∂_x X₂))`), is odd. -/
lemma odd_flux (b : rb X = -X) (ι : Hom Plane P) : rb (jetFlux ι X) = -jetFlux ι X := by
  have u : rj (parallel X) = -parallel X := congrArg parallel b
  have v : rj (acrossRow X) = -acrossRow X := congrArg acrossRow b
  change rows (jetMul (rj (parallel X)) (rj (jetCol (ι ey) (acrossRow X))))
    (-(jetMul (rj (parallel X)) (rj (jetCol (ι ex) (acrossRow X))))) = _
  rw [u,even_jetCol v,even_jetCol v,mirror_mul_left,mirror_mul_left,mirror_rows]
  rfl

/-- For an odd body `X`, the quadratic momentum error `newError ι X = (D X)ᵀ X''` is odd. -/
lemma odd_error (b : rb X = -X) (ι : Hom Plane P) : rv (newError ι X) = -newError ι X := by
  rw [newError,rv_times,rm_turn,even_D (rb_one b),rb_three b,mirror_times]

/-- If the bodies `U`, `W` and `Z` are odd, then the new area-defect flux
`newFlux ι U W Z = (div U) W - 𝒥(Z)` (with its two time derivatives) is odd. -/
lemma odd_next (b : rb U = -U) (w : rb W = -W) (z : rb Z = -Z) (ι : Hom Plane P) :
    rb (newFlux ι U W Z) = -newFlux ι U W Z := by
  change jetBy (rj (jetDiv ι U)) (rb W) - rb (jetFlux ι Z) = _
  rw [even_jetDiv b,w,odd_flux z,mirror_by,neg_sub_neg]
  rw [newFlux,neg_sub]

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

section
omit [NormedSpace ℝ P]

/-- If the tensor `J` is even, then `branch J n`, the tensor applied slotwise to the constant
vector `(-n₂, n₁)`, is an even body. -/
lemma even_branch (i : rt J = J) (n : Plane) : rb (branch J n) = branch J n :=
  congrArg (fun D => branch D n) i

/-- If the vector field `x` is even, then the scalar field `pitch x n = -(x · (-n₂, n₁))` is
even. -/
lemma even_pitch (i : rv x = x) (n : Plane) : rev (pitch x n) = pitch x n :=
  congrArg (fun v => pitch v n) i

/-- If the tensor `J` and the vector field `x` are even, then the coefficient jet
`pitchJet J x n` of the scalar transverse equation is even. -/
lemma even_coeff (i : rt J = J) (j : rv x = x) (n : Plane) :
    rj (pitchJet J x n) = pitchJet J x n :=
  congrArg₂ polar (even_branch i n) (even_pitch j n)

/-- The solution of the scalar two-point problem inherits evenness. Let `D p` be a family of
transverse data whose coefficient triples are the values of a jet `a` (`(D p).a = encode a p` for
all `p`), and let `0 < T`. If `a` and the right side `f` are even, then the solution
`answer D f` of `ode a y = f` with the boundary conditions `Ends ht bc` is even, by uniqueness
(`answer_spec`). -/
lemma even_answer {bc : Bool} {D : P → Transverse.Datum T K bc}
    (u : ∀ p, (D p).a = encode a p) (i : rj a = a) (j : rev f = f) (ht : 0<T) :
    rj (answer D f) = answer D f := by
  obtain ⟨b,c,k⟩ := answer_spec ht u f
  apply k
  · exact Ends.of_domain ht fun p => b.domain (-p)
  have e : ode (rj a) (rj (answer D f)) = rev f := congrArg rev c
  rwa [i,j] at e

/-- Under `Resonance d J x n` with `J` and `x` even, `0 < e` and `f` even, the amplitude jet
`d.hit u f = (c, c', c'')` of the beam is even. Here `c` is the solution with zero initial data of
the scalar amplitude equation `ode d.coeff (c, c', c'') = d.horizontal * f`; under `Resonance` its
coefficients are `pitchJet J x n` and `d.horizontal` is the second component of the first slot of
`branch J n`, so both are even and `even_answer` applies. -/
lemma even_hit (q : Resonance d J x n) (i : rt J = J) (j : rv x = x)
    (u : 0<e) (b : rev f = f) : rj (d.hit u f) = d.hit u f := by
  have g : rev d.horizontal = d.horizontal := by
    rw [q.x]
    exact congrArg (fun Z => Z.1.2) (even_branch i n)
  exact even_answer (q.data u) (even_coeff i j n) (congrArg₂ (· * ·) g b) ht

/-- `EvenTone m` says that all four components of the tone `m` (the slowly varying data
`c`, `Y₀`, `h`, `α` of one inserted oscillation) are even under the central reflection of `P`. -/
structure EvenTone (m : Tone P T) : Prop where
  /-- The scalar amplitude jet `m.c = (c, c', c'')` is even. -/
  c : rj m.c = m.c
  /-- The displacement body `m.y = (Y₀, Y₀', Y₀'')` is even. -/
  y : rb m.y = m.y
  /-- The temperature amplitude `m.heat` (`h`) is even. -/
  heat : rev m.heat = m.heat
  /-- The scalar `m.force` (`α`, the coefficient of the carrier in the momentum relation) is
  even. -/
  force : rev m.force = m.force

/-- If the tensor `J`, the matrix `C`, the temperature amplitude `f` and the jet `a` are even,
then the tone `chord J C n f a` (amplitude jet `a`, displacement `jetBy a (branch J n)`,
temperature amplitude `f`, and the normal coefficient `normal J.1 C n f` of the resulting
traction) is even, for every `n`. -/
lemma even_chord (i : rt J = J) (j : rm C = C) (b : rev f = f) (h : rj a = a)
    (n : Plane) : EvenTone (chord J C n f a) := by
  have y : rb (jetBy a (branch J n)) = jetBy a (branch J n) :=
    congrArg₂ jetBy h (even_branch i n)
  refine ⟨h,y,b,?_⟩
  change normal (rm J.1) (rm C) n (rev f) (rb (jetBy a (branch J n))) =
    normal J.1 C n f (jetBy a (branch J n))
  have l : rm J.1 = J.1 := congrArg Prod.fst i
  rw [l,j,b,y]

/-- Under `Resonance d J x n` with `J`, `x` and `C` even, `0 < e` and an even field `f` (the
cutoff), the tone `tone d J C n u f` (the `chord` with temperature amplitude `e • f` and jet
`d.hit u (e • f)`) is even. -/
lemma even_tone (q : Resonance d J x n) (i : rt J = J) (j : rv x = x) (c : rm C = C)
    (u : 0<e) (b : rev f = f) : EvenTone (tone d J C n u f) := by
  have k : rev (e • f) = e • f := congrArg (e • ·) b
  exact even_chord i c k (even_hit q i j u k) n

/-- The parity of a signal `b` (the data of one inserted wave on `P × ℝ`) under the central
reflection of `P × ℝ`: its displacement and temperature profile are odd, its flux primitive `χ` and
pressure primitive `π` are even. Then both defects of the trial are odd (`OddSignal.defect`,
`OddSignal.error`), and so are the trial path and temperature over an odd background
(`OddSignal.path`, `OddSignal.temp`). -/
structure OddSignal (b : Signal P T) : Prop where
  /-- The wave displacement with its velocity and acceleration, `b.y`, is odd. -/
  y : rb b.y = -b.y
  /-- The temperature profile `b.heat` of the wave is odd. -/
  heat : rev b.heat = -b.heat
  /-- The flux primitive `b.flow` (`χ` with its two time derivatives, whose rotated gradient
  enters the flux defect `Signal.drift`) is even. -/
  flow : rj b.flow = b.flow
  /-- The pressure primitive `b.press` (`π`, whose gradient is subtracted in the momentum defect
  `Signal.force`) is even. -/
  press : rev b.press = b.press

/-- For an even tone `m`, the jet `m.crossing` (the Leibniz product of the two components of
`m.y`) is even. -/
lemma even_crossing {m : Tone P T} (a : EvenTone m) : rj m.crossing = m.crossing :=
  congrArg (fun X => jetMul (parallel X) (acrossRow X)) a.y
/-- For an even tone `m`, the scalar `m.extra = m.y.1 · net m.heat m.y` is even. -/
lemma even_extra {m : Tone P T} (a : EvenTone m) : rev m.extra = m.extra :=
  congrArg₂ (fun (f : Field P T) (X : Body P T) => pair X.1 (net f X)) a.heat a.y

omit [NormedAddCommGroup P] in
/-- Multiplication of a body by a scalar field is odd in the scalar:
`veil (-f) X = -veil f X`. -/
lemma odd_veil (f : Field P T) (X : Body P T) : veil (-f) X = -veil f X := by
  simp only [veil,on3,byScalar,neg_mul]
  rfl

/-- An even tone `m` modulated by an odd profile `u` and an even primitive `v` (fields on
`P × ℝ`) gives an odd signal: `OddSignal (m.emit u v)`. -/
lemma odd_emit {m : Tone P T} (a : EvenTone m) (b : rev u = -u) (c : rev v = v) :
    OddSignal (m.emit u v) := by
  have h : rev (halfSq u) = halfSq u := by
    change halfSq (rev u) = _
    rw [b,halfSq,neg_mul_neg]
    rfl
  constructor
  · change veil (rev u) (upB (rb m.y)) = -veil u (upB m.y)
    rw [b,a.y,odd_veil]
  · change rev u * up (rev m.heat) = -(u*up m.heat)
    rw [b,a.heat,neg_mul]
  · change mark (rev v) (upJ (rj m.c)) - mark (rev (halfSq u)) (upJ (rj m.crossing)) = _
    rw [c,a.c,h,even_crossing a]
    rfl
  change rev v * up (rev m.force) + rev (halfSq u) * up (rev m.extra) = _
  rw [c,a.force,h,even_extra a]
  rfl

end

/-- The trial signal of a stage is odd. Assume `Resonance d (frames ι X) (grad ι θ) n`, an odd
temperature `θ`, an odd body `X`, `0 < e`, an even field `f` (the cutoff), an odd profile `u`
and an even primitive `v` on `P × ℝ`. Then `OddSignal (sound d ι θ X n w f u v)`: the coefficients
`frames ι X`, `grad ι θ` and `D ι (net θ X)` are even, so the tone is even (`even_tone`) and
`odd_emit` applies. -/
lemma odd_sound (q : Resonance d (frames ι X) (grad ι θ) n) (k : rev θ = -θ)
    (i : rb X = -X) (w : 0<e) (a : rev f = f) (b : rev u = -u) (c : rev v = v) :
    OddSignal (sound d ι θ X n w f u v) :=
  odd_emit (even_tone q (even_frames i ι) (even_grad k ι) (even_D (rv_net_neg k i) ι) w a) b c

/-- The rotated gradient `stream ι f = (-∂_y f, ∂_x f)` of an even scalar field `f` is odd. -/
lemma odd_stream (b : rev f = f) (ι : Hom Plane P) : rv (stream ι f) = -stream ι f := by
  change perp (rv (grad ι f)) = _
  rw [odd_grad b]
  rfl

/-- For an even jet `a`, the body `coil ι a` of rotated gradients of its three slots is odd. -/
lemma odd_coil (b : rj a = a) (ι : Hom Plane P) : rb (coil ι a) = -coil ι a :=
  Prod.ext (odd_stream (congrArg Prod.fst b) ι)
    (Prod.ext (odd_stream (congrArg Prod.fst (congrArg Prod.snd b)) ι)
      (odd_stream (congrArg Prod.snd (congrArg Prod.snd b)) ι))

namespace OddSignal
variable {b : Signal P T} (j : OddSignal b)
include j

omit [NormedSpace ℝ P] in
/-- For an odd signal `b` and an odd body `X`, the trial path `b.path X δ = X + δ b.y` (with `X`
lifted to `P × ℝ`) is odd, for every real `δ`. -/
lemma path (i : rb X = -X) (δ : ℝ) : rb (b.path X δ) = -b.path X δ := by
  change upB (rb X) + δ • rb b.y = -(upB X + δ • b.y)
  rw [i,j.y,smul_neg,neg_add]
  rfl

omit [NormedSpace ℝ P] in
/-- For an odd signal `b` and an odd temperature `θ`, the new temperature
`b.temp θ δ = θ + δ b.heat` (with `θ` lifted to `P × ℝ`) is odd, for every real `δ`. -/
lemma temp (i : rev θ = -θ) (δ : ℝ) : rev (b.temp θ δ) = -b.temp θ δ := by
  change up (rev θ) + δ • rev b.heat = -(up θ + δ • b.heat)
  rw [i,j.heat,smul_neg,neg_add]
  rfl

/-- For an odd signal `b`, the area-defect flux `b.defect ι δ = δ² (coil b.flow - jetFlux b.y)`
(derivatives along `still ι`) is odd. -/
lemma defect (ι : Hom Plane P) (δ : ℝ) : rb (b.defect ι δ) = -b.defect ι δ := by
  rw [Signal.defect,Signal.drift,rb_smul,rb_sub,odd_coil j.flow,odd_flux j.y,
    neg_sub_neg,smul_sub,smul_sub,neg_sub]

/-- For an odd signal `b`, the momentum error
`b.error ι δ = δ² ((D b.y.1)ᵀ net b.heat b.y - grad b.press)` (derivatives along `still ι`) is
odd. -/
lemma error (ι : Hom Plane P) (δ : ℝ) : rv (b.error ι δ) = -b.error ι δ := by
  rw [Signal.error,Signal.force,rv_smul,rv_sub,rv_times,rm_turn,even_D (rb_one j.y),
    rv_net_neg j.heat j.y,mirror_times,odd_grad j.press,neg_sub_neg,smul_sub,smul_sub,neg_sub]

end OddSignal

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

/-- Reflection `u ↦ u (-·)` on `L²(ℝ²)`, as a continuous linear map; it is a linear isometry
because Lebesgue measure is invariant under `x ↦ -x`. -/
def reflect : Hom H H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : Plane => -x)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

/-- The class `reflect u` is represented by `x ↦ u (-x)`: the two agree almost everywhere. This
is `MeasureTheory.Lp.coeFn_compMeasurePreserving` specialized to `x ↦ -x`. -/
lemma reflect_ae (u : H) : ⇑(reflect u) =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

/-- If `u ∈ L²(ℝ²)` agrees almost everywhere with a function `f`, then `reflect u` agrees almost
everywhere with `x ↦ f (-x)`. -/
lemma reflect_eq {u : H} {f : Plane → ℝ} (h : ⇑u =ᵐ[volume] f) :
    ⇑(reflect u) =ᵐ[volume] fun x => f (-x) :=
  (reflect_ae u).trans
    (h.comp_tendsto (Measure.measurePreserving_neg volume).quasiMeasurePreserving.tendsto_ae)

/-- Reflection on `L²(ℝ²)` is an involution: `reflect (reflect u) = u`. -/
lemma reflect_twice (u : H) : reflect (reflect u) = u := by
  apply Lp.ext
  simpa only [neg_neg] using reflect_eq (reflect_ae u)

/-- Reflection intertwines opposite translations:
`reflect (shift (-a) u) = shift a (reflect u)`. -/
lemma reflect_shift (a : Plane) (u : H) : reflect (shift (-a) u) = shift a (reflect u) := by
  apply Lp.ext
  apply (reflect_eq (shift_ae (-a) u)).trans
  simpa only [neg_add] using (shift_eq a (reflect_ae u)).symm

/-- The reflection on `L²(ℝ²)` has operator norm at most `1`. This is `LinearIsometry.norm_map`
for `MeasureTheory.Lp.compMeasurePreservingₗᵢ` specialized to `x ↦ -x`. -/
lemma reflect_norm : ‖reflect‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (fun x : Plane => -x)
    (Measure.measurePreserving_neg volume)).norm_map u).le

/-- Reflection preserves the `L²(ℝ²)` inner product: `⟪reflect u, reflect v⟫ = ⟪u, v⟫`. This is
`LinearIsometry.inner_map_map` for `MeasureTheory.Lp.compMeasurePreservingₗᵢ` with `x ↦ -x`. -/
lemma reflect_pair (u v : H) : ⟪reflect u,reflect v⟫ = ⟪u,v⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (fun x : Plane => -x)
    (Measure.measurePreserving_neg volume)).inner_map_map u v

/-- Reflection is self-adjoint on `L²(ℝ²)`: `⟪reflect u, v⟫ = ⟪u, reflect v⟫`. -/
lemma reflect_swap (u v : H) : ⟪reflect u,v⟫ = ⟪u,reflect v⟫ := by
  simpa only [reflect_twice] using reflect_pair u (reflect v)

/-- Strong derivatives change sign under reflection: if `d` is the strong `L²` derivative of `u`
in the direction `a`, then `reflect d` is the strong derivative of `-reflect u` in the direction
`a`. -/
lemma reflect_along {u d : H} {a : Plane} (k : Along a u d) :
    Along a (-reflect u) (reflect d) := by
  have q := (reflect.hasFDerivAt.comp_hasDerivAt 0 k)
  have b : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' _).neg
  have p : HasDerivAt (⇑reflect ∘ (fun t : ℝ => shift (t • a) u))
      (reflect d) (-(0:ℝ)) := by simpa using q
  have h := (p.scomp (0:ℝ) b).neg
  simp only [Function.comp_def,neg_smul,reflect_shift,one_smul,neg_neg] at h
  simp only [Along,map_neg]
  exact h

/-- Reflection of the argument on `L²(ℝ²; ℝ²)`: `reflect` applied to both components (the vector
values are not reflected). -/
def swapV (u : HV) := vector (reflect u.fst) (reflect u.snd)

/-- The reflection `swapV` is self-adjoint on `L²(ℝ²; ℝ²)`: `⟪swapV u, v⟫ = ⟪u, swapV v⟫`. -/
lemma swap_pair (u v : HV) : ⟪swapV u,v⟫ = ⟪u,swapV v⟫ := by
  rw [dot,dot]
  simp only [swapV,vector_x,vector_y,reflect_swap]

/-- The gradient subspace is invariant under `swapV`: if `x` is the strong gradient of `u`, then
`swapV x` is the strong gradient of `-reflect u`. -/
lemma swap_gradient {x : HV} (i : x ∈ gradients) : swapV x ∈ gradients := by
  obtain ⟨u,a,b⟩ := i
  exact ⟨-reflect u,reflect_along a,reflect_along b⟩

/-- If a subspace `S` of `L²(ℝ²; ℝ²)` is invariant under `swapV`, so is its orthogonal complement
`Sᗮ`. -/
lemma swap_perp {S : Submodule ℝ HV} (h : ∀ {u}, u ∈ S → swapV u ∈ S)
    {x : HV} (i : x ∈ Sᗮ) : swapV x ∈ Sᗮ := by
  apply (S.mem_orthogonal' _).mpr
  intro y j
  rw [swap_pair]
  exact (S.mem_orthogonal' _).mp i _ (h j)

/-- The solenoidal subspace `free = gradientsᗮ` is invariant under the reflection `swapV`. -/
lemma swap_free {x : HV} (i : x ∈ free) : swapV x ∈ free := swap_perp swap_gradient i
/-- The orthogonal complement `freeᗮ` of the solenoidal subspace is invariant under `swapV`. -/
lemma swap_pressure {x : HV} (i : x ∈ freeᗮ) : swapV x ∈ freeᗮ := swap_perp swap_free i

/-- Reflection of a fiber restriction: if `u ∈ L²(ℝ²)` agrees almost everywhere with the
restriction `z ↦ f (-p + ι z) t` of the field `f` to the plane through `-p`, then `reflect u`
agrees almost everywhere with the restriction `z ↦ rev f (p + ι z) t` of `rev f` to the plane
through `p`. -/
lemma reflect_field {p : P} {u : H} (i : ⇑u =ᵐ[volume] fun z => f (-p+ι z) t) :
    ⇑(reflect u) =ᵐ[volume] fun z => rev f (p+ι z) t := by
  simpa only [rev,neg_add,map_neg] using reflect_eq i

/-- If the subspace `S` of `L²(ℝ²; ℝ²)` is invariant under `swapV` and every fiber restriction of
the vector field `x` is realized by an element of `S` (`Located ι S x`), then the same holds for
the reflected field: `Located ι S (rv x)`. -/
lemma reflect_located {S : Submodule ℝ HV} (h : ∀ {u}, u ∈ S → swapV u ∈ S)
    (i : Located ι S x) : Located ι S (rv x) := by
  intro p t
  obtain ⟨u,j,k⟩ := i (-p) t
  exact ⟨_,h j,Realizes.mk (reflect_field (f:=x.1) k.fst) (reflect_field (f:=x.2) k.snd)⟩

/-- Reflection preserves the energy bound with the same radius and size: `Energy ι r A f` gives
`Energy ι r A (rev f)`. -/
lemma reflect_energy (i : Energy ι r A f) : Energy ι r A (rev f) := by
  obtain ⟨u,b,j⟩ := i.rep
  refine ⟨(reg_rev i.smooth).continuous,_,(bound_rev b).contract (onPath (Time T) reflect)
    (onPath_bound _ _ reflect_norm),?_⟩
  intro t p
  exact reflect_field (f:=f) (t:=t) (p:=p) (j t (-p))

/-- Reflection preserves the energy bound of a vector field: `VectorBound ι r A x` gives
`VectorBound ι r A (rv x)`. -/
lemma reflect_vector (i : VectorBound ι r A x) : VectorBound ι r A (rv x) :=
  ⟨reflect_energy i.x,reflect_energy i.y⟩

/-- Reflection preserves the energy bound of a body: `BodyEnergy ι r A X` gives
`BodyEnergy ι r A (rb X)`. -/
lemma reflect_body (i : BodyEnergy ι r A X) : BodyEnergy ι r A (rb X) :=
  ⟨reflect_vector i.a,reflect_vector i.b,reflect_vector i.c⟩

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

omit [NormedSpace ℝ P] in
/-- Reflection commutes with the linearized momentum operator
`linear J C X = Fᵀ (F X)ₜₜ - Cᵀ F X`: `rv (linear J C X) = linear (rt J) (rm C) (rb X)`. -/
lemma reflect_linear (J : Tensor P T) (C : Mat P T) (X : Body P T) :
    rv (linear J C X) = linear (rt J) (rm C) (rb X) := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The linearized momentum operator is odd in the body: `linear J C (-X) = -linear J C X`. -/
lemma linear_neg (J : Tensor P T) (C : Mat P T) (X : Body P T) :
    linear J C (-X) = -linear J C X := mirror_jac _ _ _ _ _ _ _

/-- The projected Jacobi problem is invariant under reflection: if `X` solves
`Resolves ι ht J C x`, then `rb X` solves the problem with the reflected coefficients `rt J`,
`rm C` and the reflected right side `rv x`. -/
lemma reflect_resolves (j : Resolves ι ht J C x X) :
    Resolves ι ht (rt J) (rm C) (rv x) (rb X) := by
  refine ⟨⟨step_rev j.first.x,step_rev j.first.y⟩,
    ⟨step_rev j.second.x,step_rev j.second.y⟩,fun p => j.initial (-p),fun p => j.terminal (-p),
    reflect_located swap_free j.one,reflect_located swap_free j.two,
    reflect_located swap_free j.three,?_⟩
  exact reflect_located swap_pressure j.pressure

/-- Even coefficients and an odd right side give an odd solution. Assume `Stable ι r K B J C`,
an energy bound `VectorBound ι r A x` on the right side, `J` and `C` even and `x` odd. If `X`
solves the projected Jacobi problem `Resolves ι ht J C x` and has some finite energy bound, then
`X` is odd. Both `rb X` and `-X` solve the problem with right side `-x`, so they agree by
uniqueness (`Stable.unicity`). -/
lemma odd_solve (h : Stable ι r K B J C) (v : VectorBound ι r A x)
    (a : rt J = J) (b : rm C = C) (c : rv x = -x)
    (i : Resolves ι ht J C x X) (q : FiniteBody ι X) : rb X = -X := by
  have u := reflect_resolves i
  rw [a,b,c] at u
  have z := i.scale (-1:ℝ)
  rw [neg_one_smul,neg_one_smul] at z
  have e := Stable.bound h v i q
  exact Stable.unicity h v.neg u z (reflect_body e) ⟨_,_,e.neg⟩

/-- If the temperature `θ`, the bodies `X`, `U` and the momentum error `E` are odd, then the
forcing `rhs ι θ X U E = -E - 𝓛 U` of the Newton step is odd. -/
lemma odd_source (k : rev θ = -θ) (i : rb X = -X) (j : rb U = -U)
    (l : rv E = -E) (ι : Hom Plane P) : rv (rhs ι θ X U E) = -rhs ι θ X U E := by
  rw [rhs,rv_sub,rv_neg,l,reflect_linear,even_frames i,even_D (rv_net_neg k i),j,
    linear_neg,neg_sub_neg,neg_sub]

/-- The linear solve of a Newton step preserves oddness. Assume `Prepared ι r K B θ X` and
`Errors ι r e U E`, with `θ`, `X`, `U` and `E` odd. If `TraceStep ι ht θ X U E W`, then `W` is
odd. -/
lemma trace_odd (p : Prepared ι r K B θ X) (b : Errors ι r e U E)
    (k : rev θ = -θ) (i : rb X = -X) (j : rb U = -U) (l : rv E = -E)
    (q : TraceStep ι ht θ X U E W) : rb W = -W := by
  obtain ⟨V,rfl,g,v⟩ := q
  have r := odd_solve (J:=frames ι X) p (b.rhs p) (even_frames i ι)
    (even_D (rv_net_neg k i) ι) (odd_source k i j l ι) g v
  rw [rb_add,j,r,neg_add]

/-- One Newton step preserves oddness. Assume `Prepared ι r K B θ X` and `Errors ι r e U E`, with
`θ`, `X`, `U` and `E` odd. If `Hop ι ht θ X U E Z U' E'`, then the correction `Z` and the new
defects `U'` and `E'` are odd. -/
lemma hop_odd {U' : Body P T} {E' : Vec P T}
    (p : Prepared ι r K B θ X) (b : Errors ι r e U E)
    (k : rev θ = -θ) (i : rb X = -X) (j : rb U = -U) (l : rv E = -E)
    (q : Hop ι ht θ X U E Z U' E') :
    rb Z = -Z ∧ rb U' = -U' ∧ rv E' = -E' := by
  obtain ⟨W,o,rfl,rfl,rfl⟩ := q
  have w := trace_odd p b k i j l o
  have z : rb (actOn (frames ι X) W) = -actOn (frames ι X) W := by
    change actOn (rt (frames ι X)) (rb W) = _
    rw [even_frames i,w,mirror_act]
  exact ⟨z,odd_next j w z ι,odd_error z ι⟩

/-- All Newton iterates are odd. Under the hypotheses `Dense` of the iteration `q`, if `θ`, the
trial `X`, the flux `U` and the momentum error `E` are odd, then for every `n` the cumulative
correction, the flux and the momentum error of the state `q.rounds n` are odd. -/
lemma rounds_odd {m : ℕ} (q : Dense ι Γ ht r K M e δ m θ X U E)
    (k : rev θ = -θ) (i : rb X = -X) (j : rb U = -U) (l : rv E = -E) (n : ℕ) :
    rb (q.rounds n).z = -(q.rounds n).z ∧
    rb (q.rounds n).u = -(q.rounds n).u ∧ rv (q.rounds n).err = -(q.rounds n).err := by
  induction n with
  | zero =>
    rw [q.rounds_zero,q.rounds_flux,q.rounds_error,neg_zero]
    exact ⟨rfl,j,l⟩
  | succ n ih =>
    have g : rb (X+(q.rounds n).z) = -(X+(q.rounds n).z) := by rw [rb_add,i,ih.1,neg_add]
    obtain ⟨u,h⟩ := hop_odd (q.prepared (q.rounds n)) (q.rounds n).errors k g ih.2.1 ih.2.2
      (q.rounds_hop n)
    rw [rb_sub,ih.1,neg_sub,sub_neg_eq_add,sub_eq_add_neg,add_comm] at u
    exact ⟨add_left_cancel u,h⟩

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

omit [NormedSpace ℝ P] in
/-- If the bodies `Y - X` and `X` are odd, then `Y` is odd. -/
lemma minus_from_gap (h : rb (Y-X) = -(Y-X)) (i : rb X = -X) : rb Y = -Y := by
  rw [rb_sub,i,neg_sub,sub_neg_eq_add,sub_eq_add_neg,add_comm] at h
  exact add_left_cancel h

omit [NormedSpace ℝ P] in
/-- A pointwise limit of odd fields is odd: if `w n p → f p` in `C([0,T], ℝ)` for every `p`
(`Point w f`) and every `w n` is odd, then `f` is odd. -/
lemma point_odd {w : ℕ → Field P T} (h : Point w f) (i : ∀ n, rev (w n) = -w n) :
    rev f = -f := by
  funext p
  exact tendsto_nhds_unique_of_eventuallyEq (h (-p)) (h p).neg
    (Eventually.of_forall fun n => congrFun (i n) p)

/-- A limit in energy of odd vector fields is odd: if `VectorBound ι r (a n) (x - v n)` for all
`n` with `a n → 0` and every `v n` is odd, then `x` is odd. -/
lemma limit_vec_odd {v : ℕ → Vec P T} {a : ℕ → ℝ} (s : Tendsto a atTop (𝓝 0))
    (h : ∀ n, VectorBound ι r (a n) (x-v n)) (i : ∀ n, rv (v n) = -v n) :
    rv x = -x :=
  Prod.ext
    (point_odd (Point.energy (f:=fun n => (v n).1) (x:=x.1) s fun n => (h n).x)
      fun n => rise (i n))
    (point_odd (Point.energy (f:=fun n => (v n).2) (x:=x.2) s fun n => (h n).y)
      fun n => fall (i n))

/-- A limit in energy of odd bodies is odd: if `BodyEnergy ι r (a n) (X - v n)` for all `n` with
`a n → 0` and every `v n` is odd, then `X` is odd. -/
lemma limit_body_odd {v : ℕ → Body P T} {a : ℕ → ℝ} (s : Tendsto a atTop (𝓝 0))
    (h : ∀ n, BodyEnergy ι r (a n) (X-v n)) (i : ∀ n, rb (v n) = -v n) :
    rb X = -X :=
  Prod.ext
    (limit_vec_odd (v:=fun n => (v n).1) (x:=X.1) s (fun n => (h n).a) fun n => rb_one (i n))
    (Prod.ext
      (limit_vec_odd (v:=fun n => (v n).2.1) (x:=X.2.1) s (fun n => (h n).b)
        fun n => rb_two (i n))
      (limit_vec_odd (v:=fun n => (v n).2.2) (x:=X.2.2) s (fun n => (h n).c)
        fun n => rb_three (i n)))

/-- The limit of the Newton iteration is odd. Under the hypotheses `Dense` of the iteration `q`
with `θ`, the trial `X`, the flux `U` and the momentum error `E` odd, if `Y - X` is an output of
the iteration (`q.Output (Y - X)`), then `Y` is odd. -/
lemma output_odd {m : ℕ} {q : Dense ι Γ ht r K M e δ m θ X U E}
    (k : rev θ = -θ) (i : rb X = -X) (j : rb U = -U) (l : rv E = -E)
    (z : q.Output (Y-X)) : rb Y = -Y :=
  minus_from_gap (limit_body_odd (v:=fun n => (q.rounds n).z) (q.speed_zero _) z.tail
    (fun n => (rounds_odd q k i j l n).1)) i

/-- One stage preserves oddness. Let `a` be the stage data `Sprout` for the temperature `θ` and
the body `X`, and let `q : a.StepMade B R K δ b ε γ Q` record a completed stage with exact
solution `Q` on `P × ℝ`. If `θ` and `X` are odd, the mask `f` is even, the profile `u` is odd and
its primitive `v` is even, then the new temperature `(sound d ι θ X n w f u v).temp θ δ` and the
new exact solution `Q` are odd under the central reflection of `P × ℝ`. -/
theorem next_odd {w : 0<e} {i : ℕ} {σ L R ε γ b : ℝ} {Q : Body (P × ℝ) T}
    {a : Sprout d ι Γ θ X n w f u v S r A N i σ L}
    (q : a.StepMade B R K δ b ε γ Q)
    (k : rev θ = -θ) (h : rb X = -X)
    (j : rev f = f) (l : rev u = -u) (c : rev v = v) :
    rev ((sound d ι θ X n w f u v).temp θ δ) = -(sound d ι θ X n w f u v).temp θ δ ∧
    rb Q = -Q := by
  have p := odd_sound a.ing.res k h w j l c
  exact ⟨p.temp k δ,output_odd (p.temp k δ) (p.path h δ) (p.defect ι δ) (p.error ι δ)
    q.arrival.correction⟩

omit [NormedSpace ℝ P] in
/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves oddness of a scalar field. -/
lemma cut_rev {T' : ℝ} (a : T'≤T) (h : rev f = -f) : rev (cut a f) = -cut a f := by
  funext p
  change cutLine a (f (-p)) = -cutLine a (f p)
  rw [show f (-p) = -f p from congrFun h p,map_neg]

omit [NormedSpace ℝ P] in
/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves oddness of a vector field. -/
lemma cut_rv {T' : ℝ} (a : T'≤T) (h : rv x = -x) : rv (cutV a x) = -cutV a x :=
  Prod.ext (cut_rev a (rise h)) (cut_rev a (fall h))

omit [NormedSpace ℝ P] in
/-- Restriction in time to `[0,T']`, `T' ≤ T`, preserves oddness of a body. -/
lemma cut_rb {T' : ℝ} (a : T'≤T) (h : rb X = -X) : rb (cutB a X) = -cutB a X :=
  Prod.ext (cut_rv a (rb_one h)) (Prod.ext (cut_rv a (rb_two h)) (cut_rv a (rb_three h)))

end Parity

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Parity

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}
  {Γ S : Set P} {f g h k θ : Field P T} {x y z w : Vec P T}
  {F G L C : Mat P T} {a b : Jet P T} {X Y Z U V W : Body P T}
  {J : Tensor P T} {E : Vec P T} {e M N : ℝ} {ρ : Clock T} {t : Time T}
  {u v : Field (P × ℝ) T} {n : Plane} {δ : ℝ}
  {H' l : ℝ} {β : P → ℝ} {d : Beam ht M H' l β}

/-- The invariant of the iteration behind the stationary material label, for an embedding `ι` of
the physical plane in the parameter space `P`, a period set `Γ`, a temperature `θ` and a
displacement triple `X`. It records the central symmetry (`Γ = -Γ`, `θ` and `X` odd under
`p ↦ -p`), that the periods stay away from the physical family (`‖x‖ ≤ ‖ι x - g‖` for every
period `g`; this holds for the identity embedding with `Γ = {0}` and passes to `tower ι n δ` with
`Γ × ℤ` because `P × ℝ` carries the sup norm, see `rest` and `Core.more`), and that along the
physical family `x ↦ ι x` the temperature vanishes for `‖x‖ > 1` (sup norm on `ℝ²`, so outside
the square `[-1,1]²`). -/
structure Core (ι : Hom Plane P) (Γ : Set P) (θ : Field P T) (X : Body P T) : Prop where
  /-- The period set `Γ` is closed under negation. -/
  periods : ClosedNeg Γ
  /-- The temperature `θ` is odd under the central reflection of `P`. -/
  heat : rev θ = -θ
  /-- The displacement triple `X` is odd under the central reflection of `P`. -/
  path : rb X = -X
  /-- The embedding does not bring a point of the plane closer to a period than it is to the
  origin: `‖x‖ ≤ ‖ι x - g‖` for every `x ∈ ℝ²` and every `g ∈ Γ`. -/
  lower : ∀ x : Plane, ∀ g ∈ Γ, ‖x‖ ≤ ‖ι x-g‖
  /-- On the physical family the temperature vanishes (at all times) outside the closed unit ball:
  `θ (ι x) = 0` whenever `‖x‖ > 1`. -/
  compact : ∀ x : Plane, 1<‖x‖ → θ (ι x) = 0

/-- The rest state satisfies `Core`: the zero temperature and zero displacement on the plane, with
the identity embedding `Rest.base` and the trivial period set `{0}`, for every `T`. -/
lemma rest (T : ℝ) : Core Rest.base {0} (0 : Field Plane T) 0 where
  periods := by rintro p (rfl : p=0); exact neg_zero
  heat := neg_zero.symm
  path := neg_zero.symm
  lower := by rintro x g (rfl : g=0); rw [sub_zero]; exact le_rfl
  compact := fun _ _ => rfl

/-- `Core` survives restriction in time: if `Core ι Γ θ X` and `T' ≤ T`, then
`Core ι Γ (cut h θ) (cutB h X)` for the restrictions to `[0,T']`. -/
lemma Core.cut_time {T' : ℝ} (a : Core ι Γ θ X) (h : T'≤T) :
    Core ι Γ (cut h θ) (cutB h X) where
  periods := a.periods
  heat := cut_rev h a.heat
  path := cut_rb h a.path
  lower := a.lower
  compact x i := by
    change cutLine h (θ (ι x)) = 0
    rw [a.compact x i,map_zero]

/-- Under `Core ι Γ θ X` (only the field `lower` is used), a field `f` that vanishes outside the
closed neighbourhood `patchSet Γ b` of the periods, with `b ≤ 1/4`, vanishes at `ι x` for every
`x ∈ ℝ²` with `‖x‖ > 1`: such a point is at distance more than `1` from every period. -/
lemma Core.outside {b : ℝ} (a : Core ι Γ θ X) (l : b ≤ 1/4)
    (h : Inside (patchSet Γ b) f) (x : Plane) (j : 1<‖x‖) : f (ι x) = 0 := by
  apply h
  rintro ⟨g,i,k⟩
  linarith [a.lower x g i]

/-- `Core` is preserved by one stage. Assume `Core ι Γ θ X`, stage data `sh : Sprout ...` whose
mask `f` is supported in `patchSet Γ y` with `y ≤ 1/4`, a completed stage
`q : sh.StepMade B R K δ b ε γ Q`, and `f` even, the profile `u` odd and its primitive `v` even.
Then `Core` holds for the extended embedding `tower ι n δ`, the periods `nextPeriods Γ = Γ × ℤ`,
the new temperature `(sound d ι θ X n w f u v).temp θ δ` and the new exact solution `Q`. The
temperature increment vanishes over `‖x‖ > 1` because the mask does (`Core.outside`). -/
lemma Core.more {w : 0<e} {i : ℕ} {σ L R ε γ b y : ℝ} {Q : Body (P × ℝ) T}
    {sh : Sprout d ι Γ θ X n w f u v (patchSet Γ y) r A N i σ L}
    (c : Core ι Γ θ X) (o : y≤1/4)
    (q : sh.StepMade B R K δ b ε γ Q)
    (j : rev f = f) (l : rev u = -u) (a : rev v = v) :
    Core (tower ι n δ) (nextPeriods Γ) ((sound d ι θ X n w f u v).temp θ δ) Q := by
  have k := next_odd q c.heat c.path j l a
  refine ⟨next c.periods,k.1,k.2,?_,?_⟩
  · intro x g h
    rw [Prod.norm_def]
    exact (c.lower x g.1 h.1).trans (le_max_left _ _)
  intro x h
  have b := c.outside o sh.mask.support x h
  change θ (ι x) + δ • (u (tower ι n δ x) * (e • f (ι x))) = 0
  rw [c.compact x h,b,smul_zero,mul_zero,smul_zero,add_zero]

end Parity

end
end BoussinesqWholePlane.Fiber
