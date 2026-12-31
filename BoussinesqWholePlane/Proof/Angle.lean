/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Footprint
import PDE.Analysis.Calculus.Periodic

/-!
# One more independent angle: lifts, angular averages, the exact primitive, tilted derivatives

The parameter space of the construction grows by one real coordinate each time a wave is added:
`P` becomes `P × ℝ` (with the maximum norm), the period set `Γ` becomes
`nextPeriods Γ = Γ × ℤ`, and the embedding `ι : ℝ² → P` of the physical plane becomes
`tower ι n δ : y ↦ (ι y, (n · y) / δ)` for a covector `n` and a wavelength parameter `δ`. Throughout
this module the last coordinate of `P × ℝ` is called the new angle and written `z`; fields are
maps `P → C([0,T], ℝ)` (`Field P T`), so time is carried in the target space.

The module provides the calculus in the new angle:

* lifting: `up f (p, z) = f p` makes a field on `P` independent of `z`, `low u p = u (p, 0)`
  restricts to `z = 0`; the size, regularity, periodicity, support, time-derivative and exactness
  predicates used in this module are transported along `up` (several also along `low`);
* averaging: for a continuous weight `w` on `[0,1]` with `|w| ≤ 1` (`Kernel`), the operator
  `Kernel.mix` sends `f` to `(p, z) ↦ ∫₀¹ w(s) f(p, z + s) ds`; it does not increase uniform
  Gevrey bounds and commutes with parameter derivatives, bounded linear maps and time
  integration;
* the period mean `mean f p = ∫₀¹ f(p, s) ds`, the oscillatory part `osc f = f - up (mean f)`,
  the mean-zero primitive `prim f` and the angular derivative `dz f = ∂f/∂z`, with the identity
  `dz (prim f) = osc f` for unit-periodic `f` (`dz_prim`, `dz_inverse`);
* the chain rules `δ ∇^{tower} u = (∂_z u) n + δ ∇^{still} u` and their vector and jet forms
  (`tower_grad`, `tower_D`, `tower_jet`), where `still ι : y ↦ (ι y, 0)` gives the derivative in
  the old variables.

## Main definitions

* `up`, `low`, `tube`, `pole`: lift, restriction, cylinder `S × ℝ` over a set, the unit vector
  `(0, 1)` of the new angle.
* `Kernel`, `Kernel.mix`, `evenK`, `rampK`: weighted averages over one period of the new angle.
* `mean`, `osc`, `prim`, `dz`, `vertical`: period mean, oscillatory part, mean-zero primitive,
  angular derivative, unit periodicity in the new angle.
* `carrier`, `tower`, `still`, `face`: the linear phase `y ↦ n · y`, the extended and the
  unextended embeddings of the plane, and the constant vector field `n`.

## Main results

* `Bound.mean`, `Bound.osc`, `Bound.prim`, `Fast.mean`, `Fast.osc`, `Fast.prim`: the mean has
  Gevrey bound `A`, the oscillatory part and the primitive have bound `2 * A`, at the same
  radius, also for weighted fields supported in a cylinder.
* `dz_prim`, `dz_inverse`: `prim` inverts `dz` on unit-periodic fields of zero mean.
* `ModeBound.average`, `ModeBound.center`: solving the transverse scalar equation with
  `z`-independent coefficients commutes with the period mean.
* `tower_grad`, `tower_D`, `tower_jet`: the exact chain rules for the extended embedding.
* `stream_located`, `potential_located`: the resulting divergence-free and gradient fields
  written in terms of `dz` and old derivatives.
* `Exact.up`: an exact solution on `P` lifts to one on `P × ℝ` for any last component of the
  embedding.

This formalizes the subsections "A family of physical planes" (page 12) and "Localized
coefficients and averaging in an angle" (page 16) of the
companion. -/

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

/-- The lift of `f : P → E` to `P × ℝ` that does not depend on the last coordinate (the new angle):
`up f (p, z) = f p`. -/
def up {P E : Type*} (f : P → E) (p : P × ℝ) := f p.1
/-- The restriction of `u : P × ℝ → E` to the slice where the new angle vanishes:
`low u p = u (p, 0)`. -/
def low {P E : Type*} (u : P × ℝ → E) (p : P) := u (p,0)
/-- The cylinder `S × ℝ ⊆ P × ℝ` over a set `S ⊆ P`, with no restriction on the new angle. -/
def tube (S : Set P) := S ×ˢ (univ : Set ℝ)
/-- The unit vector `(0, 1) ∈ P × ℝ` in the direction of the new angle. -/
def pole (P : Type) [Zero P] : P × ℝ := (0,1)

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {y₁ : P → Y} {y₂ : P × ℝ → Y}

/-- Precomposition with a bounded linear map of norm at most one preserves the positive-order Gevrey
bound: if `High r A y₁` for `y₁ : P → Y` and `L : R → P` is continuous linear with `‖L‖ ≤ 1`, then
`High r A (y₁ ∘ L)`. The derivative bound is Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_right` followed by
`ContinuousMultilinearMap.norm_compContinuousLinearMap_le`. -/
lemma High.pull {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (h : High r A y₁) (L : Hom R P) (k : ‖L‖ ≤ 1) : High r A (y₁ ∘ L) := by
  obtain ⟨a,b,c⟩ := h.jets
  refine ⟨h.rad,h.smooth.comp L.contDiff,a,?_,c⟩
  intro p n
  rw [L.iteratedFDeriv_comp_right h.smooth p (nat_infty n)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) k)).trans (b _ _)

/-- The lift keeps the uniform Gevrey bound: `Bound r A y₁` for `y₁ : P → Y` implies
`Bound r A (up y₁)` on `P × ℝ` (maximum norm), with the same radius and constant. -/
lemma Bound.up (h : Bound r A y₁) : Bound r A (Fiber.up y₁) :=
  h.restrict (fst ℝ P ℝ) h.rad (mul_le_of_le_one_right h.rad.le (norm_fst_le _ _ _))

/-- The lift keeps the positive-order Gevrey bound: `High r A y₁` implies `High r A (up y₁)` on
`P × ℝ`. -/
lemma High.up (h : High r A y₁) : High r A (Fiber.up y₁) :=
  h.pull (fst ℝ P ℝ) (norm_fst_le _ _ _)

/-- Restriction to the slice `z = 0` keeps the uniform Gevrey bound: `Bound r A y₂` for
`y₂ : P × ℝ → Y` implies `Bound r A (low y₂)`. -/
lemma Bound.low (h : Bound r A y₂) : Bound r A (Fiber.low y₂) := by
  apply h.restrict (inl ℝ P ℝ) h.rad
  apply mul_le_of_le_one_right h.rad.le
  apply opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p,(0 : ℝ))‖ ≤ _
  simp [Prod.norm_def]

/-- The lift `up y₁` of a `C^∞` map `y₁ : P → Y` is `C^∞` on `P × ℝ`. -/
lemma Reg.up (h : Reg y₁) : Reg (Fiber.up y₁) := h.comp contDiff_fst
/-- The restriction `low y₂` of a `C^∞` map `y₂ : P × ℝ → Y` to the slice `z = 0` is `C^∞` on
`P`. -/
lemma Reg.low (h : Reg y₂) : Reg (Fiber.low y₂) := h.comp (inl ℝ P ℝ).contDiff

/-- Chain rule for directional derivatives under a continuous linear substitution: for `y₁ : P → Y`
of class `C^∞`, `L : R → P` continuous linear and `v : R`, the derivative of `y₁ ∘ L` in the
direction `v` is the derivative of `y₁` in the direction `L v`, composed with `L`. This is
`fderiv_comp` specialized to a continuous linear inner map. -/
lemma column_pull {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (h : Reg y₁) (L : Hom R P) (v : R) : column v (y₁ ∘ L) = column (L v) y₁ ∘ L := by
  funext p
  unfold column
  rw [fderiv_comp p (h.differentiable (by simp) _) L.differentiableAt, L.fderiv]
  rfl

/-- For `y₁ : P → Y` of class `C^∞` and `v ∈ P × ℝ`, the derivative of the lift `up y₁` in the
direction `v` is the lift of the derivative of `y₁` in the direction of the first component
`v.1`. -/
lemma column_up (h : Reg y₁) (v : P × ℝ) : column v (up y₁) = up (column v.1 y₁) :=
  column_pull h (fst ℝ P ℝ) v

/-- For `y₂ : P × ℝ → Y` of class `C^∞` and `v ∈ P`, the derivative of the restriction `low y₂` in
the direction `v` is the restriction of the derivative of `y₂` in the direction `(v, 0)`. -/
lemma column_low (h : Reg y₂) (v : P) : column v (low y₂) = low (column (v,0) y₂) :=
  column_pull h (inl ℝ P ℝ) v

omit [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- If `y₁ : P → Y` is invariant under translation by every element of `Γ`, then its lift `up y₁` is
invariant under translation by every element of `nextPeriods Γ = Γ × ℤ`. -/
lemma Repeats.up (h : Repeats Γ y₁) : Repeats (nextPeriods Γ) (Fiber.up y₁) :=
  fun z i p => h z.1 i.1 p.1

omit [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
/-- If `y₂ : P × ℝ → Y` is invariant under translation by every element of `nextPeriods Γ = Γ × ℤ`,
then its restriction `low y₂` to `z = 0` is invariant under translation by every element of `Γ`. -/
lemma Repeats.low (h : Repeats (nextPeriods Γ) y₂) : Repeats Γ (Fiber.low y₂) := by
  intro z i p
  simpa [Fiber.low] using h (z,0) ⟨i,0,Int.cast_zero⟩ (p,0)

end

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

section
variable {R L : Type*} {Q : R → Prop} {J : L → Prop} {u₁ : Duo R} {u₂ : Triple R}

/-- Apply a map `f : R → L` to both components of a pair. -/
def on2 (f : R → L) (v : Duo R) : Duo L := (f v.1,f v.2)
/-- Apply a map `f : R → L` to the three components of a triple. -/
def on3 (f : R → L) (v : Triple R) : Triple L := (f v.1,f v.2.1,f v.2.2)
/-- Apply a map `f : R → L` to the four entries of a `2 × 2` array (a pair of pairs). -/
def on4 (f : R → L) : Quad R → Quad L := on2 (on2 f)

/-- If both components of the pair `u₁` satisfy `Q` and `f` sends every element satisfying `Q` to
one satisfying `J`, then both components of `on2 f u₁` satisfy `J`. -/
lemma Both.transform (h : Both Q u₁) (f : R → L) (e : ∀ {x}, Q x → J (f x)) :
    Both J (on2 f u₁) := ⟨e h.x,e h.y⟩

/-- If the three components of the triple `u₂` satisfy `Q` and `f` sends every element satisfying
`Q` to one satisfying `J`, then the three components of `on3 f u₂` satisfy `J`. -/
lemma Three.transform (h : Three Q u₂) (f : R → L) (e : ∀ {x}, Q x → J (f x)) :
    Three J (on3 f u₂) := ⟨e h.a,e h.b,e h.c⟩

/-- If both components of the pair `u₁` satisfy `Q` and `Q` implies `D`, then both components
satisfy `D`. -/
lemma Both.pass (h : Both Q u₁) {D : R → Prop} (e : ∀ {x}, Q x → D x) :
    Both D u₁ := ⟨e h.x,e h.y⟩
/-- If the three components of the triple `u₂` satisfy `Q` and `Q` implies `D`, then all three
satisfy `D`. -/
lemma Three.pass (h : Three Q u₂) {D : R → Prop} (e : ∀ {x}, Q x → D x) :
    Three D u₂ := ⟨e h.a,e h.b,e h.c⟩

end

/-- The lift of a vector field on `P` to `P × ℝ`: `up` applied to both components. -/
abbrev upV (x : Vec P T) := on2 up x
/-- The lift of a matrix field on `P` to `P × ℝ`: `up` applied to the four entries. -/
abbrev upM (F : Mat P T) := on4 up F
/-- The lift of a jet (a triple of scalar fields, typically a field and its first two time
derivatives) on `P` to `P × ℝ`: `up` applied to the three components. -/
abbrev upJ (a : Jet P T) := on3 up a
/-- The lift of a body (a triple of vector fields, typically displacement, velocity and
acceleration) on `P` to `P × ℝ`: `upV` applied to the three components. -/
abbrev upB (X : Body P T) := on3 upV X
/-- The lift of a triple of matrix fields on `P` to `P × ℝ`: `upM` applied to the three
components. -/
abbrev upT (J : Tensor P T) := on3 upM J

/-- The lift keeps the energy bound for any extension of the embedding: if `Energy ι r A f` (the
field `f` on `P` is continuous and its restrictions to the physical planes `y ↦ p + ι y` represent,
at every time, an `L²(ℝ²)`-valued family with Gevrey bound `A` at radius `r`) and `φ : ℝ² → ℝ` is
any continuous linear map, then `Energy (ι.prod φ) r A (up f)`, where
`ι.prod φ : y ↦ (ι y, φ y)`. -/
lemma Energy.up (h : Energy ι r A f) (φ : Hom Plane ℝ) :
    Energy (ι.prod φ) r A (Fiber.up f) := by
  obtain ⟨b,c,d⟩ := h.rep
  exact ⟨h.cont.comp continuous_fst, Fiber.up b,c.up,fun i p => d i p.1⟩

/-- The lift keeps the multiplier bound for any extension of the embedding: if `Mult ι r A f`
(uniform Gevrey bound `A` at radius `r`, and the profiles `y ↦ f (p + ι y) t` on the physical planes
are bounded continuous functions depending continuously on the time `t`) and `φ : ℝ² → ℝ` is
continuous linear, then `Mult (ι.prod φ) r A (up f)`. -/
lemma Mult.up (h : Mult ι r A f) (φ : Hom Plane ℝ) :
    Mult (ι.prod φ) r A (Fiber.up f) := by
  obtain ⟨w,b⟩ := h.path
  exact ⟨h.sup.up,Fiber.up w,fun p => b p.1⟩

/-- If, for every parameter and time, the physical vector field `y ↦ x (p + ι y) (t)` is almost
everywhere equal to an element of the subspace `σ` of `L²(ℝ²; ℝ²)`, then the same holds for the lift
`upV x` with the extended embedding `ι.prod φ`, for any continuous linear `φ : ℝ² → ℝ`. -/
lemma Located.up (h : Located ι σ x) (φ : Hom Plane ℝ) :
    Located (ι.prod φ) σ (upV x) := fun p => h p.1

/-- The lift of a localized weighted field: if `f` vanishes outside `S` and `f / ρ` has Gevrey bound
`A` at radius `r` (`Fast S ρ r A f`), then `up f` vanishes outside the cylinder `tube S` and has the
same weighted bound. -/
lemma Fast.up (h : Fast S ρ r A f) : Fast (tube S) ρ r A (Fiber.up f) :=
  ⟨fun p i => h.support p.1 (fun j => i ⟨j,mem_univ _⟩),h.bound.up⟩

/-- Restriction to `z = 0` of a localized weighted field: `Fast (tube S) ρ r A u` on `P × ℝ` implies
`Fast S ρ r A (low u)` on `P`. -/
lemma Fast.low (h : Fast (tube S) ρ r A u) : Fast S ρ r A (Fiber.low u) :=
  ⟨fun p i => h.support (p,0) (fun j => i j.1),h.bound.low⟩

omit [NormedSpace ℝ P] in
/-- The cylinder `tube S = S × ℝ` over a closed set `S ⊆ P` is closed in `P × ℝ`. This is
`IsClosed.prod` applied to `S` and `isClosed_univ`. -/
lemma tube_closed (h : IsClosed S) : IsClosed (tube S) := h.prod isClosed_univ

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If, at every parameter, `g` is the time derivative of `f` in integrated form
(`f p t - f p 0 = ∫₀ᵗ g p`, which is `Step ht f g`), then the same relation holds between the lifts
`up f` and `up g`. -/
lemma Step.up (a : Step ht f g) : Step ht (Fiber.up f) (Fiber.up g) := fun p => a p.1
/-- If `v` is the time derivative of `u` in integrated form at every point of `P × ℝ`
(`Step ht u v`), then the same relation holds between the restrictions `low u` and `low v` to
`z = 0`. -/
lemma Step.low (a : Step ht u v) : Step ht (Fiber.low u) (Fiber.low v) := fun p => a (p,0)
/-- If the field `f` on `P` vanishes at time `t` at every parameter, then so does its lift
`up f`. -/
lemma Gone.up (a : Gone f t) : Gone (Fiber.up f) t := fun p => a p.1
/-- If the field `u` on `P × ℝ` vanishes at time `t` at every parameter, then so does its
restriction `low u` to `z = 0`. -/
lemma Gone.low (a : Gone u t) : Gone (Fiber.low u) t := fun p => a (p,0)
/-- If both components of the vector field `x` on `P` vanish at time `t` at every parameter, then so
do those of its lift `upV x`. -/
lemma Vanishes.up (a : Vanishes x t) : Vanishes (upV x) t := fun p => a p.1

end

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

/-- A weight for averaging over one period of the new angle: a continuous function `w : ℝ → ℝ` with
`|w t| ≤ 1` for `t ∈ [0,1]`. Only the values on `[0,1]` are used. -/
structure Kernel where
  /-- The weight function. -/
  w : ℝ → ℝ
  /-- The weight is continuous on `ℝ`. -/
  cont : Continuous w
  /-- The weight is bounded by `1` in absolute value on `[0,1]`. -/
  norm : ∀ t ∈ Icc (0:ℝ) 1, ‖w t‖ ≤ 1

/-- The constant weight `w = 1`; `evenK.mix f (p, z) = ∫₀¹ f (p, z + s) ds` is the plain average
over one period. -/
def evenK : Kernel := ⟨fun _ => 1,continuous_const,by simp⟩
/-- The linear weight `w t = t`; `rampK.mix f (p, z) = ∫₀¹ s f (p, z + s) ds` is the average used to
build the primitive `prim`. -/
def rampK : Kernel := ⟨fun t => t,continuous_id,fun t h => by
  rw [Real.norm_of_nonneg h.1];exact h.2⟩

namespace Kernel
variable (k : Kernel)

/-- The weighted integral `∫₀¹ w(t) f(t) dt` of a continuous path `f : [0,1] → Y` in a real Banach
space `Y` (written with the constant extension of `f` to `ℝ`, which agrees with `f` on `[0,1]`). -/
def weigh (f : Path 1 Y) := ∫ t in (0:ℝ)..1, k.w t • Endpoint.extend zero_lt_one f t

omit [CompleteSpace Y] in
/-- For a continuous path `f : [0,1] → Y`, the integrand `t ↦ w(t) f(t)` of `Kernel.weigh` (with `f`
extended by constants) is interval integrable on `[0,1]`. -/
lemma int (f : Path 1 Y) : IntervalIntegrable
    (fun t => k.w t • Endpoint.extend zero_lt_one f t) volume 0 1 :=
  (k.cont.smul (extend_c _ _)).intervalIntegrable _ _

omit [CompleteSpace Y] in
/-- The weighted integral is bounded by the sup norm of the path: `‖∫₀¹ w(t) f(t) dt‖ ≤ 1 * ‖f‖` for
every continuous `f : [0,1] → Y`. This is `intervalIntegral.norm_integral_le_of_norm_le_const`
applied to the integrand of `Kernel.weigh`. -/
lemma bound (f : Path 1 Y) : ‖k.weigh f‖ ≤ 1*‖f‖ := by
  rw [weigh,one_mul]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖f‖) ?_).trans
  · simp
  intro t i
  rw [uIoc_of_le zero_le_one] at i
  have b : t ∈ Icc (0:ℝ) 1 := ⟨i.1.le,i.2⟩
  rw [norm_smul,Endpoint.extend_eq _ _ _ b]
  exact (mul_le_of_le_one_left (norm_nonneg _) (k.norm _ b)).trans (f.norm_coe_le_norm _)

/-- The weighted integral `f ↦ ∫₀¹ w(t) f(t) dt` as a bounded linear map from `C([0,1], Y)` (sup
norm) to the real Banach space `Y`. -/
def push (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    Hom (Path 1 Y) Y :=
  (show Path 1 Y →ₗ[ℝ] Y from {
    toFun := k.weigh
    map_add' := by
      intro f g
      rw [weigh,weigh,weigh,←intervalIntegral.integral_add (k.int f) (k.int g)]
      exact intervalIntegral.integral_congr (fun t _ => smul_add _ _ _)
    map_smul' := by
      intro c f
      change k.weigh (c • f) = c • k.weigh f
      rw [weigh,weigh,←intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr (fun t _ => smul_comm _ _ _) }).mkContinuous 1 k.bound

/-- The bounded linear map `Kernel.push` has operator norm at most `1`. -/
lemma cost : ‖k.push Y‖ ≤ 1 := opNorm_le_bound _ zero_le_one k.bound

/-- The weighted average over one period of the new angle: for `f : P × ℝ → Y` with `Y` a real
Banach space, `k.mix f p = ∫₀¹ w(s) f (p + (0, s)) ds`, again a function on `P × ℝ`. -/
def mix (f : P × ℝ → Y) (p : P × ℝ) := ∫ s in (0:ℝ)..1, k.w s • f (p+(0,s))

omit [NormedSpace ℝ P] [CompleteSpace Y] in
/-- For continuous `y₁ : P × ℝ → Y` and any point `p`, the integrand `s ↦ w(s) y₁ (p + (0, s))` of
`Kernel.mix` is interval integrable on `[0,1]`. -/
lemma mix_int (c : Continuous y₁) (p : P × ℝ) :
    IntervalIntegrable (fun s => k.w s • y₁ (p+(0,s))) volume 0 1 :=
  (k.cont.smul (c.comp (continuous_const.add
    (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _

end Kernel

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

/-- The family of one-period segments of a continuous map `y₁ : P × ℝ → Y`: `roll c p` is the path
`t ∈ [0,1] ↦ y₁ (p + (0, t))`, an element of `C([0,1], Y)`. -/
def roll (c : Continuous y₁) (p : P × ℝ) : Path 1 Y := ⟨fun t => y₁ (p+(0,t.val)),
  c.comp (continuous_const.add (continuous_const.prodMk continuous_subtypeVal))⟩

/-- The segment family keeps the uniform Gevrey bound: if `Bound r A y₁`, then `p ↦ roll _ p`, as a
map from `P × ℝ` into `C([0,1], Y)` with the sup norm, satisfies `Bound r A`. -/
lemma roll_bound (h : Bound r A y₁) : Bound r A (roll h.smooth.continuous) := by
  let Z : Time 1 → Hom (Path 1 Y) Y := ContinuousMap.evalCLM ℝ
  have s : Detect Z := ⟨fun f _ e a => (ContinuousMap.norm_le f e).mpr a⟩
  obtain ⟨b,i,j⟩ := h.jets
  let f (t : Time 1) (p : P × ℝ) := y₁ (p+(0,t.val))
  have m : Family f b := by
    refine ⟨envelope_nn' i,fun _ => h.smooth.comp (contDiff_id.add contDiff_const),?_⟩
    intro t p n
    unfold f
    rw [iteratedFDeriv_comp_add_right]
    exact i _ _
  exact s.lift m (fun _ _ => rfl) h.rad j

/-- Under `Bound r A y₁`, directional differentiation commutes with taking segments: the derivative
of `p ↦ roll _ p` in a direction `a ∈ P × ℝ` is the segment family of the directional derivative
`column a y₁`. -/
lemma roll_column (h : Bound r A y₁) (a : P × ℝ) :
    column a (roll h.smooth.continuous) = roll (column_smooth h.smooth a).continuous := by
  funext p
  apply ContinuousMap.ext
  intro t
  let Z : Hom (Path 1 Y) Y := ContinuousMap.evalCLM ℝ t
  have q := column_map (roll_bound h).smooth Z a
  rw [show ⇑Z ∘ roll h.smooth.continuous =
    (fun p => y₁ (p+(0,t.val))) from rfl] at q
  have v := congrFun q p
  unfold column at v
  rw [fderiv_comp_add_right] at v
  exact v.symm

namespace Kernel
variable (k : Kernel)

omit [NormedSpace ℝ P] in
/-- For continuous `y₁`, the average `k.mix y₁` is the bounded linear map `k.push Y` applied
pointwise to the segment family `roll c`. -/
lemma by_roll (c : Continuous y₁) : k.mix y₁ = ⇑(k.push Y) ∘ roll c := by
  funext p
  change _ = k.weigh (roll c p)
  apply intervalIntegral.integral_congr
  intro t i
  rw [uIcc_of_le zero_le_one] at i
  dsimp only
  rw [Endpoint.extend_eq _ _ _ i]
  rfl

/-- Weighted averaging in the new angle does not increase the uniform Gevrey bound: `Bound r A y₁`
implies `Bound r A (k.mix y₁)` for every kernel `k`, with the same radius and constant. -/
lemma transfer (h : Bound r A y₁) : Bound r A (k.mix y₁) := by
  rw [k.by_roll h.smooth.continuous]
  exact (roll_bound h).contract _ k.cost

/-- Under `Bound r A y₁`, weighted averaging commutes with every directional derivative:
`column a (k.mix y₁) = k.mix (column a y₁)` for `a ∈ P × ℝ`. -/
lemma col (h : Bound r A y₁) (a : P × ℝ) :
    column a (k.mix y₁) = k.mix (column a y₁) := by
  rw [k.by_roll h.smooth.continuous,column_map (roll_bound h).smooth,roll_column h,
    k.by_roll (column_smooth h.smooth a).continuous]

end Kernel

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

namespace Kernel
variable (k : Kernel)
omit [NormedSpace ℝ P] [CompleteSpace Y]

/-- Weighted averaging is additive on continuous maps: `k.mix (y₁ + y₂) = k.mix y₁ + k.mix y₂`.
This is `intervalIntegral.integral_add` specialized to the integrand of `Kernel.mix`. -/
lemma add (c : Continuous y₁) (d : Continuous y₂) :
    k.mix (y₁+y₂) = k.mix y₁ + k.mix y₂ := by
  funext p
  simp only [mix, Pi.add_apply,smul_add]
  exact intervalIntegral.integral_add (k.mix_int c p) (k.mix_int d p)

/-- Weighted averaging commutes with subtraction of continuous maps:
`k.mix (y₁ - y₂) = k.mix y₁ - k.mix y₂`. This is `intervalIntegral.integral_sub` specialized to
the integrand of `Kernel.mix`. -/
lemma sub (c : Continuous y₁) (d : Continuous y₂) :
    k.mix (y₁-y₂) = k.mix y₁ - k.mix y₂ := by
  funext p
  simp only [mix, Pi.sub_apply,smul_sub]
  exact intervalIntegral.integral_sub (k.mix_int c p) (k.mix_int d p)

/-- Weighted averaging commutes with bounded linear maps: for continuous `y₁ : P × ℝ → Y` and a
continuous linear `L : Y → Z` between real Banach spaces, `k.mix (L ∘ y₁) = L ∘ k.mix y₁`.
This is `ContinuousLinearMap.intervalIntegral_comp_comm` specialized to the integrand of
`Kernel.mix`. -/
lemma map [CompleteSpace Y] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (c : Continuous y₁) (L : Hom Y Z) : k.mix (⇑L ∘ y₁) = ⇑L ∘ k.mix y₁ := by
  funext p
  simp only [mix,Function.comp_apply,←L.intervalIntegral_comp_comm (k.mix_int c p),map_smul]

/-- The weighted average of the zero map is zero. -/
lemma zero : k.mix (0 : P × ℝ → Y) = 0 := by
  funext p
  simp [mix]

/-- If `y₁` is invariant under translation by every element of `nextPeriods Γ = Γ × ℤ`, then so is
its weighted average `k.mix y₁`. -/
lemma repeats (h : Repeats (nextPeriods Γ) y₁) :
    Repeats (nextPeriods Γ) (k.mix y₁) := by
  intro z i p
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [add_right_comm,h z i]

/-- If `y₁` vanishes outside the cylinder `tube S = S × ℝ`, then so does its weighted average
`k.mix y₁`. -/
lemma inside (h : Inside (tube S) y₁) : Inside (tube S) (k.mix y₁) := by
  intro p i
  have g : ∀ s : ℝ, y₁ (p+(0,s)) = 0 := fun _ => h _ (fun e =>
    i ⟨by simpa using e.1,mem_univ _⟩)
  simp [mix,g]

/-- Weighted averaging preserves the time-derivative relation: if `u`, `v` are continuous fields on
`P × ℝ` and `v` is the time derivative of `u` in integrated form (`Step ht u v`), then
`Step ht (k.mix u) (k.mix v)`. -/
lemma step (a : Step ht u v) (c : Continuous u) (d : Continuous v) :
    Step ht (k.mix u) (k.mix v) := by
  let Y : P × ℝ → Line T × Line T := fun p => (u p,v p)
  have e : Continuous Y := c.prodMk d
  intro p
  rw [Rate.iff_map]
  intro t
  have z : ⇑(endpointMap ht t) ∘ Y = 0 := funext fun q => Rate.iff_map.mp (a q) t
  have q : (k.mix u p,k.mix v p) = k.mix Y p := Prod.ext
    (congrFun (k.map e (fst ℝ _ _)) p) (congrFun (k.map e (snd ℝ _ _)) p)
  rw [q,← Function.comp_apply (f:=endpointMap ht t) (g:=k.mix Y),
    ← k.map e,z,k.zero,Pi.zero_apply]

/-- If the continuous field `u` on `P × ℝ` vanishes at time `t` at every parameter, then so does its
weighted average `k.mix u`. -/
lemma gone (a : Gone u t) (c : Continuous u) : Gone (k.mix u) t := by
  let L : Hom (Line T) ℝ := ContinuousMap.evalCLM ℝ t
  have e : ⇑L ∘ u = 0 := funext a
  intro p
  change (⇑L ∘ k.mix u) p = 0
  rw [← k.map c,e,k.zero,Pi.zero_apply]

end Kernel

/-- Weighted averaging preserves localized weighted bounds: if `u` vanishes outside `tube S` and
`u / ρ` has Gevrey bound `A` at radius `r`, then the same holds for `k.mix u`, for every kernel
`k`. -/
lemma Fast.mix (h : Fast (tube S) ρ r A u) (k : Kernel) : Fast (tube S) ρ r A (k.mix u) := by
  refine ⟨k.inside h.support,?_⟩
  rw [unweight, ← k.map h.reg.continuous]
  exact k.transfer h.bound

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

/-- The mean over one period of the new angle: `mean f p = ∫₀¹ f (p, s) ds`, a function on `P` with
values in the real Banach space `Y`. -/
def mean (f : P × ℝ → Y) (p : P) := ∫ s in (0:ℝ)..1, f (p,s)
/-- The oscillatory part in the new angle: `osc f = f - up (mean f)`, i.e.
`f (p, z) - ∫₀¹ f (p, s) ds`. -/
def osc (f : P × ℝ → Y) := f - up (mean f)
/-- The mean-zero primitive in the new angle: `prim f` is the oscillatory part of
`(p, z) ↦ ∫₀¹ s f (p, z + s) ds`. For unit-periodic `f` it satisfies `dz (prim f) = osc f`
(`dz_prim`) and has zero mean (`mean_prim`). -/
def prim (f : P × ℝ → Y) := osc (rampK.mix f)
/-- The derivative in the new angle: `dz f` is the directional derivative of `f : P × ℝ → Y` in the
direction `pole P = (0, 1)`. -/
def dz (f : P × ℝ → Y) := column (pole P) f
/-- Unit periodicity in the new angle: `f (p, z + 1) = f (p, z)` for all `p ∈ P` and `z ∈ ℝ`. -/
def vertical (f : P × ℝ → Y) := ∀ p z, f (p,z+1) = f (p,z)

omit [NormedSpace ℝ P] [NormedSpace ℝ Y] [NormedAddCommGroup Y] [CompleteSpace Y] in
/-- If `y₁` is invariant under translation by `nextPeriods Γ = Γ × ℤ` and `0 ∈ Γ`, then `y₁` is
unit-periodic in the new angle. -/
lemma Repeats.vertical (h : Repeats (nextPeriods Γ) y₁) (g : (0:P) ∈ Γ) :
    Fiber.vertical y₁ := by
  intro p z
  simpa using h (0,1) ⟨g,1,Int.cast_one⟩ (p,z)

section
omit [NormedSpace ℝ P] [CompleteSpace Y]

/-- The period mean is the plain average `evenK.mix f` restricted to `z = 0`. -/
lemma mean_via (f : P × ℝ → Y) : mean f = low (evenK.mix f) := by
  funext p
  simp [low,Kernel.mix,mean,evenK]

/-- For `y₁` unit-periodic in the new angle, the average over a period does not depend on where the
period starts: `∫₀¹ y₁ (p, z + s) ds = mean y₁ p`, i.e. `evenK.mix y₁ = up (mean y₁)`.
This is `Function.Periodic.intervalIntegral_add_eq` applied to `s ↦ y₁ (p, s)`. -/
lemma mean_periodic (h : vertical y₁) : evenK.mix y₁ = up (mean y₁) := by
  funext p
  let m := fun s : ℝ => y₁ (p.1,s)
  have q : Function.Periodic m 1 := h p.1
  have z := q.intervalIntegral_add_eq p.2 0
  rw [zero_add] at z
  simp only [Kernel.mix,evenK,one_smul,up,mean]
  have e (s : ℝ) : y₁ (p+(0,s)) = m (p.2+s) := congrArg y₁ (Prod.ext (add_zero _) rfl)
  simp only [e]
  rw [integral_comp_add_left,add_zero]
  exact z

/-- The period mean is additive on continuous maps: `mean (y₁ + y₂) = mean y₁ + mean y₂`. -/
lemma mean_add (c : Continuous y₁) (d : Continuous y₂) : mean (y₁+y₂) = mean y₁ + mean y₂ := by
  rw [mean_via,mean_via,mean_via,evenK.add c d]
  rfl

/-- The period mean commutes with subtraction of continuous maps:
`mean (y₁ - y₂) = mean y₁ - mean y₂`. -/
lemma mean_sub (c : Continuous y₁) (d : Continuous y₂) : mean (y₁-y₂) = mean y₁ - mean y₂ := by
  rw [mean_via,mean_via,mean_via,evenK.sub c d]
  rfl

omit [NormedAddCommGroup P] in
/-- The period mean commutes with multiplication by a real constant: `mean (c • f) = c • mean f`,
for every `f`. This is `intervalIntegral.integral_smul` specialized to `s ↦ f (p, s)`. -/
lemma mean_scale (c : ℝ) (f : P × ℝ → Y) : mean (c • f) = c • mean f := by
  funext p
  exact intervalIntegral.integral_smul c (fun s => f (p,s))

omit [NormedAddCommGroup P] in
/-- The period mean commutes with negation: `mean (-f) = -mean f`, for every `f`. -/
lemma mean_neg (f : P × ℝ → Y) : mean (-f) = -mean f := by
  simpa using mean_scale (-1) f

omit [NormedAddCommGroup P] in
/-- The period mean of the zero map is zero. -/
lemma mean_zero : mean (0 : P × ℝ → Y) = 0 := by
  funext p
  simp [mean]

/-- If `y₁` is invariant under translation by `nextPeriods Γ = Γ × ℤ`, then its period mean is
invariant under translation by `Γ`. -/
lemma Repeats.mean (a : Repeats (nextPeriods Γ) y₁) : Repeats Γ (Fiber.mean y₁) := by
  rw [mean_via];exact (evenK.repeats a).low

/-- If the field `u` on `P × ℝ` is invariant under translation by `nextPeriods Γ`, then so is its
oscillatory part `osc u`. -/
lemma Repeats.osc (a : Repeats (nextPeriods Γ) u) : Repeats (nextPeriods Γ) (Fiber.osc u) :=
  a.sub a.mean.up

/-- If the field `u` on `P × ℝ` is invariant under translation by `nextPeriods Γ`, then so is its
primitive `prim u`. -/
lemma Repeats.prim (a : Repeats (nextPeriods Γ) u) : Repeats (nextPeriods Γ) (Fiber.prim u) :=
  (rampK.repeats a).osc

end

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- The period mean of a lift is the original map: `mean (up f) = f` for every `f : P → Y`. -/
lemma mean_up (f : P → Y) : mean (up f) = f := by
  funext p
  simp [mean,up,intervalIntegral.integral_const]

/-- The period mean does not increase the uniform Gevrey bound: `Bound r A y₁` on `P × ℝ` implies
`Bound r A (mean y₁)` on `P`. -/
lemma Bound.mean (h : Bound r A y₁) : Bound r A (Fiber.mean y₁) := by
  rw [mean_via]; exact (evenK.transfer h).low

/-- The oscillatory part at most doubles the uniform Gevrey bound: `Bound r A y₁` implies
`Bound r (2 * A) (osc y₁)`. -/
lemma Bound.osc (h : Bound r A y₁) : Bound r (2*A) (Fiber.osc y₁) := by
  rw [two_mul];exact h.sub h.mean.up

/-- The mean-zero primitive at most doubles the uniform Gevrey bound: `Bound r A y₁` implies
`Bound r (2 * A) (prim y₁)`. -/
lemma Bound.prim (h : Bound r A y₁) : Bound r (2*A) (Fiber.prim y₁) :=
  (rampK.transfer h).osc

/-- Averaging rule for localized weighted fields: if `u` vanishes outside `tube S` and `u / ρ` has
Gevrey bound `A` at radius `r`, then `mean u` vanishes outside `S` and `mean u / ρ` has the same
bound. -/
lemma Fast.mean (h : Fast (tube S) ρ r A u) : Fast S ρ r A (Fiber.mean u) := by
  rw [mean_via];exact (h.mix evenK).low

/-- Averaging rule for localized weighted fields: if `Fast (tube S) ρ r A u`, then the oscillatory
part `osc u` vanishes outside `tube S` and has weighted Gevrey bound `2 * A` at the same radius. -/
lemma Fast.osc (h : Fast (tube S) ρ r A u) : Fast (tube S) ρ r (2*A) (Fiber.osc u) := by
  rw [two_mul];exact h.sub h.mean.up

/-- Averaging rule for localized weighted fields: if `Fast (tube S) ρ r A u`, then the primitive
`prim u` vanishes outside `tube S` and has weighted Gevrey bound `2 * A` at the same radius. -/
lemma Fast.prim (h : Fast (tube S) ρ r A u) : Fast (tube S) ρ r (2*A) (Fiber.prim u) :=
  (h.mix rampK).osc

/-- Under `Bound r A y₁`, the oscillatory part has zero period mean: `mean (osc y₁) = 0`. -/
lemma mean_osc (h : Bound r A y₁) : mean (osc y₁) = 0 := by
  rw [osc,mean_sub h.smooth.continuous h.mean.up.smooth.continuous,mean_up,sub_self]

/-- Under `Bound r A y₁`, the primitive has zero period mean: `mean (prim y₁) = 0`. -/
lemma mean_prim (h : Bound r A y₁) : mean (prim y₁) = 0 := mean_osc (rampK.transfer h)

/-- Under `Bound r A y₁`, the period mean commutes with derivatives in the old parameters: for
`a ∈ P`, `column a (mean y₁) = mean (column (a, 0) y₁)`. -/
lemma column_mean (h : Bound r A y₁) (a : P) :
    column a (mean y₁) = mean (column (a,0) y₁) := by
  rw [mean_via,mean_via,column_low (evenK.transfer h).smooth,evenK.col h]

/-- Under `Bound r A y₁`, the primitive commutes with derivatives in the old parameters: for
`a ∈ P`, `column (a, 0) (prim y₁) = prim (column (a, 0) y₁)`. -/
lemma prim_horizontal (h : Bound r A y₁) (a : P) :
    column (a,0) (prim y₁) = prim (column (a,0) y₁) := by
  have c := rampK.transfer h
  have k (p : P × ℝ) := fderiv_sub
    (c.smooth.differentiable (by simp) p) (c.mean.up.smooth.differentiable (by simp) p)
  have e : column (a,0) (osc (rampK.mix y₁)) = column (a,0) (rampK.mix y₁) -
      column (a,0) (up (mean (rampK.mix y₁))) := by
    funext p
    rw [column,osc,k]
    rfl
  rw [prim,e,column_up c.mean.smooth,column_mean c,rampK.col h]
  rfl

omit [CompleteSpace Y] in
/-- The angular derivative loses radius in the usual way: if `Bound r A y₁` and `0 < s < r`, then
`Bound s (tax r s * A) (dz y₁)`, where `tax r s = 4r / (r - s)²`. -/
lemma Bound.dz (h : Bound r A y₁) (hs : 0<s) (e : s<r) :
    Bound s (tax r s*A) (Fiber.dz y₁) := by
  have j : ‖pole P‖ ≤ 1 := by simp [pole,Prod.norm_def]
  simpa only [one_mul,Fiber.dz] using h.col _ hs e j

/-- The angular derivative of a localized weighted field: if `Fast (tube S) ρ r A u` with `S` closed
and `0 < s < r`, then `Fast (tube S) ρ s (tax r s * A) (dz u)`, where `tax r s = 4r / (r - s)²`. -/
lemma Fast.dz (h : Fast (tube S) ρ r A u) (l : IsClosed S) (hs : 0<s) (e : s<r) :
    Fast (tube S) ρ s (tax r s*A) (Fiber.dz u) := by
  have j : ‖pole P‖ ≤ 1 := by simp [pole,Prod.norm_def]
  simpa only [one_mul,Fiber.dz] using h.col (tube_closed l) _ hs e j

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {y₁ y₂ : P × ℝ → Y}
open intervalIntegral

section
omit [CompleteSpace Y]

/-- The angular derivative of the lift of a `C^∞` map `f : P → Y` vanishes: `dz (up f) = 0`. -/
lemma dz_up {f : P → Y} (h : Reg f) : dz (up f) = 0 := by
  rw [dz,column_up h]
  funext p
  change (fderiv ℝ f p.1) 0 = 0
  exact map_zero _

/-- The angular derivative commutes with subtraction of `C^∞` maps:
`dz (y₁ - y₂) = dz y₁ - dz y₂`. -/
lemma dz_sub (c : Reg y₁) (d : Reg y₂) : dz (y₁-y₂) = dz y₁ - dz y₂ := by
  funext p
  rw [dz,column,fderiv_sub (c.differentiable (by simp) p) (d.differentiable (by simp) p)]
  rfl

/-- The angular derivative is additive on `C^∞` maps: `dz (y₁ + y₂) = dz y₁ + dz y₂`. -/
lemma dz_add (c : Reg y₁) (d : Reg y₂) : dz (y₁+y₂) = dz y₁ + dz y₂ := by
  funext p
  rw [dz,column,fderiv_add (c.differentiable (by simp) p) (d.differentiable (by simp) p)]
  rfl

/-- For `y₁` of class `C^∞`, the function `z ↦ y₁ (p, z)` of one real variable has derivative
`dz y₁ (p, z)` at every `z`. -/
lemma dz_at (c : Reg y₁) (p : P) (z : ℝ) :
    HasDerivAt (fun z => y₁ (p,z)) (dz y₁ (p,z)) z :=
  ((c.differentiable (by simp)) (p,z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z p).prodMk (hasDerivAt_id' _))

/-- For `y₁` of class `C^∞` and a point `p ∈ P × ℝ`, the function `s ↦ y₁ (p + (0, s))` has
derivative `dz y₁ (p + (0, z))` at every `z`. -/
lemma dz_move (c : Reg y₁) (p : P × ℝ) (z : ℝ) :
    HasDerivAt (fun s => y₁ (p+(0,s))) (dz y₁ (p+(0,z))) z :=
  ((c.differentiable (by simp)) (p+(0,z))).hasFDerivAt.comp_hasDerivAt z
    (((hasDerivAt_const z (0:P)).prodMk (hasDerivAt_id' _)).const_add p)

/-- If `y₁` is invariant under translation by `nextPeriods Γ`, then so is its angular derivative
`dz y₁`. -/
lemma Repeats.dz (h : Repeats (nextPeriods Γ) y₁) :
    Repeats (nextPeriods Γ) (Fiber.dz y₁) := h.col _

end

/-- For `y₁` of class `C^∞` and unit-periodic in the new angle, the angular derivative has zero
period mean: `mean (dz y₁) = 0`. -/
lemma mean_dz (c : Reg y₁) (e : vertical y₁) : mean (dz y₁) = 0 := by
  funext p
  have d : Continuous (dz y₁) := (column_smooth c _).continuous
  change (∫ s in (0:ℝ)..1, dz y₁ (p,s)) = 0
  exact PDE.Analysis.integral_deriv_eq_zero_of_periodic (f:=fun z => y₁ (p,z))
    (fun z => dz_at c p z) (fun z => e p z)
    ((d.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

/-- Integration by parts over one period: for `y₁` of class `C^∞` and unit-periodic in the new
angle, `∫₀¹ s (dz y₁) (p, z + s) ds = y₁ (p, z) - mean y₁ p`, i.e. `rampK.mix (dz y₁) = osc y₁`.
This is `intervalIntegral.integral_smul_deriv_eq_deriv_smul` with `u s = s` and
`v s = y₁ (p + (0, s))`, combined with `mean_periodic`. -/
lemma ramp_dz (c : Reg y₁) (e : vertical y₁) : rampK.mix (dz y₁) = osc y₁ := by
  funext p
  have d : Continuous (dz y₁) := (column_smooth c _).continuous
  have q := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a:=0) (b:=1)
    (u:=fun z => z) (u':=fun _ => (1:ℝ)) (v:=fun s => y₁ (p+(0,s)))
    (v':=fun s => dz y₁ (p+(0,s))) (fun z _ => hasDerivAt_id' z) (fun z _ => dz_move c p z)
    (continuous_const.intervalIntegrable _ _)
    ((d.comp (continuous_const.add (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  have v : y₁ (p+(0,1)) = y₁ p := by
    obtain ⟨x,z⟩ := p
    simpa using e x z
  rw [v,one_smul,zero_smul,sub_zero] at q
  rw [osc,← mean_periodic e]
  exact q

/-- The primitive inverts the angular derivative up to the mean: if `Bound r A y₁` and `y₁` is
unit-periodic in the new angle, then `dz (prim y₁) = osc y₁`. -/
lemma dz_prim (h : Bound r A y₁) (e : vertical y₁) : dz (prim y₁) = osc y₁ := by
  have j := rampK.transfer h
  rw [prim,osc,dz_sub j.smooth j.mean.up.smooth,dz_up j.mean.smooth,sub_zero,
    dz,rampK.col h]
  exact ramp_dz h.smooth e

/-- If `Bound r A y₁`, `y₁` is unit-periodic in the new angle and has zero period mean, then
`dz (prim y₁) = y₁`. -/
lemma dz_inverse (h : Bound r A y₁) (e : vertical y₁) (z : mean y₁ = 0) :
    dz (prim y₁) = y₁ := by
  rw [dz_prim h e,osc,z]
  exact sub_zero _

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

omit [NormedSpace ℝ P]

/-- The weighted average `k.mix u` of a continuous field `u` on `P × ℝ` is continuous. -/
lemma Kernel.continuous_mix (k : Kernel) (c : Continuous u) : Continuous (k.mix u) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (p : P × ℝ) (s : ℝ) => k.w s • u (p+(0,s)))
    (show Continuous fun q : (P × ℝ) × ℝ => k.w q.2 • u (q.1+(0,q.2)) from
      (k.cont.comp continuous_snd).smul
        (c.comp (continuous_fst.add (continuous_const.prodMk continuous_snd)))) 0 1

/-- The period mean of a continuous field on `P × ℝ` is a continuous field on `P`. -/
lemma cont_mean (c : Continuous u) : Continuous (mean u) := by
  rw [mean_via]
  exact (evenK.continuous_mix c).comp (continuous_id.prodMk continuous_const)

/-- The oscillatory part of a continuous field on `P × ℝ` is continuous. -/
lemma cont_osc (c : Continuous u) : Continuous (osc u) := c.sub ((cont_mean c).comp continuous_fst)
/-- The primitive `prim u` of a continuous field `u` on `P × ℝ` is continuous. -/
lemma cont_prim (c : Continuous u) : Continuous (prim u) := cont_osc (rampK.continuous_mix c)

/-- The period mean preserves the time-derivative relation: if `u`, `v` are continuous fields on
`P × ℝ` with `Step ht u v` (`v` is the time derivative of `u` in integrated form), then
`Step ht (mean u) (mean v)`. -/
lemma Step.mean (h : Step ht u v) (c : Continuous u) (d : Continuous v) :
    Step ht (Fiber.mean u) (Fiber.mean v) := by
  rw [mean_via,mean_via]
  exact (evenK.step h c d).low

/-- The oscillatory part preserves the time-derivative relation: for continuous `u`, `v` with
`Step ht u v`, `Step ht (osc u) (osc v)`. -/
lemma Step.osc (h : Step ht u v) (c : Continuous u) (d : Continuous v) :
    Step ht (Fiber.osc u) (Fiber.osc v) := h.sub (h.mean c d).up

/-- The primitive preserves the time-derivative relation: for continuous `u`, `v` with
`Step ht u v`, `Step ht (prim u) (prim v)`. -/
lemma Step.prim (h : Step ht u v) (c : Continuous u) (d : Continuous v) :
    Step ht (Fiber.prim u) (Fiber.prim v) :=
  (rampK.step h c d).osc (rampK.continuous_mix c) (rampK.continuous_mix d)

section
variable [NormedSpace ℝ P]
/-- The angular derivative preserves the time-derivative relation: for `C^∞` fields `u`, `v` on
`P × ℝ` with `Step ht u v`, `Step ht (dz u) (dz v)`. -/
lemma Step.dz (h : Step ht u v) (c : Reg u) (d : Reg v) :
    Step ht (Fiber.dz u) (Fiber.dz v) := h.col c d _

end

/-- If the continuous field `u` on `P × ℝ` vanishes at time `t`, then so does its period mean. -/
lemma Gone.mean (h : Gone u t) (c : Continuous u) : Gone (Fiber.mean u) t := by
  rw [mean_via]; exact (evenK.gone h c).low

/-- If the continuous field `u` on `P × ℝ` vanishes at time `t`, then so does its oscillatory
part. -/
lemma Gone.osc (h : Gone u t) (c : Continuous u) : Gone (Fiber.osc u) t := h.sub (h.mean c).up

/-- If the continuous field `u` on `P × ℝ` vanishes at time `t`, then so does its primitive
`prim u`. -/
lemma Gone.prim (h : Gone u t) (c : Continuous u) : Gone (Fiber.prim u) t :=
  (rampK.gone h c).osc (rampK.continuous_mix c)

section
variable [NormedSpace ℝ P]
/-- If the `C^∞` field `u` on `P × ℝ` vanishes at time `t`, then so does its angular derivative
`dz u`. -/
lemma Gone.dz (h : Gone u t) (c : Reg u) : Gone (Fiber.dz u) t := h.col c _

end

/-- A factor independent of the new angle comes out of the period mean: for any field `f` on `P` and
continuous `u` on `P × ℝ`, `mean (up f * u) = f * mean u` (pointwise product in `C([0,T], ℝ)`). -/
lemma mean_mul_left (f : Field P T) (c : Continuous u) :
    mean (up f * u) = f * mean u := by
  funext p
  let L := ContinuousLinearMap.mul ℝ (Line T) (f p)
  exact L.intervalIntegral_comp_comm (f:=fun s => u (p,s))
    ((c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

/-- Right-hand version of `mean_mul_left`: `mean (u * up f) = mean u * f` for any field `f` on `P`
and continuous `u` on `P × ℝ`. -/
lemma mean_mul_right (f : Field P T) (c : Continuous u) :
    mean (u * up f) = mean u * f := by rw [mul_comm,mean_mul_left f c,mul_comm]

/-- A factor independent of the new angle comes out of the oscillatory part: for any field `f` on
`P` and continuous `u` on `P × ℝ`, `osc (up f * u) = up f * osc u`. -/
lemma osc_mul_left (f : Field P T) (c : Continuous u) :
    osc (up f * u) = up f * osc u := by
  rw [osc,mean_mul_left f c,osc,mul_sub]
  rfl

/-- Right-hand version of `osc_mul_left`: `osc (u * up f) = osc u * up f` for any field `f` on `P`
and continuous `u` on `P × ℝ`. -/
lemma osc_mul_right (f : Field P T) (c : Continuous u) :
    osc (u * up f) = osc u * up f := by rw [mul_comm,osc_mul_left f c,mul_comm]

/-- The oscillatory part commutes with subtraction of continuous fields:
`osc (u - v) = osc u - osc v`. -/
lemma osc_sub (c : Continuous u) (d : Continuous v) :
    osc (u-v) = osc u - osc v := by
  unfold osc
  rw [mean_sub c d,show up (mean u - mean v)= up (mean u)-up (mean v) from rfl]
  abel

/-- The primitive commutes with subtraction of continuous fields:
`prim (u - v) = prim u - prim v`. -/
lemma prim_sub (c : Continuous u) (d : Continuous v) :
    prim (u-v) = prim u - prim v := by
  rw [prim,rampK.sub c d,osc_sub (rampK.continuous_mix c) (rampK.continuous_mix d)]
  rfl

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
variable {bc : Bool} {U' : P → Transverse.Datum T K bc}

/-- The period mean of a jet on `P × ℝ`, taken in each of the three components; a jet on `P`. -/
abbrev meanJ (i : Jet (P × ℝ) T) : Jet P T := on3 mean i
/-- The period mean of a vector field on `P × ℝ`, taken in both components; a vector field on
`P`. -/
abbrev meanV (ξ : Vec (P × ℝ) T) : Vec P T := on2 mean ξ
/-- The period mean of a body (triple of vector fields) on `P × ℝ`, taken componentwise. -/
abbrev meanB (U : Body (P × ℝ) T) : Body P T := on3 meanV U
/-- The oscillatory part of a jet on `P × ℝ`, taken in each of the three components. -/
abbrev oscJ (i : Jet (P × ℝ) T) := on3 osc i
/-- The oscillatory part of a vector field on `P × ℝ`, taken in both components. -/
abbrev oscV (ξ : Vec (P × ℝ) T) := on2 osc ξ
/-- The oscillatory part of a body (triple of vector fields) on `P × ℝ`, taken componentwise. -/
abbrev oscB (U : Body (P × ℝ) T) := on3 oscV U
/-- The mean-zero primitive `prim` of a jet on `P × ℝ`, taken in each of the three components. -/
abbrev primJ (i : Jet (P × ℝ) T) := on3 prim i
/-- The angular derivative `dz` of a jet on `P × ℝ`, taken in each of the three components. -/
abbrev dzJ (i : Jet (P × ℝ) T) := on3 dz i
/-- The angular derivative `dz` of a vector field on `P × ℝ`, taken in both components. -/
abbrev dzV (ξ : Vec (P × ℝ) T) := on2 dz ξ
/-- The angular derivative `dz` of a body (triple of vector fields) on `P × ℝ`, taken
componentwise. -/
abbrev dzB (U : Body (P × ℝ) T) := on3 dzV U

/-- A positive-order Gevrey bound survives a decrease of the radius with the same constant:
`High r A f` and `0 < s ≤ r` imply `High s A f`. -/
lemma High.keep {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : P → Y}
    (h : High r A f) (c : 0<s) (d : s≤r) : High s A f :=
  (h.shrink c d).mono (mul_le_of_le_one_left h.nn ((div_le_one h.rad).mpr d))

/-- The hypotheses `ModeBound` of the parametrized transverse scalar problem (closed set `S`, data
`U'` whose coefficient jet `a` has positive-order Gevrey size `B` at radius `r` with `B` small, and
weights comparable to `ρ` within the factor `M` on `S`) are stable under decreasing the Gevrey
radius: `ModeBound S ρ r B M a U'` and `0 < s ≤ r` imply `ModeBound S ρ s B M a U'`. -/
lemma ModeBound.shrink (b : ModeBound S ρ r B M a U') (c : 0<s) (d : s≤r) :
    ModeBound S ρ s B M a U' :=
  { b with high := b.high.pass (fun e => e.keep c d) }

/-- The hypotheses `ModeBound` lift to one more angle: if they hold for the coefficient jet `a`, the
data `U'` and the closed set `S` on `P`, then they hold with the same constants for the lifted jet
`upJ a`, the lifted data `up U'` and the cylinder `tube S` on `P × ℝ`. -/
lemma ModeBound.up (b : ModeBound S ρ r B M a U') :
    ModeBound (tube S) ρ r B M (upJ a) (Fiber.up U') :=
  ⟨tube_closed b.closed,b.time,b.k,b.m,fun p => b.data p.1,⟨b.high.a.up,b.high.b.up,b.high.c.up⟩,
    b.small,fun p i => b.front p.1 i.1,fun p i => b.back p.1 i.1⟩

omit [NormedSpace ℝ P] in
/-- The period mean preserves the time structure and boundary conditions of a jet: if the jet `i` on
`P × ℝ` has continuous components and satisfies `Ends ht bc i` (each component is the time
derivative of the previous one, the first vanishes at time `0`, and either the first vanishes at
time `T` when `bc` is true or the second vanishes at time `0` when `bc` is false), then
`Ends ht bc (meanJ i)`. -/
lemma Ends.mean (h : Ends ht bc i) (c : Three Continuous i) :
    Ends ht bc (meanJ i) := by
  refine ⟨⟨h.run.pos.mean c.a c.b,h.run.vel.mean c.b c.c⟩,h.init.mean c.a,?_⟩
  have m := h.other
  cases bc
  · exact Gone.mean m c.b
  · exact Gone.mean m c.a

omit [NormedSpace ℝ P] in
/-- The second-order operator with coefficients independent of the new angle commutes with the
period mean: for jets `a` on `P` and `i` on `P × ℝ` with continuous components,
`mean (ode (upJ a) i) = ode a (meanJ i)`, where `ode a b = a₀ b₀ + a₁ b₁ + a₂ b₂`. -/
lemma mean_ode (a : Jet P T) (c : Three Continuous a) (h : Three Continuous i) :
    mean (ode (upJ a) i) = ode a (meanJ i) := by
  have s : Continuous (up a.1*i.1) := (c.a.comp continuous_fst).mul h.a
  have t : Continuous (up a.2.1*i.2.1) := (c.b.comp continuous_fst).mul h.b
  have v : Continuous (up a.2.2*i.2.2) := (c.c.comp continuous_fst).mul h.c
  change mean (up a.1*i.1+up a.2.1*i.2.1+up a.2.2*i.2.2) = _
  rw [mean_add (s.add t) v,mean_add s t,mean_mul_left _ h.a,mean_mul_left _ h.b,
    mean_mul_left _ h.c]
  rfl

/-- Solving the transverse scalar equation commutes with the period mean. Under
`ModeBound S ρ r B M a U'` and for a right-hand side `u` on `P × ℝ` with `Fast (tube S) ρ r A u`,
the period mean of the solution jet `answer (up U') u` for the lifted data equals the solution jet
`answer U' (mean u)` on `P`. -/
lemma ModeBound.average (b : ModeBound S ρ r B M a U') (h : Fast (tube S) ρ r A u) :
    meanJ (answer (Fiber.up U') u) = answer U' (mean u) := by
  have q := answer_spec b.time b.up.data u
  have y := (b.up.solve h).pass (D:=Continuous) (fun m => m.reg.continuous)
  apply (answer_spec b.time b.data (mean u)).2.2 _ (q.1.mean y)
  rw [← mean_ode a (b.high.pass (fun m => m.smooth.continuous)) y,q.2.1]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- The solution jet of the transverse scalar problem with zero right-hand side is zero, for any
family `D` of data. -/
lemma answer_zero (D : P → Transverse.Datum T K bc) : answer D 0 = 0 := by
  have q := answer_sub D 0 0
  rwa [sub_self,sub_self] at q

/-- Under `ModeBound S ρ r B M a U'`, if the right-hand side `u` on `P × ℝ` satisfies
`Fast (tube S) ρ r A u` and has zero period mean, then the solution jet `answer (up U') u` has zero
period mean in each component. -/
lemma ModeBound.center (b : ModeBound S ρ r B M a U') (h : Fast (tube S) ρ r A u)
    (y : mean u=0) : meanJ (answer (Fiber.up U') u) = 0 := by
  rw [b.average h,y,answer_zero]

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

/-- The field on `P` that is constant in the parameter and in time, with real value `a`. -/
abbrev lit (a : ℝ) : Field P T := algebraMap ℝ (Field P T) a
/-- The constant vector field on `P` with value `n ∈ ℝ²`. -/
def face (n : Plane) : Vec P T := (lit n.1,lit n.2)

/-- The linear phase of a covector `n ∈ ℝ²`: the linear functional `y ↦ n · y = n₁ y₁ + n₂ y₂` on
the plane. -/
def carrier (n : Plane) : Hom Plane ℝ := n.1 • fst ℝ ℝ ℝ + n.2 • snd ℝ ℝ ℝ
/-- The embedding of the physical plane after adding an angle with covector `n` and wavelength
parameter `δ`: `tower ι n δ y = (ι y, (n · y) / δ) ∈ P × ℝ`. This is `ι₊` of the companion, with `δ`
in the role of `μ`. -/
def tower (ι : Hom Plane P) (n : Plane) (δ : ℝ) : Hom Plane (P × ℝ) :=
  ι.prod (δ⁻¹ • carrier n)
/-- The old embedding viewed in `P × ℝ`: `still ι y = (ι y, 0)`. Derivatives along it are the
derivatives in the old variables. -/
def still (ι : Hom Plane P) : Hom Plane (P × ℝ) := ι.prod 0

/-- The linear phase evaluated at a point: `carrier n p = n₁ p₁ + n₂ p₂`. -/
lemma carrier_val (n p : Plane) : carrier n p = pair n p := rfl
/-- The linear phase of `n` at the first basis vector `ex = (1, 0)` is `n₁`. -/
lemma carrier_x (n : Plane) : carrier n ex = n.1 := by simp [carrier_val,ex,pair]
/-- The linear phase of `n` at the second basis vector `ey = (0, 1)` is `n₂`. -/
lemma carrier_y (n : Plane) : carrier n ey = n.2 := by simp [carrier_val,ey,pair]

/-- In the maximum norm of `ℝ²`, the dot product satisfies `|x · y| ≤ 2 ‖x‖ ‖y‖`. -/
lemma pair_le_norm (x y : Plane) : |pair x y| ≤ 2*‖x‖*‖y‖ :=
  pair_le x y

/-- The linear phase has operator norm at most `2 ‖n‖` (maximum norm on `ℝ²`). -/
lemma carrier_bound (n : Plane) : ‖carrier n‖ ≤ 2*‖n‖ :=
  opNorm_le_bound _ (by positivity) (fun p => pair_le_norm n p)

/-- The pairing `y ↦ (ι y, φ y)` of two continuous linear maps into `P × ℝ` (maximum norm) has
operator norm at most `max ‖ι‖ ‖φ‖`. This is the inequality `≤` in Mathlib's
`ContinuousLinearMap.opNorm_prod`, with the norm of the pair `(ι, φ)` unfolded to a maximum. -/
lemma entry_bound (ι : Hom Plane P) (φ : Hom Plane ℝ) :
    ‖ι.prod φ‖ ≤ max ‖ι‖ ‖φ‖ :=
  (opNorm_prod ι φ).le

/-- The old embedding `still ι` in `P × ℝ` has operator norm at most `‖ι‖`. This is
`ContinuousLinearMap.opNorm_prod` (through `entry_bound`) specialized to the pair `(ι, 0)`. -/
lemma still_bound (ι : Hom Plane P) : ‖still ι‖ ≤ ‖ι‖ := by
  simpa only [still,norm_zero,max_eq_left (norm_nonneg ι)] using entry_bound ι 0

/-- For `δ > 0`, the extended embedding satisfies `‖tower ι n δ‖ ≤ max ‖ι‖ (δ⁻¹ * (2 * ‖n‖))`. -/
lemma tower_bound (h : 0<δ) : ‖tower ι n δ‖ ≤ max ‖ι‖ (δ⁻¹*(2*‖n‖)) := by
  apply (entry_bound ι _).trans
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (carrier_bound n) (by positivity))

/-- For `δ ≠ 0` and `a ∈ ℝ²`, the image of `a` under the extended embedding splits as
`δ • tower ι n δ a = (n · a) • (0, 1) + δ • still ι a`. -/
lemma tower_dir (h : δ≠0) (ι : Hom Plane P) (n a : Plane) :
    δ • tower ι n δ a = carrier n a • pole P + δ • still ι a := by
  apply Prod.ext
  · change δ • ι a = carrier n a • (0:P) + δ • ι a
    rw [smul_zero,zero_add]
  change δ • δ⁻¹ • carrier n a = carrier n a • (1:ℝ) + δ • (0:ℝ)
  rw [smul_inv_smul₀ h,smul_zero,add_zero,smul_eq_mul,mul_one]

/-- Chain rule in one direction: for `δ ≠ 0`, `a ∈ ℝ²` and any field `f` on `P × ℝ`, `δ` times the
derivative of `f` in the direction `tower ι n δ a` equals `(n · a)` times the angular derivative
`dz f` plus `δ` times the derivative in the old direction `still ι a`. -/
lemma tower_col (h : δ≠0) (ι : Hom Plane P) (n a : Plane) (f : Field (P × ℝ) T) :
    δ • column (tower ι n δ a) f =
      carrier n a • dz f + δ • column (still ι a) f := by
  rw [← col_dir_smul,tower_dir h,col_dir_add,col_dir_smul,col_dir_smul]
  rfl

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

/-- The gradient along an extended embedding of a lifted field: for a `C^∞` field `f` on `P` and any
continuous linear `φ : ℝ² → ℝ`, `grad (ι.prod φ) (up f) = upV (grad ι f)`. -/
lemma grad_up (ι : Hom Plane P) (φ : Hom Plane ℝ) (h : Reg f) :
    grad (ι.prod φ) (up f) = upV (grad ι f) :=
  Prod.ext (column_up h _) (column_up h _)

/-- The derivative matrix along an extended embedding of a lifted vector field: for `x` with `C^∞`
components and any continuous linear `φ : ℝ² → ℝ`, `D (ι.prod φ) (upV x) = upM (D ι x)`. -/
lemma D_up (ι : Hom Plane P) (φ : Hom Plane ℝ) (h : Good x) :
    D (ι.prod φ) (upV x) = upM (D ι x) :=
  Prod.ext (grad_up _ _ h.x) (grad_up _ _ h.y)

/-- The deformation matrix `frame = 1 + D` of a lifted displacement: for `x` with `C^∞` components
and any continuous linear `φ : ℝ² → ℝ`, `frame (ι.prod φ) (upV x) = upM (frame ι x)`. -/
lemma frame_up (ι : Hom Plane P) (φ : Hom Plane ℝ) (h : Good x) :
    frame (ι.prod φ) (upV x) = upM (frame ι x) := by
  rw [frame,D_up _ _ h]
  rfl

/-- For a body `X` with `C^∞` components and any continuous linear `φ : ℝ² → ℝ`, the triple `frames`
(deformation matrix of the first component, derivative matrices of the other two) of the lift is the
lift of that of `X`. -/
lemma frames_up (ι : Hom Plane P) (φ : Hom Plane ℝ) (h : Nice X) :
    frames (ι.prod φ) (upB X) = upT (frames ι X) :=
  Prod.ext (frame_up _ _ h.a) (Prod.ext (D_up _ _ h.b) (D_up _ _ h.c))

/-- For a body `X` with `C^∞` components and any continuous linear `φ : ℝ² → ℝ`, the triple of
derivative matrices `jetD` of the lift `upB X` along `ι.prod φ` is the lift of `jetD ι X`. -/
lemma jetD_up (ι : Hom Plane P) (φ : Hom Plane ℝ) (h : Nice X) :
    jetD (ι.prod φ) (upB X) = upT (jetD ι X) :=
  Prod.ext (D_up _ _ h.a) (Prod.ext (D_up _ _ h.b) (D_up _ _ h.c))

/-- The derivative matrix commutes with multiplication by a real constant: `D ι (c • x) = c • D ι x`
for `x` with `C^∞` components. -/
lemma D_scale (ι : Hom Plane P) (c : ℝ) (h : Good x) : D ι (c • x) = c • D ι x :=
  Prod.ext (Prod.ext (col_smul _ _ h.x) (col_smul _ _ h.x))
    (Prod.ext (col_smul _ _ h.y) (col_smul _ _ h.y))

/-- The triple of derivative matrices commutes with multiplication by a real constant:
`jetD ι (c • X) = c • jetD ι X` for a body `X` with `C^∞` components. -/
lemma jetD_scale (ι : Hom Plane P) (c : ℝ) (h : Nice X) : jetD ι (c • X) = c • jetD ι X :=
  Prod.ext (D_scale _ _ h.a) (Prod.ext (D_scale _ _ h.b) (D_scale _ _ h.c))

/-- The divergence commutes with multiplication by a real constant: `div ι (c • x) = c • div ι x`
for `x` with `C^∞` components. -/
lemma div_scale (ι : Hom Plane P) (c : ℝ) (h : Good x) : div ι (c • x) = c • div ι x := by
  change column _ (c • x.1)+column _ (c • x.2) = _
  rw [col_smul _ _ h.x,col_smul _ _ h.y,← smul_add]
  rfl

/-- Chain rule for the gradient along the extended embedding: for `δ ≠ 0` and any field `u` on
`P × ℝ`, `δ ∇^{tower ι n δ} u = (∂_z u) n + δ ∇^{still ι} u`. This is the first of the two exact
chain rules for a new angle in the companion. -/
lemma tower_grad (h : δ≠0) (ι : Hom Plane P) (n : Plane) (u : Field (P × ℝ) T) :
    δ • grad (tower ι n δ) u = byScalar (dz u) (face n) + δ • grad (still ι) u := by
  have l := tower_col h ι n ex u
  have r := tower_col h ι n ey u
  rw [carrier_x,Algebra.smul_def n.1,mul_comm] at l
  rw [carrier_y,Algebra.smul_def n.2,mul_comm] at r
  exact Prod.ext l r

/-- Chain rule for the derivative matrix along the extended embedding: for `δ ≠ 0` and any vector
field `x` on `P × ℝ`, `δ D^{tower ι n δ} x = (∂_z x) ⊗ n + δ D^{still ι} x`, where
`(u ⊗ n)ᵢⱼ = uᵢ nⱼ`. -/
lemma tower_D (h : δ≠0) (ι : Hom Plane P) (n : Plane) (x : Vec (P × ℝ) T) :
    δ • D (tower ι n δ) x = outer (dzV x) (face n) + δ • D (still ι) x :=
  Prod.ext (tower_grad h ι n x.1) (tower_grad h ι n x.2)

/-- The chain rule `tower_D` applied to the three components of a body `U` on `P × ℝ`: for `δ ≠ 0`,
`δ • jetD (tower ι n δ) U` equals the componentwise outer product of `dzB U` with `n` plus
`δ • jetD (still ι) U`. -/
lemma tower_jet (h : δ≠0) (ι : Hom Plane P) (n : Plane) (U : Body (P × ℝ) T) :
    δ • jetD (tower ι n δ) U =
      on3 (fun x => outer x (face n)) (dzB U) + δ • jetD (still ι) U :=
  Prod.ext (tower_D h ι n _) (Prod.ext (tower_D h ι n _) (tower_D h ι n _))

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

/-- Lifting keeps the energy bound of a vector field: `VectorBound ι r A x` implies
`VectorBound (ι.prod φ) r A (upV x)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma VectorBound.up (h : VectorBound ι r A x) (φ : Hom Plane ℝ) :
    VectorBound (ι.prod φ) r A (upV x) := ⟨h.x.up _,h.y.up _⟩
/-- Lifting keeps the multiplier bound of a vector field: `Uniform ι r A x` implies
`Uniform (ι.prod φ) r A (upV x)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma Uniform.up (h : Uniform ι r A x) (φ : Hom Plane ℝ) :
    Uniform (ι.prod φ) r A (upV x) := ⟨h.x.up _,h.y.up _⟩
/-- Lifting keeps the multiplier bound of a matrix field: `MatrixBound ι r A F` implies
`MatrixBound (ι.prod φ) r A (upM F)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma MatrixBound.up (h : MatrixBound ι r A F) (φ : Hom Plane ℝ) :
    MatrixBound (ι.prod φ) r A (upM F) := ⟨Uniform.up h.x _,Uniform.up h.y _⟩
/-- Lifting keeps the energy bound of a body: `BodyEnergy ι r A X` implies
`BodyEnergy (ι.prod φ) r A (upB X)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma BodyEnergy.up (h : BodyEnergy ι r A X) (φ : Hom Plane ℝ) :
    BodyEnergy (ι.prod φ) r A (upB X) := ⟨h.a.up _,h.b.up _,h.c.up _⟩
/-- Lifting keeps the multiplier bound of a body: `BodySup ι r A X` implies
`BodySup (ι.prod φ) r A (upB X)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma BodySup.up (h : BodySup ι r A X) (φ : Hom Plane ℝ) :
    BodySup (ι.prod φ) r A (upB X) := ⟨h.a.up _,h.b.up _,h.c.up _⟩
/-- Lifting keeps the multiplier bound of a triple of matrix fields: `TensorSup ι r A J` implies
`TensorSup (ι.prod φ) r A (upT J)` for any continuous linear `φ : ℝ² → ℝ`. -/
lemma TensorSup.up (h : TensorSup ι r A J) (φ : Hom Plane ℝ) :
    TensorSup (ι.prod φ) r A (upT J) := ⟨h.a.up _,h.b.up _,h.c.up _⟩

/-- The lift of a vector field with `C^∞` components has `C^∞` components. -/
lemma Good.up (h : Good x) : Good (upV x) := ⟨Reg.up h.x,Reg.up h.y⟩
/-- The lift of a body all of whose components are `C^∞` has the same property. -/
lemma Nice.up (h : Nice X) : Nice (upB X) := ⟨h.a.up,h.b.up,h.c.up⟩
/-- The lift of a matrix field with `C^∞` entries has `C^∞` entries. -/
lemma RegularMat.up (h : RegularMat F) : RegularMat (upM F) := ⟨Good.up h.x,Good.up h.y⟩

section
omit [NormedSpace ℝ P] [NormedAddCommGroup P]

/-- If `y` is the time derivative of the vector field `x` in integrated form, componentwise, then
the same holds for the lifts `upV x` and `upV y`. -/
lemma Moves.up (h : Moves ht x y) : Moves ht (upV x) (upV y) := ⟨h.x.up,h.y.up⟩
/-- If the body `X` is a motion (its second component is the time derivative of the first and its
third that of the second, in integrated form), then so is its lift `upB X`. -/
lemma Motion.up (h : Motion ht X) : Motion ht (upB X) := ⟨h.pos.up,h.vel.up⟩
/-- If in the jet `a` each component is the time derivative of the previous one in integrated form,
then the same holds for the lift `upJ a`. -/
lemma Varies.up (h : Varies ht a) : Varies ht (upJ a) := ⟨h.pos.up,h.vel.up⟩
/-- If the matrix field `G` is the time derivative of `F` in integrated form, entrywise, then the
same holds for the lifts `upM F` and `upM G`. -/
lemma Evolves.up (h : Evolves ht F G) : Evolves ht (upM F) (upM G) := ⟨h.x.up,h.y.up⟩
/-- If in the triple of matrix fields `J` each component is the time derivative of the previous one
in integrated form, then the same holds for the lift `upT J`. -/
lemma Changes.up (h : Changes ht J) : Changes ht (upT J) := ⟨h.pos.up,h.vel.up⟩

end

omit [NormedSpace ℝ P]

/-- If both components of the vector field `x` are invariant under translation by `Γ`, then those of
its lift are invariant under translation by `nextPeriods Γ = Γ × ℤ`. -/
lemma Periods.up (h : Periods Γ x) : Periods (nextPeriods Γ) (upV x) := ⟨h.x.up,h.y.up⟩
/-- If the entries of the matrix field `F` are invariant under translation by `Γ`, then those of its
lift are invariant under translation by `nextPeriods Γ`. -/
lemma PeriodicMat.up (h : PeriodicMat Γ F) : PeriodicMat (nextPeriods Γ) (upM F) :=
  ⟨Periods.up h.x,Periods.up h.y⟩
/-- If all components of the body `X` are invariant under translation by `Γ`, then those of its lift
are invariant under translation by `nextPeriods Γ`. -/
lemma Cyclic.up (h : Cyclic Γ X) : Cyclic (nextPeriods Γ) (upB X) := ⟨h.a.up,h.b.up,h.c.up⟩
/-- If all entries of the triple of matrix fields `J` are invariant under translation by `Γ`, then
those of its lift are invariant under translation by `nextPeriods Γ`. -/
lemma CyclicMat.up (h : CyclicMat Γ J) : CyclicMat (nextPeriods Γ) (upT J) :=
  ⟨h.a.up,h.b.up,h.c.up⟩
/-- If the three components of the jet `a` are invariant under translation by `Γ`, then those of its
lift are invariant under translation by `nextPeriods Γ`. -/
lemma Recurs.up (h : Recurs Γ a) : Recurs (nextPeriods Γ) (upJ a) := ⟨h.a.up,h.b.up,h.c.up⟩

/-- If both components of the vector field `ξ` on `P × ℝ` are invariant under translation by
`nextPeriods Γ`, then their period means are invariant under translation by `Γ`. -/
lemma Periods.mean (h : Periods (nextPeriods Γ) ξ) : Periods Γ (meanV ξ) :=
  ⟨h.x.mean,h.y.mean⟩
/-- If all components of the body `U₁` on `P × ℝ` are invariant under translation by
`nextPeriods Γ`, then their period means are invariant under translation by `Γ`. -/
lemma Cyclic.mean (h : Cyclic (nextPeriods Γ) U₁) : Cyclic Γ (meanB U₁) :=
  ⟨h.a.mean,h.b.mean,h.c.mean⟩
/-- If the three components of the jet `i` on `P × ℝ` are invariant under translation by
`nextPeriods Γ`, then their period means are invariant under translation by `Γ`. -/
lemma Recurs.mean (h : Recurs (nextPeriods Γ) i) : Recurs Γ (meanJ i) :=
  ⟨h.a.mean,h.b.mean,h.c.mean⟩
/-- If both components of the vector field `ξ` on `P × ℝ` are invariant under translation by
`nextPeriods Γ`, then so are their oscillatory parts. -/
lemma Periods.osc (h : Periods (nextPeriods Γ) ξ) : Periods (nextPeriods Γ) (oscV ξ) :=
  ⟨h.x.osc,h.y.osc⟩
/-- If the three components of the jet `i` on `P × ℝ` are invariant under translation by
`nextPeriods Γ`, then so are their primitives `prim`. -/
lemma Recurs.prim (h : Recurs (nextPeriods Γ) i) : Recurs (nextPeriods Γ) (primJ i) :=
  ⟨h.a.prim,h.b.prim,h.c.prim⟩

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

/-- An exact solution lifts to one more angle. If the temperature `θ` and the body `X` on `P`
satisfy `Exact ι Γ ht θ X` (motion in time, zero initial displacement, `Γ`-periodicity, unit
determinant of the deformation matrix, and the pulled back force `Fᵀ H`, with `F = 1 + D X.1` and
`H = X.2.2 - (0, θ)`, represented on every physical plane and at every time by an element of
`freeᗮ`, the orthogonal complement of the divergence-free subspace of `L²(ℝ²; ℝ²)`) and the
displacement `X.1` has `C^∞` components, then for any continuous linear `φ : ℝ² → ℝ` the lifts
satisfy `Exact (ι.prod φ) (nextPeriods Γ) ht (up θ) (upB X)`. -/
lemma Exact.up (h : Exact ι Γ ht θ X) (a : Good X.1) (φ : Hom Plane ℝ) :
    Exact (ι.prod φ) (nextPeriods Γ) ht (Fiber.up θ) (upB X) := by
  refine ⟨h.path.up,h.init.up,h.repeatT.up,h.repeatX.up,?_,?_⟩
  · change det (frame _ (upV X.1)) = _
    rw [frame_up _ _ a]
    exact congrArg Fiber.up h.area
  change Located _ _ (times (turn (frame _ (upV X.1))) _)
  rw [frame_up _ _ a]
  exact h.mom.up _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The rotation by a quarter turn `perp (x₁, x₂) = (-x₂, x₁)` commutes with multiplication by a
real constant. -/
lemma perp_scale (s : ℝ) (x : Vec P T) : perp (s • x) = s • perp x := by
  apply Prod.ext <;> simp [perp]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The rotation by a quarter turn `perp (x₁, x₂) = (-x₂, x₁)` is additive. -/
lemma perp_add (x y : Vec P T) : perp (x+y) = perp x+perp y := by
  apply Prod.ext <;> simp [perp,add_comm]

/-- The rotated gradient of a primitive along the extended embedding. If `δ ≠ 0`, `Bound r A u`, and
the field `u` on `P × ℝ` is unit-periodic in the new angle with zero period mean, then
`δ ∇^⊥ (prim u) = u n^⊥ + δ ∇^⊥_{still ι} (prim u)`, the gradient on the left being along
`tower ι n δ` and `n^⊥ = (-n₂, n₁)`. -/
lemma stream_identity (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane)
    (b : Bound r A u) (v : vertical u) (a : mean u = 0) :
    δ • perp (grad (tower ι n δ) (prim u)) =
      byScalar u (perp (face n)) + δ • perp (grad (still ι) (prim u)) := by
  rw [←perp_scale,tower_grad h,dz_inverse b v a,perp_add,perp_scale]
  apply congrArg (· + _)
  apply Prod.ext <;> simp [byScalar,perp]

/-- Under the hypotheses of `stream_identity` (`δ ≠ 0`, `Bound r A u`, `u` unit-periodic in the new
angle with zero period mean), if moreover `prim u` has an energy bound along `tower ι n δ`, then the
vector field `u n^⊥ + δ ∇^⊥_{still ι} (prim u)` restricts on every physical plane of `tower ι n δ`
and at every time to an element of `free`, the divergence-free subspace of `L²(ℝ²; ℝ²)`. -/
lemma stream_located (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane)
    (b : Bound r A u) (v : vertical u) (a : mean u = 0)
    (c : Energy (tower ι n δ) s B (prim u)) :
    Located (tower ι n δ) free
      (byScalar u (perp (face n)) + δ • perp (grad (still ι) (prim u))) := by
  rw [← stream_identity h ι n b v a]
  exact c.stream.smul _

/-- If `δ ≠ 0` and the field `u` on `P × ℝ` has an energy bound along `tower ι n δ`, then the vector
field `(∂_z u) n + δ ∇_{still ι} u` restricts on every physical plane of `tower ι n δ` and at every
time to an element of `freeᗮ`, the orthogonal complement of the divergence-free subspace of
`L²(ℝ²; ℝ²)`. -/
lemma potential_located (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane)
    (c : Energy (tower ι n δ) s B u) :
    Located (tower ι n δ) freeᗮ (byScalar (dz u) (face n) + δ • grad (still ι) u) := by
  rw [← tower_grad h]
  exact c.grad.smul _

/-- Leibniz rule for the angular derivative of a product of `C^∞` fields on `P × ℝ`:
`dz (u * v) = dz u * v + u * dz v`. -/
lemma dz_mul (a : Reg u) (b : Reg v) : dz (u*v) = dz u*v + u*dz v :=
  col_mul _ a b

/-- A `C^∞` factor independent of the new angle comes out of the angular derivative: for `C^∞`
fields `f` on `P` and `u` on `P × ℝ`, `dz (up f * u) = up f * dz u`. -/
lemma dz_up_mul (a : Reg f) (b : Reg u) : dz (up f*u) = up f*dz u := by
  rw [dz_mul a.up b,dz_up a,zero_mul,zero_add]

/-- The angular derivative commutes with multiplication by a matrix field independent of the new
angle: for `F` on `P` with `C^∞` entries and a vector field `ξ` on `P × ℝ` with `C^∞` components,
`dzV (times (upM F) ξ) = times (upM F) (dzV ξ)`. -/
lemma dz_act (a : RegularMat F) (b : Good ξ) :
    dzV (times (upM F) ξ) = times (upM F) (dzV ξ) := by
  have i {x : Vec P T} (c : Good x) : dz (pair (upV x) ξ) = pair (upV x) (dzV ξ) := by
    change dz (up x.1*ξ.1+up x.2*ξ.2) = _
    rw [dz_add (reg_mul c.x.up b.x) (reg_mul c.y.up b.y),dz_up_mul c.x b.x,dz_up_mul c.y b.y]
    rfl
  exact Prod.ext (i a.x) (i a.y)

end
end BoussinesqWholePlane.Fiber
