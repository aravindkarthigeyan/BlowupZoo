/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Insert

/-!
# One oscillation: amplitude equation and the two primitives

This module constructs the single localized wave that is inserted on an exact solution
`(θ, X)` at one step of the iteration, and proves its exact algebraic laws and its size.

Conventions. `P` is the space of old parameters, fields are functions of `p ∈ P` with values
in continuous functions of time `t ∈ [0,T]`; vectors are pairs, matrices are pairs of rows,
and a jet (`Jet`, `Body`, `Tensor`) is a triple (value, velocity, acceleration). The new angle
is the last coordinate `z` of `P × ℝ`, `up` lifts old fields to be independent of `z` and `dz`
is the derivative in `z`. The carrier is `n ∈ ℝ²` and `ℓ = perp (face n) = (-n₂, n₁)`.

## Main definitions

* `Tone`: slowly varying data `(c, Y₀, h, α)` of an oscillation; `Tone.Shape` are the
  relations `(cof F) Y₀ = c ℓ` and `Fᵀ H₀ - Cᵀ Y₀ = α n`, `Tone.Size` the weighted bounds.
* `Profile`: a periodic wave `ψ` in the new angle with periodic primitive `Ψ`.
* `Tone.emit`: the signal `Y = ψ Y₀`, `ψ h` with the primitives
  `χ = Ψ c - ½ ψ² (Y₀)₁ (Y₀)₂` and `π = Ψ α + ½ ψ² Y₀ · H₀`.
* `chord`, `strike`: the tone `Y₀ = c F ℓ` built from an amplitude jet, respectively from the
  solution of the scalar amplitude equation.
* `Beam.hit`, `Beam.Tracks`, `Resonance`: the amplitude jet of a beam of rays and the
  conditions tying the beam to the background.
* `tone`, `sound`, `Ingredients`: the inserted oscillation and its list of hypotheses.

## Main results

* `chord_shape`, `Sheet.strike`: the scalar equation gives a tone of the right shape.
* `Beam.hit_ode`, `Beam.hit_amplitude`, `Beam.zero_hit`, `Beam.hit_speed`: the amplitude
  equation and the identities `β c = h (B - 1)`, `p c' = h A`.
* `Tone.Shape.area`, `Tone.Shape.mom`, `Tone.Shape.packet`: the flux and momentum laws
  (`areaLaw`, `momLaw`) for the emitted signal.
* `Tone.Size.main`, `chord_size`, `Band.strike`, `Ingredients.main`, `Ingredients.packet`:
  size bounds and the final packet statement.

Companion: part "One oscillation", sections "From the scalar inverse to a vector
displacement" and "Canceling the first-order flux and pressure" (pages 30-31).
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

/-- The jet `(f·a, f·a', f·a'')` obtained by multiplying each of the three entries of a jet
`a = (a, a', a'')` of scalar fields by the scalar field `f`. It is the jet of the product `f·a` when
`f` does not depend on time. -/
def mark (f : Field P T) (a : Jet P T) := on3 (fun x => f*x) a
/-- The body `(f·X, f·X', f·X'')` obtained by multiplying each of the three vector fields of `X`
(position, velocity, acceleration) componentwise by the scalar field `f`. -/
def veil (f : Field P T) (X : Body P T) := on3 (byScalar f) X
/-- The field `½ f²`. For a profile `ψ` in the new angle `z` it is the coefficient of the quadratic
correction terms of the two primitives in `Tone.emit`, and `∂_z (½ ψ²) = ψ ∂_z ψ` (`dz_halfSq`). -/
def halfSq (f : Field P T) := (1/2:ℝ) • (f*f)

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- If `f` is independent of time (`Step ht f 0`) and `k` is the time derivative of `g`
(`Step ht g k`, in the integrated form `g(t) - g(0) = ∫₀ᵗ k`), then `f·k` is the time derivative of
`f·g`. -/
lemma Step.const_mul (h : Step ht f 0) (a : Step ht g k) : Step ht (f*g) (f*k) := by
  simpa only [zero_mul,zero_add] using h.mul a

/-- The product of two time-independent scalar fields is time-independent. -/
lemma Step.prod (h : Step ht f 0) (a : Step ht g 0) : Step ht (f*g) 0 := by
  simpa only [mul_zero] using h.const_mul a

/-- If `f` is time-independent then so is `½ f²`. -/
lemma Step.halfSq (h : Step ht f 0) : Step ht (Fiber.halfSq f) 0 := by
  simpa only [Fiber.halfSq,smul_zero] using (h.prod h).scale (1/2)

/-- If the vector field `y` is the time derivative of `x` (componentwise, `Moves ht x y`) and the
scalar field `f` is time-independent, then `f·y` is the time derivative of `f·x`. -/
lemma Moves.byConst (m : Moves ht x y) (h : Step ht f 0) :
    Moves ht (byScalar f x) (byScalar f y) := ⟨h.const_mul m.x,h.const_mul m.y⟩

/-- If `X = (X, X', X'')` is a motion (each entry is the time derivative of the previous one) and
`f` is time-independent, then `veil f X = (f·X, f·X', f·X'')` is a motion. -/
lemma Motion.veil (m : Motion ht X) (h : Step ht f 0) : Motion ht (Fiber.veil f X) :=
  ⟨m.pos.byConst h,m.vel.byConst h⟩

/-- If `a = (a, a', a'')` is a jet in time (`Varies ht a`: each entry is the time derivative of the
previous one) and `f` is time-independent, then `mark f a = (f·a, f·a', f·a'')` is a jet in time. -/
lemma Varies.mark (m : Varies ht a) (h : Step ht f 0) : Varies ht (Fiber.mark f a) :=
  ⟨h.const_mul m.pos,h.const_mul m.vel⟩

/-- The net acceleration `net h Y = Y'' - (0, h)` (acceleration minus buoyancy, which acts on the
second component) scales with a common factor: `net (f·h) (veil f Y) = f · net h Y`, for arbitrary
fields `f`, `h` and body `Y`. -/
lemma net_veil (f h : Field P T) (Y : Body P T) :
    net (f*h) (veil f Y) = byScalar f (net h Y) := by
  apply Prod.ext <;> simp [net,forcing,veil,on3,byScalar,mul_sub]

end

omit [NormedSpace ℝ P] in
/-- If `f` is invariant under translation by every element of `Γ`, then so is `½ f²`. -/
lemma Repeats.halfSq (h : Repeats Γ f) : Repeats Γ (Fiber.halfSq f) := (h.mul h).scale _

omit [NormedSpace ℝ P] in
/-- If the three entries of the jet `a` and the field `f` are invariant under translation by `Γ`,
then so are the entries of `mark f a`. -/
lemma Recurs.mark (m : Recurs Γ a) (h : Repeats Γ f) : Recurs Γ (Fiber.mark f a) :=
  ⟨h.mul m.a,h.mul m.b,h.mul m.c⟩

omit [NormedSpace ℝ P] in
/-- If all components of the body `X` and the field `f` are invariant under translation by `Γ`, then
so are the components of `veil f X`. -/
lemma Cyclic.veil (m : Cyclic Γ X) (h : Repeats Γ f) : Cyclic Γ (Fiber.veil f X) :=
  ⟨m.a.byScalar h,m.b.byScalar h,m.c.byScalar h⟩

/-- A Gevrey-2 bound of radius `r` and size `A` for `f` gives the bound of size `A·A` for `½ f²`. -/
lemma Bound.halfSq (a : Bound r A f) : Bound r (A*A) (Fiber.halfSq f) :=
  ((a.mul a).scale _).mono (mul_le_of_le_one_left (mul_nonneg a.nn a.nn)
    (by norm_num : |(1:ℝ)/2| ≤ 1))

/-- If `f` is `C^∞` then so is `½ f²`. -/
lemma Reg.halfSq (a : Reg f) : Reg (Fiber.halfSq f) :=
  contDiff_const.smul (reg_mul a a)

/-- For a `C^∞` field `u` on `P × ℝ`, the derivative in the last variable `z` satisfies
`∂_z (½ u²) = u · ∂_z u`. -/
lemma dz_halfSq (a : Reg u) : dz (halfSq u) = u*dz u := by
  rw [halfSq,dz,col_smul _ _ (reg_mul a a),col_mul _ a a,mul_comm (column _ _) u,
    ←two_smul ℝ,smul_smul]
  norm_num
  rfl

/-- For `C^∞` fields `u` on `P × ℝ` and `f` on `P`, the lift `up f` of `f` does not depend on the
last variable `z`, so `∂_z (u · up f) = (∂_z u) · up f`. -/
lemma dz_reverse (a : Reg u) (b : Reg f) : dz (u*up f) = dz u*up f := by
  rw [dz_mul a b.up,dz_up b,mul_zero,add_zero]

/-- For a `C^∞` field `u` on `P × ℝ` and a body `X` on `P` with `C^∞` components, the `z`-derivative
of `u` times the lifted body is `∂_z u` times the lifted body:
`dzB (veil u (upB X)) = veil (dz u) (upB X)`. -/
lemma dz_veil (a : Reg u) (b : Nice X) :
    dzB (veil u (upB X)) = veil (dz u) (upB X) :=
  Prod.ext (Prod.ext (dz_reverse a b.a.x) (dz_reverse a b.a.y))
    (Prod.ext (Prod.ext (dz_reverse a b.b.x) (dz_reverse a b.b.y))
      (Prod.ext (dz_reverse a b.c.x) (dz_reverse a b.c.y)))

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

/-- The weighted bound `FastVec S ρ r A x` (both components vanish outside `S` and, divided by the
time weight `ρ.w`, have Gevrey-2 size at most `A` at radius `r`) passes to the lift `upV x` on
`P × ℝ`, with support in the tube `S × ℝ`. -/
lemma FastVec.up (a : FastVec S ρ r A x) : FastVec (tube S) ρ r A (upV x) :=
  ⟨a.x.up,a.y.up⟩

/-- The weighted bound `FastJet S ρ r A b` for a jet of scalar fields passes to the lift `upJ b` on
`P × ℝ`, with support in the tube `S × ℝ`. -/
lemma FastJet.up (a : FastJet S ρ r A b) : FastJet (tube S) ρ r A (upJ b) :=
  ⟨a.a.up,a.b.up,a.c.up⟩

/-- The weighted bound `FastBody S ρ r A X` for a body passes to the lift `upB X` on `P × ℝ`, with
support in the tube `S × ℝ`. -/
lemma FastBody.up (a : FastBody S ρ r A X) : FastBody (tube S) ρ r A (upB X) :=
  ⟨a.a.up,a.b.up,a.c.up⟩

/-- If the jet `a` has the weighted bound `FastJet S ρ r A` and `f` has the Gevrey-2 bound
`Bound r B`, then `mark f a` has the weighted bound `FastJet S ρ r (B·A)`. -/
lemma FastJet.mark (h : FastJet S ρ r A a) (q : Bound r B f) :
    FastJet S ρ r (B*A) (Fiber.mark f a) := ⟨h.a.mul' q,h.b.mul' q,h.c.mul' q⟩

/-- If the body `X` has the weighted bound `FastBody S ρ r A` and `f` has the Gevrey-2 bound
`Bound r B`, then `veil f X` has the weighted bound `FastBody S ρ r (B·A)`. -/
lemma FastBody.veil (h : FastBody S ρ r A X) (q : Bound r B f) :
    FastBody S ρ r (B*A) (Fiber.veil f X) :=
  ⟨h.a.byScalar q,h.b.byScalar q,h.c.byScalar q⟩

/-- A wave profile in the new angle: fields `u` (the companion's `ψ`) and `v` (its primitive `Ψ`) on
`P × ℝ`, where the last coordinate `z` is the new angle. The structure asserts that `∂_z v = u`,
that `u`, `∂_z u` and `v` have Gevrey-2 bounds of radius `r` and size `B`, that `u` and `v` are
time-independent, and that both are periodic with respect to `nextPeriods Γ = Γ × ℤ`. -/
structure Profile (Γ : Set P) (ht : 0<T) (r B : ℝ) (u v : Field (P × ℝ) T) : Prop where
  /-- The profile `u` has the Gevrey-2 bound of radius `r` and size `B`. -/
  shape : Bound r B u
  /-- The angular derivative `∂_z u` has the Gevrey-2 bound of radius `r` and size `B`. -/
  slope : Bound r B (dz u)
  /-- The primitive `v` has the Gevrey-2 bound of radius `r` and size `B`. -/
  integral : Bound r B v
  /-- `v` is a primitive of `u` in the new angle: `∂_z v = u`. -/
  primitive : dz v = u
  /-- The profile `u` does not depend on time. -/
  fixed : Step ht u 0
  /-- The primitive `v` does not depend on time. -/
  fixedI : Step ht v 0
  /-- `u` is invariant under translation by `Γ × ℤ` (periods `Γ` in the old parameter, integers in
  `z`). -/
  per : Repeats (nextPeriods Γ) u
  /-- `v` is invariant under translation by `Γ × ℤ`. -/
  perI : Repeats (nextPeriods Γ) v

/-- The slowly varying data of one inserted oscillation, as fields of the old parameter `p ∈ P` and
time `t ∈ [0,T]`, before multiplication by a wave profile: an amplitude jet `c`, a vector
displacement `y` (the companion's `Y₀`), the temperature amplitude `heat` (`h`) and the scalar
`force` (`α`). The relations between them are the proposition `Tone.Shape`, their sizes are
`Tone.Size`. -/
structure Tone (P : Type) (T : ℝ) where
  /-- The scalar amplitude with its two time derivatives, `(c, c', c'')`. -/
  c : Jet P T
  /-- The vector displacement with its velocity and acceleration, `(Y₀, Y₀', Y₀'')`. -/
  y : Body P T
  /-- The amplitude `h` of the temperature perturbation. -/
  heat : Field P T
  /-- The scalar `α` multiplying the carrier `n` in the momentum relation `Fᵀ H₀ - Cᵀ Y₀ = α n` of
  `Tone.Shape.law`; it multiplies the primitive `Ψ` in the pressure potential of `Tone.emit`. -/
  force : Field P T

namespace Tone
variable (m : Tone P T)

/-- The jet in time of the product `(Y₀)₁ (Y₀)₂` of the two components of the displacement of the
tone `m`, formed from the jets of the components by the Leibniz rule (`jetMul`). -/
def crossing := jetMul (parallel m.y) (acrossRow m.y)
/-- The scalar `Y₀ · H₀`, where `H₀ = net m.heat m.y = Y₀'' - (0, h)` is the net acceleration of the
tone `m`. -/
def extra := pair m.y.1 (net m.heat m.y)

/-- The oscillation carried by the tone `m` with profile `u = ψ` and primitive `v = Ψ` (fields on
`P × ℝ`; old fields are lifted to be independent of the new angle `z`). It is the `Signal` with
displacement `ψ Y₀` (and its velocity and acceleration), temperature `ψ h`, flux potential
`χ = Ψ c - ½ ψ² (Y₀)₁ (Y₀)₂` (as a jet in time) and pressure potential `π = Ψ α + ½ ψ² Y₀ · H₀`.
These are the two primitives of the companion section "Canceling the first-order flux and
pressure". -/
def emit (u v : Field (P × ℝ) T) : Signal P T where
  y := veil u (upB m.y)
  heat := u*up m.heat
  flow := mark v (upJ m.c) - mark (halfSq u) (upJ m.crossing)
  press := v*up m.force + halfSq u*up m.extra

/-- The algebraic and structural relations that make the tone `m` insertable on a background with
deformation matrix `F` and matrix `C` (in the application `F = I + DX` and `C = D (X'' - (0, θ))`),
for the carrier `n` with `ℓ = perp (face n) = (-n₂, n₁)`: the jets are genuine jets in time, `h` is
time-independent, `c` and `Y₀` vanish at time `0`, everything is `Γ`-periodic, and the two pointwise
identities `(cof F) Y₀ = c ℓ` and `Fᵀ H₀ - Cᵀ Y₀ = α n` hold, where `H₀ = Y₀'' - (0, h)`. -/
structure Shape (m : Tone P T) (Γ : Set P) (ht : 0<T) (F C : Mat P T) (n : Plane) : Prop where
  /-- `m.c = (c, c', c'')` is a jet in time: each entry is the time derivative of the previous
  one. -/
  cRun : Varies ht m.c
  /-- `m.y = (Y₀, Y₀', Y₀'')` is a motion: each entry is the time derivative of the previous one. -/
  yRun : Motion ht m.y
  /-- The temperature amplitude `h` does not depend on time. -/
  frozen : Step ht m.heat 0
  /-- The amplitude `c` vanishes at time `0`. -/
  cZero : Gone m.c.1 (start ht)
  /-- The displacement `Y₀` vanishes at time `0`. -/
  yZero : Vanishes m.y.1 (start ht)
  /-- The three entries of the amplitude jet are invariant under translation by `Γ`. -/
  cPer : Recurs Γ m.c
  /-- All components of the displacement, its velocity and its acceleration are invariant under
  translation by `Γ`. -/
  yPer : Cyclic Γ m.y
  /-- The temperature amplitude `h` is invariant under translation by `Γ`. -/
  heatPer : Repeats Γ m.heat
  /-- The scalar `α` is invariant under translation by `Γ`. -/
  forcePer : Repeats Γ m.force
  /-- The flux relation `(cof F) Y₀ = c ℓ`, with `cof F` the cofactor (adjugate) matrix and
  `ℓ = (-n₂, n₁)`. -/
  mass : times (cof F) m.y.1 = byScalar m.c.1 (perp (face n))
  /-- The momentum relation `Fᵀ H₀ - Cᵀ Y₀ = α n`, with `H₀ = Y₀'' - (0, h)` the net
  acceleration. -/
  law : times (turn F) (net m.heat m.y) - times (turn C) m.y.1 =
    byScalar m.force (face n)

/-- Weighted size of a tone: the entries of the amplitude jet, the components of the displacement
body, the temperature amplitude and the scalar `α` all vanish outside `S` and, after division by the
time weight `ρ.w`, have Gevrey-2 bounds of radius `r` and size `A` (`Fast S ρ r A`). -/
structure Size (m : Tone P T) (S : Set P) (ρ : Clock T) (r A : ℝ) : Prop where
  /-- The three entries of the amplitude jet satisfy `Fast S ρ r A`. -/
  c : FastJet S ρ r A m.c
  /-- All six components of the displacement, its velocity and its acceleration satisfy
  `Fast S ρ r A`. -/
  y : FastBody S ρ r A m.y
  /-- The temperature amplitude `h` satisfies `Fast S ρ r A`. -/
  heat : Fast S ρ r A m.heat
  /-- The scalar `α` satisfies `Fast S ρ r A`. -/
  force : Fast S ρ r A m.force

end Tone

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section
variable {R : Type*} [CommRing R]

/-- Matrix-vector multiplication commutes with scalar multiplication in a commutative ring:
`A (f x) = f (A x)`. -/
lemma times_byScalar (A : Quad R) (f : R) (x : Duo R) :
    times A (byScalar f x) = byScalar f (times A x) := by
  apply Prod.ext <;> simp only [times,pair,byScalar] <;> ring

/-- Scalar multiplication of pairs distributes over subtraction: `f (x - y) = f x - f y`. -/
lemma byScalar_sub (f : R) (x y : Duo R) :
    byScalar f (x-y) = byScalar f x - byScalar f y := smul_sub f x y

/-- Scalar multiplication of pairs distributes over addition: `f (x + y) = f x + f y`. -/
lemma byScalar_add (f : R) (x y : Duo R) :
    byScalar f (x+y) = byScalar f x + byScalar f y := smul_add f x y

/-- Scalar multiplication of a pair is additive in the scalar: `(f + g) x = f x + g x`. -/
lemma add_byScalar (f g : R) (x : Duo R) :
    byScalar (f+g) x = byScalar f x + byScalar g x := add_smul f g x

/-- Multiplying a pair by the scalar `0` gives `0`. -/
lemma zero_byScalar (x : Duo R) : byScalar 0 x = 0 := zero_smul R x

/-- Multiplying the zero pair by any scalar gives `0`. -/
lemma byScalar_zero (f : R) : byScalar f 0 = 0 := smul_zero f

/-- The dot product `pair x y = x₁ y₁ + x₂ y₂` is homogeneous in its first argument:
`(f x) · y = f (x · y)`. -/
lemma byScalar_pair (f : R) (x y : Duo R) : pair (byScalar f x) y = f*pair x y := by
  unfold pair byScalar
  ring

/-- The dot product is homogeneous in its second argument: `x · (f y) = f (x · y)`. -/
lemma pair_byScalar (x : Duo R) (f : R) (y : Duo R) : pair x (byScalar f y) = f*pair x y := by
  unfold pair byScalar
  ring

/-- The dot product of pairs over a commutative ring is symmetric: `x · y = y · x`. -/
lemma pair_comm (x y : Duo R) : pair x y = pair y x := by unfold pair;ring
/-- The dot product is additive in its second argument: `x · (y + z) = x · y + x · z`. -/
lemma pair_plus (x y z : Duo R) : pair x (y+z) = pair x y + pair x z := by
  simp only [pair,Prod.fst_add,Prod.snd_add]
  ring
/-- The dot product is subtractive in its second argument: `x · (y - z) = x · y - x · z`. -/
lemma pair_minus (x y z : Duo R) : pair x (y-z) = pair x y - pair x z := by
  simp only [pair,Prod.fst_sub,Prod.snd_sub]
  ring

/-- A pair is orthogonal to its rotation `perp x = (-x₂, x₁)`: `x · perp x = 0`. -/
lemma pair_perp (x : Duo R) : pair x (perp x) = 0 := by simp only [pair,perp];ring
/-- The rotation `perp x = (-x₂, x₁)` is orthogonal to `x`: `perp x · x = 0`. -/
lemma perp_pair (x : Duo R) : pair (perp x) x = 0 := by rw [pair_comm,pair_perp]
/-- Rotation by a quarter turn preserves the square: `perp x · perp x = x · x`. -/
lemma perp_sq (x : Duo R) : pair (perp x) (perp x) = pair x x := by simp only [pair,perp];ring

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
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
namespace Tone
variable {m : Tone P T}

/-- If the tone `m` has weighted size `A` (`m.Size S ρ r A`) and the time weight satisfies
`‖ρ.w‖ ≤ K` in the sup norm, then the jet `m.crossing` of `(Y₀)₁ (Y₀)₂` satisfies
`FastJet S ρ r (4·(K·A)·A)`. -/
lemma Size.cross (a : m.Size S ρ r A) (b : ‖ρ.w‖ ≤ K) :
    FastJet S ρ r (4*(K*A)*A) m.crossing :=
  a.y.fst.mul (a.y.snd.plain b)

/-- If the tone `m` has weighted size `A` and the time weight satisfies `‖ρ.w‖ ≤ K`, then the scalar
`m.extra = Y₀ · H₀` satisfies `Fast S ρ r (4·(K·A)·A)`. -/
lemma Size.extra (a : m.Size S ρ r A) (b : ‖ρ.w‖ ≤ K) :
    Fast S ρ r (4*(K*A)*A) m.extra :=
  (a.y.a.pair ((a.y.net a.heat).plain b)).mono (le_of_eq (by ring))

/-- The flux law for an emitted oscillation. If the tone `m` satisfies `m.Shape Γ ht F C n` (only
`(cof F) Y₀ = c ℓ` is used), has some weighted size (used for smoothness), and `(u, v) = (ψ, Ψ)` is
a profile with `∂_z Ψ = ψ`, then `Y = ψ Y₀` and `χ = Ψ c - ½ ψ² (Y₀)₁ (Y₀)₂` satisfy `areaLaw`:
`(cof F) Y - Y₁ ∂_z Y₂ ℓ = ∂_z χ ℓ`, with `ℓ = (-n₂, n₁)` and `F` lifted to `P × ℝ`. -/
lemma Shape.area (a : m.Shape Γ ht F C n) (b : m.Size S ρ r A)
    (h : Profile Γ ht r B u v) :
    areaLaw n (upM F) (m.emit u v).y.1 (m.emit u v).flow.1 := by
  have i : times (cof (upM F)) (upV m.y.1) =
      byScalar (up m.c.1) (perp (face n)) := congrArg upV a.mass
  have y := b.y.reg.a
  have t := (b.cross le_rfl).reg.a
  have g : Reg u := h.shape.smooth
  have d := h.integral.smooth
  change times (cof (upM F)) (byScalar u (upV m.y.1)) -
    byScalar ((u*up m.y.1.1) * dz (u*up m.y.1.2)) (perp (face n)) =
    byScalar (dz (v*up m.c.1 - halfSq u*up m.crossing.1)) (perp (face n))
  rw [times_byScalar,i,byScalar_mul,dz_reverse g y.y,
    dz_sub (reg_mul d b.c.reg.a.up) (reg_mul g.halfSq t.up),
    dz_reverse d b.c.reg.a,h.primitive,dz_reverse g.halfSq t,dz_halfSq g,sub_byScalar]
  have q : up m.crossing.1 = up m.y.1.1*up m.y.1.2 := rfl
  rw [q]
  congr 2
  ring

/-- The momentum law for an emitted oscillation. If the tone `m` satisfies `m.Shape Γ ht F C n`
(only `Fᵀ H₀ - Cᵀ Y₀ = α n` is used), has some weighted size (used for smoothness), and
`(u, v) = (ψ, Ψ)` is a profile with `∂_z Ψ = ψ`, then `Y = ψ Y₀`, `H₁ = Y'' - (0, ψ h) = ψ H₀` and
`π = Ψ α + ½ ψ² Y₀ · H₀` satisfy `momLaw`: `Fᵀ H₁ - Cᵀ Y + (∂_z Y · H₁) n = ∂_z π n`, with `F`, `C`
lifted to `P × ℝ`. -/
lemma Shape.mom (a : m.Shape Γ ht F C n) (b : m.Size S ρ r A)
    (h : Profile Γ ht r B u v) :
    momLaw n (upM F) (upM C) (m.emit u v).y.1
      (net (m.emit u v).heat (m.emit u v).y) (m.emit u v).press := by
  have i : times (turn (upM F)) (upV (net m.heat m.y)) -
      times (turn (upM C)) (upV m.y.1) = byScalar (up m.force) (face n) := congrArg upV a.law
  have t := (b.extra le_rfl).reg
  have g : Reg u := h.shape.smooth
  have d := h.integral.smooth
  have z : dzV (m.emit u v).y.1 = byScalar (dz u) (upV m.y.1) :=
    congrArg Prod.fst (dz_veil g b.y.reg)
  unfold momLaw
  rw [z]
  change times (turn (upM F)) (net (u*up m.heat) (veil u (upB m.y))) -
      times (turn (upM C)) (byScalar u (upV m.y.1)) + byScalar
        (pair (byScalar (dz u) (upV m.y.1)) (net (u*up m.heat) (veil u (upB m.y)))) (face n) =
    byScalar (dz (v*up m.force + halfSq u*up m.extra)) (face n)
  rw [net_veil,show net (up m.heat) (upB m.y) = upV (net m.heat m.y) from rfl,
    times_byScalar,times_byScalar,←byScalar_sub,i,byScalar_mul,byScalar_pair,pair_byScalar,
    dz_add (reg_mul d b.force.reg.up) (reg_mul g.halfSq t.up),
    dz_reverse d b.force.reg,h.primitive,dz_reverse g.halfSq t,dz_halfSq g,add_byScalar]
  rw [← mul_assoc (dz u), mul_comm (dz u) u]
  rfl

end Tone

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
namespace Tone
variable {m : Tone P T}

/-- A tone with the right shape emits a packet. If `m` satisfies `m.Shape` for the deformation
matrix `F = I + DX` (`frame ι X.1`) and `C = D (net θ X)` of a background `(θ, X)`, has some
weighted size, and `(u, v)` is a `Profile`, then the signal `m.emit u v` satisfies
`Signal.Packet ι Γ ht θ X n`: its time-jet structure, vanishing at time `0`, periodicity under
`Γ × ℤ`, and the flux and momentum laws `Shape.area`, `Shape.mom`. -/
lemma Shape.packet (a : m.Shape Γ ht (frame ι X.1) (D ι (net θ X)) n)
    (b : m.Size S ρ r A) (h : Profile Γ ht r B u v) :
    (m.emit u v).Packet ι Γ ht θ X n := by
  have yc : Varies ht m.crossing := a.yRun.fst.mul a.yRun.snd
  have yp : Recurs Γ m.crossing := a.yPer.fst.mul a.yPer.snd
  have ye : Repeats Γ m.extra := a.yPer.a.pair (a.yPer.net a.heatPer)
  have yz : Gone m.crossing.1 (start ht) := a.yZero.fst.mul' _
  exact ⟨a.yRun.up.veil h.fixed,a.yZero.up.byScalar u,h.fixed.prod a.frozen.up,
    (a.cRun.up.mark h.fixedI).sub (yc.up.mark h.fixed.halfSq),
    (a.cZero.up.mul v).sub (yz.up.mul (halfSq u)),
    a.yPer.up.veil h.per,h.per.mul a.heatPer.up,
    (a.cPer.up.mark h.perI).sub (yp.up.mark h.per.halfSq),
    (h.perI.mul a.forcePer.up).add (h.per.halfSq.mul ye.up),a.area b h,a.mom b h⟩

/-- The size constant `B·A + B·B·(4·(K·A)·A)` for the signal emitted by a tone of weighted size `A`
with a profile of size `B`, when the time weight is bounded by `K`: `B·A` bounds the terms linear in
the profile and `B²·4KA²` the quadratic corrections (`Tone.Size.main`). -/
def price (K A B : ℝ) := B*A+B*B*(4*(K*A)*A)

/-- Size of an emitted oscillation. If the tone `m` has weighted size `A` on `S` with time weight
`ρ`, `(u, v)` is a profile of size `B` and `‖ρ.w‖ ≤ K`, then the signal `m.emit u v` satisfies
`Signal.Main S ρ r (price K A B)`: its displacement body, temperature, flux jet and pressure, and
also the `z`-derivatives of the displacement body and of the temperature, vanish outside the tube
`S × ℝ` and have weighted Gevrey-2 size at most `price K A B`. -/
lemma Size.main (b : m.Size S ρ r A) (h : Profile Γ ht r B u v) (k : ‖ρ.w‖ ≤ K) :
    (m.emit u v).Main S ρ r (price K A B) := by
  have ka := (norm_nonneg _).trans k
  have aa := b.heat.nn
  have ba := h.shape.nn
  have x : B*A ≤ price K A B := le_add_of_nonneg_right (by positivity)
  refine ⟨⟨(b.y.up.veil h.shape).mono x, (b.heat.up.mul' h.shape).mono x,
    (b.c.up.mark h.integral).sub ((b.cross k).up.mark h.shape.halfSq),
    (b.force.up.mul' h.integral).add ((b.extra k).up.mul' h.shape.halfSq)⟩,?_,?_⟩
  · change FastBody _ _ _ _ (dzB (veil u (upB m.y)))
    rw [dz_veil h.shape.smooth b.y.reg]
    exact (b.y.up.veil h.slope).mono x
  change Fast _ _ _ _ (dz (u*up m.heat))
  rw [dz_reverse h.shape.smooth b.heat.reg]
  exact (b.heat.up.mul' h.slope).mono x

end Tone

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section
variable {R : Type*} [CommRing R]

/-- The triple `(J l, J' l, J'' l)` obtained by applying each of the three matrices of
`J = (J, J', J'')` to the same vector `l`. -/
def arm (J : Triple (Quad R)) (l : Duo R) :=
  on3 (fun F => times F l) J

/-- The coefficient triple `(-b W₂, W' · W + W · W', W · W)` attached to a triple `W = (W, W', W'')`
of vectors and a scalar `b`, where `W₂` is the second component of `W`. Paired with a jet
`(a, a', a'')` as in `ode` it gives the operator `(p a')' - q a` with `p = |W|²` and `q = b W₂`,
when `W'` is the derivative of `W`. -/
def polar (W : Triple (Duo R)) (b : R) : Triple R :=
  (-(b*W.1.2),pair W.2.1 W.1 + pair W.1 W.2.1,pair W.1 W.1)

/-- The vector `Fᵀ (Y'' - (0, h)) - Cᵀ Y` for matrices `F`, `C`, a scalar `h` and a triple
`Y = (Y, Y', Y'')` of vectors: the left side of the momentum relation of `Tone.Shape.law`. -/
def traction (F C : Quad R) (h : R) (Y : Triple (Duo R)) :=
  times (turn F) (Y.2.2 - (0,h)) - times (turn C) Y.1

/-- The middle entry of the Leibniz product `jetBy a W` of a scalar triple `a = (a, a', a'')` and a
vector triple `W = (W, W', W'')` is `a' W + a W'`. -/
lemma jetBy_d (a : Triple R) (W : Triple (Duo R)) :
    (jetBy a W).2.1 = byScalar a.2.1 W.1 + byScalar a.1 W.2.1 := rfl

/-- The last entry of the Leibniz product `jetBy a W` is `a'' W + (2 a' W' + a W'')`. -/
lemma jetBy_dd (a : Triple R) (W : Triple (Duo R)) :
    (jetBy a W).2.2 = byScalar a.2.2 W.1 + (byScalar (2*a.2.1) W.2.1 + byScalar a.1 W.2.2) := by
  apply Prod.ext <;>
    simp only [jetBy,rows,parallel,acrossRow,jetMul,byScalar,Prod.fst_add,Prod.snd_add] <;> ring

/-- Two quarter turns are a half turn: `perp (perp x) = -x`. -/
lemma perp_perp (x : Duo R) : perp (perp x) = -x := by apply Prod.ext <;> simp [perp]

/-- Expansion of `y` in the orthogonal frame `x`, `perp x` of a pair over a commutative ring:
`(x · y) x + (perp x · y) perp x = (x · x) y`. -/
lemma basis_identity (x y : Duo R) :
    byScalar (pair x y) x + byScalar (pair (perp x) y) (perp x) = byScalar (pair x x) y := by
  apply Prod.ext <;> simp only [pair,perp,byScalar,Prod.fst_add,Prod.snd_add] <;> ring

/-- If `a (x · x) = 1` and `y` is orthogonal to `perp x`, then `y` is the multiple `(a (x · y)) x`
of `x`. -/
lemma axial {x y : Duo R} {a : R} (h : a * pair x x = 1) (e : pair (perp x) y = 0) :
    y = byScalar (a*pair x y) x := by
  have i := basis_identity x y
  rw [e,zero_byScalar,add_zero] at i
  rw [←byScalar_mul, i, byScalar_mul,h,one_byScalar]

/-- If `det J = 1` for the first matrix of the triple `J`, then for every scalar triple `a` and
vector `l` the first entry `a (J l)` of `jetBy a (arm J l)` satisfies `(cof J)(a (J l)) = a l`. This
is the flux relation `(cof F) Y₀ = c ℓ` for `Y₀ = c F ℓ`. -/
lemma axial_mass {J : Triple (Quad R)} (h : det J.1 = 1) (a : Triple R) (l : Duo R) :
    times (cof J.1) (jetBy a (arm J l)).1 = byScalar a.1 l := by
  change times _ (byScalar a.1 (times J.1 l)) = _
  rw [times_byScalar,cof_times,h,one_byScalar]

/-- Reduction of the tangential momentum relation to a scalar equation. Let `W = (W, W', W'')` with
`W = F l` and `W'' - C l = (0, -b)`. Then for every scalar triple `a = (a, a', a'')` and scalar `h`,
the dot product of `l` with `traction F C h (jetBy a W)` equals `(polar W b) · (a, a', a'') - W₂ h`,
where `W₂` is the second component of `W`. -/
lemma axial_force {W : Triple (Duo R)} {l : Duo R} {F C : Quad R} {b : R}
    (e : times F l = W.1) (d : W.2.2 - times C l = (0,-b)) (a : Triple R) (h : R) :
    pair l (traction F C h (jetBy a W)) =
      (polar W b).1*a.1 + (polar W b).2.1*a.2.1 + (polar W b).2.2*a.2.2 - W.1.2*h := by
  have eq : W.2.2 = (0,-b) + times C l := sub_eq_iff_eq_add.mp d
  rw [traction,pair_minus,←times_pair,←times_pair,e,jetBy_dd,eq]
  change pair W.1 _ - pair (times C l) (byScalar a.1 W.1) = _
  simp only [polar,pair,byScalar,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  ring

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
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The constant field `lit d` takes the value `d` at every parameter `p` and time `t`. -/
lemma lit_apply (p : P) (t : Time T) (d : ℝ) : lit d p t = d := rfl

/-- A constant field `lit c` is time-independent. -/
lemma Step.lit (ht : 0<T) (c : ℝ) : Step ht (Fiber.lit (P:=P) c) 0 := by
  rw [Fiber.lit,Algebra.algebraMap_eq_smul_one]
  simpa only [smul_zero] using (Step.one (P:=P) ht).scale c

/-- The constant vector field `face n` with value `n` is time-independent. -/
lemma Moves.face (ht : 0<T) (n : Plane) : Moves ht (Fiber.face (P:=P) n) 0 :=
  ⟨Step.lit ht _,Step.lit ht _⟩

/-- If the vector field `x` is time-independent, then so is its rotation `perp x = (-x₂, x₁)`. -/
lemma Moves.quiet (a : Moves ht x 0) : Moves ht (Fiber.perp x) 0 :=
  ⟨by simpa only [Fiber.perp,Prod.snd_zero,Prod.fst_zero,neg_zero] using a.y.neg,a.x⟩

/-- If the matrix field `G` is the entrywise time derivative of `F` and the vector field `x` is
time-independent, then `G x` is the time derivative of `F x`. -/
lemma Evolves.fixed (a : Evolves ht F G) (b : Moves ht x 0) :
    Moves ht (Fiber.times F x) (Fiber.times G x) := by
  simpa only [times_zero,add_zero] using a.times b

/-- If `J = (J, J', J'')` is a jet in time of matrix fields and the vector field `x` is
time-independent, then `arm J x = (J x, J' x, J'' x)` is a motion. -/
lemma Changes.arm (a : Changes ht J) (b : Moves ht x 0) :
    Motion ht (Fiber.arm J x) := ⟨a.pos.fixed b,a.vel.fixed b⟩

/-- If the scalar field `f` vanishes at time `t` (at every parameter), then so does the vector field
`f·x`, for any vector field `x`. -/
lemma Gone.byVec (a : Gone f t) (x : Vec P T) : Vanishes (byScalar f x) t :=
  Vanishes.mk (a.mul' x.1) (a.mul' x.2)

/-- For a nonzero `n ∈ ℝ²` the square `pair n n = n₁² + n₂²` is positive. -/
lemma pair_pos {n : Plane} (h : n ≠ 0) : 0 < pair n n := by
  by_contra! e
  unfold pair at e
  apply h
  apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
    nlinarith [mul_self_nonneg n.1,mul_self_nonneg n.2]

/-- The dot product of the constant vector field `face n` with itself is the constant field with
value `n · n`. -/
lemma pair_face (n : Plane) : pair (face (P:=P) (T:=T) n) (face n) = lit (pair n n) := by
  simp only [face,pair,lit,map_add,map_mul]

/-- For `n ≠ 0`, the constant field `(n · n)⁻¹` times `face n · face n` is the constant field
`1`. -/
lemma inv_face (h : n ≠ 0) :
    lit ((pair n n)⁻¹) * pair (face (P:=P) (T:=T) n) (face n) = 1 := by
  rw [pair_face,lit,lit,← map_mul,inv_mul_cancel₀ (pair_pos h).ne',map_one]

end

omit [NormedSpace ℝ P] in
/-- A constant field `lit c` is invariant under translation by any set `Γ`. -/
lemma Repeats.lit (c : ℝ) : Repeats Γ (Fiber.lit (T:=T) c) := fun _ _ _ => rfl

omit [NormedSpace ℝ P] in
/-- The constant vector field `face n` is invariant under translation by any set `Γ`. -/
lemma Periods.face (n : Plane) : Periods Γ (Fiber.face (T:=T) n) :=
  ⟨Repeats.lit _,Repeats.lit _⟩

omit [NormedSpace ℝ P] in
/-- If the entries of the three matrix fields of `J` and the components of the vector field `x` are
invariant under translation by `Γ`, then so are the components of `arm J x`. -/
lemma CyclicMat.arm (a : CyclicMat Γ J) (b : Periods Γ x) : Cyclic Γ (Fiber.arm J x) :=
  ⟨b.times a.a,b.times a.b,b.times a.c⟩

omit [NormedSpace ℝ P] in
/-- If the components of the body `X` and the scalar field `f` are invariant under translation by
`Γ`, then so are the three entries of `polar X f`. -/
lemma Cyclic.polar (a : Cyclic Γ X) (b : Repeats Γ f) : Recurs Γ (Fiber.polar X f) :=
  ⟨(b.mul a.a.y).neg,(a.b.pair a.a).add (a.a.pair a.b),a.a.pair a.a⟩

/-- If every entry of the three matrix fields of `J` satisfies the multiplier bound `Mult ι r A`
(a Gevrey-2 bound of radius `r` and size `A` in the sup norm over time, with bounded continuous
restrictions to the fibers `p + ι(ℝ²)`; this is `TensorSup ι r A J`) and both components of the
vector field `x` satisfy `Mult ι r B`, then all components of `arm J x = (J x, J' x, J'' x)`
satisfy `Mult ι r (2·A·B)`. -/
lemma TensorSup.arm (a : TensorSup ι r A J) (b : Uniform ι r B x) :
    BodySup ι r (2*A*B) (Fiber.arm J x) :=
  ⟨b.times a.a,b.times a.b,b.times a.c⟩

/-- If all six components of the body `X` satisfy the multiplier bound `Mult ι r A`
(`BodySup ι r A X`), then they satisfy the plain Gevrey-2 bound `Bound r A` (`BBody r A X`). -/
lemma BodySup.bound (a : BodySup ι r A X) : BBody r A X := ⟨a.a.bound,a.b.bound,a.c.bound⟩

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
/-- The body `(F ℓ, F' ℓ, F'' ℓ)` for a matrix jet `J = (F, F', F'')` and the constant vector
`ℓ = perp (face n) = (-n₂, n₁)`. Its first entry is the companion's direction `w = F ℓ` of the
displacement `Y₀ = c w`. -/
def branch (J : Tensor P T) (n : Plane) : Body P T := arm J (perp (face n))

/-- The scalar field `-(x · ℓ)` with `ℓ = (-n₂, n₁)`, i.e. `n₂ x₁ - n₁ x₂`. For `x = ∇θ` it plays
the role of the coefficient `β` of the scalar amplitude equation. -/
def pitch (x : Vec P T) (n : Plane) := -pair x (perp (face n))

/-- The coefficient jet `polar (branch J n) (pitch x n) = (-β w₂, w' · w + w · w', w · w)` of the
scalar amplitude equation, with `w = F ℓ` and `β = pitch x n`. -/
def pitchJet (J : Tensor P T) (x : Vec P T) (n : Plane) := polar (branch J n) (pitch x n)

/-- The normal coefficient `(n · n)⁻¹ (n · (Fᵀ (Y'' - (0, h)) - Cᵀ Y))` of the traction
`traction F C h Y` along the carrier `n`. It is the scalar `α` of `Fᵀ H₀ - Cᵀ Y₀ = α n` once the
traction is known to be parallel to `n`. -/
def normal (F C : Mat P T) (n : Plane) (h : Field P T) (Y : Body P T) :=
  lit ((pair n n)⁻¹) * pair (face n) (traction F C h Y)

/-- The tone built from a scalar amplitude jet `a = (c, c', c'')`: its displacement body is the
Leibniz product `jetBy a (branch J n)`, i.e. the jets of `Y₀ = c w` with `w = F ℓ`, its temperature
amplitude is `h`, and its scalar `α` is the normal coefficient `normal J.1 C n h` of the resulting
traction. -/
def chord (J : Tensor P T) (C : Mat P T) (n : Plane) (h : Field P T) (a : Jet P T) :
    Tone P T where
  c := a
  y := jetBy a (branch J n)
  heat := h
  force := normal J.1 C n h (jetBy a (branch J n))

omit [NormedSpace ℝ P] in
/-- If the components of `x` are invariant under translation by `Γ`, then so is `pitch x n`. -/
lemma Periods.pitch (h : Periods Γ x) (n : Plane) : Repeats Γ (Fiber.pitch x n) :=
  (h.pair (Periods.face n).perp).neg

omit [NormedSpace ℝ P] in
/-- If the entries of the matrix jet `J` are invariant under translation by `Γ`, then so are the
components of `branch J n`. -/
lemma CyclicMat.branch (h : CyclicMat Γ J) (n : Plane) : Cyclic Γ (Fiber.branch J n) :=
  h.arm (Periods.face n).perp

omit [NormedSpace ℝ P] in
/-- If the entries of the matrix jet `J` and the components of `x` are invariant under translation
by `Γ`, then so are the three entries of `pitchJet J x n`. -/
lemma CyclicMat.pitchJet (h : CyclicMat Γ J) (b : Periods Γ x) (n : Plane) :
    Recurs Γ (Fiber.pitchJet J x n) := (h.branch n).polar (b.pitch n)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `J` is a jet in time of matrix fields, then `branch J n = (F ℓ, F' ℓ, F'' ℓ)` is a motion. -/
lemma Changes.branch (h : Changes ht J) (n : Plane) : Motion ht (Fiber.branch J n) :=
  h.arm (Moves.face ht n).quiet

omit [NormedSpace ℝ P] in
/-- If the components of the body `Y`, the entries of the matrices `F` and `C`, and the field `h`
are invariant under translation by `Γ`, then so is the normal coefficient `normal F C n h Y`. -/
lemma Cyclic.normal (v : Cyclic Γ Y) (i : PeriodicMat Γ F) (j : PeriodicMat Γ C)
    (q : Repeats Γ h) (n : Plane) : Repeats Γ (Fiber.normal F C n h Y) :=
  (Repeats.lit _).mul ((Periods.face n).pair (((v.net q).times i.turn).sub (v.a.times j.turn)))

/-- The relation `J'' - C = (0, x)` between the third matrix `J''` of the triple `J`, a matrix `C`
and a vector `x`, where matrices are pairs of rows: the first rows of `J''` and `C` agree and their
second rows differ by `x`. It holds for `J = frames ι X`, `C = D (X'' - (0, θ))` and `x = ∇θ`
(`tangent_net`). -/
def tangent (J : Tensor P T) (C : Mat P T) (x : Vec P T) :=
  J.2.2-C = (0,x)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `J'' - C = (0, x)` (`tangent J C x`), then for every vector field `l` one has
`J'' l - C l = (0, x · l)`. -/
lemma tangent.axis (q : tangent J C x) (l : Vec P T) :
    times J.2.2 l - times C l = (0,pair x l) := by
  have z : J.2.2 = (0,x) + C := sub_eq_iff_eq_add.mp q
  rw [z]
  apply Prod.ext <;> simp [times,pair]
  ring

/-- The scalar amplitude equation produces a tone of the right shape. Assume `det J.1 = 1`,
`J.2.2 - C = (0, x)`, `J` is a jet in time, `h` is time-independent, `J`, `C`, `h` are `Γ`-periodic
and `n ≠ 0`. Let `a = (c, c', c'')` be a `Γ`-periodic jet in time with `c(0) = c'(0) = 0` solving
`ode (pitchJet J x n) a = w₂ h`, where `w = F ℓ = (branch J n).1`. Then `chord J C n h a` satisfies
`Tone.Shape Γ ht J.1 C n`: in particular `(cof F) Y₀ = c ℓ` and `Fᵀ H₀ - Cᵀ Y₀ = α n` for
`Y₀ = c w`. The scalar equation says exactly that the traction is orthogonal to `ℓ`. -/
lemma chord_shape (d : det J.1 = 1) (v : tangent J C x)
    (j : Changes ht J) (z : Step ht h 0) (p : CyclicMat Γ J)
    (q : PeriodicMat Γ C) (t : Repeats Γ h) (i : n ≠ 0)
    (m : Ends ht false a) (r' : Recurs Γ a)
    (k : ode (pitchJet J x n) a = (branch J n).1.2 * h) :
    (chord J C n h a).Shape Γ ht J.1 C n := by
  have y := (p.branch n).byJet r'
  refine ⟨m.run,(j.branch n).byJet m.run,z,m.init,m.init.byVec _,r',y,t,
    y.normal p.a q t n,axial_mass d a _,?_⟩
  apply axial (inv_face i)
  change pair (perp (face n)) (traction J.1 C h (jetBy a (branch J n))) = 0
  have w : (branch J n).2.2 - times C (perp (face n)) = (0,-pitch x n) := by
    rw [pitch,neg_neg]
    exact v.axis _
  rw [axial_force rfl w]
  exact sub_eq_zero.mpr k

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
/-- The gradient of the zero field is zero. -/
lemma grad_zero (ι : Hom Plane P) : grad ι (0 : Field P T) = 0 :=
  Prod.ext (col_zero _) (col_zero _)

/-- For a body `X` with `C^∞` components and a `C^∞` temperature `θ`, the matrices `D X''` and
`D (X'' - (0, θ))` differ by `(0, ∇θ)`: `tangent (frames ι X) (D ι (net θ X)) (grad ι θ)`. -/
lemma tangent_net (ι : Hom Plane P) (a : Nice X) (b : Reg θ) :
    tangent (frames ι X) (D ι (net θ X)) (grad ι θ) := by
  have f : Good (forcing θ) := ⟨contDiff_const,b⟩
  have d : D ι (forcing θ) = (0, grad ι θ) := Prod.ext (grad_zero _) rfl
  change D ι X.2.2 - D ι (X.2.2-forcing θ) = _
  rw [D_sub ι a.c f,sub_sub_cancel,d]

/-- The hypotheses on a background `(J, C, x)` (a matrix jet, a matrix and a vector field; in the
application `frames ι X`, `D (net θ X)` and `∇θ`) under which the scalar amplitude equation yields a
tone of the right shape: see `Sheet.strike`. -/
structure Sheet (Γ : Set P) (ht : 0<T) (J : Tensor P T) (C : Mat P T) (x : Vec P T) : Prop where
  /-- `J = (F, F', F'')` is a jet in time of matrix fields. -/
  change : Changes ht J
  /-- The first matrix has determinant one: `det F = 1`. -/
  area : det J.1 = 1
  /-- The relation `J.2.2 - C = (0, x)`. -/
  tangent : Fiber.tangent J C x
  /-- The vector field `x` does not depend on time. -/
  still : Moves ht x 0
  /-- All entries of the three matrices of `J` are invariant under translation by `Γ`. -/
  rep : CyclicMat Γ J
  /-- All entries of `C` are invariant under translation by `Γ`. -/
  repC : PeriodicMat Γ C
  /-- Both components of `x` are invariant under translation by `Γ`. -/
  repX : Periods Γ x

/-- An exact solution gives a sheet. If `(θ, X)` satisfies `Exact ι Γ ht θ X`, `X` has `C^∞`
components, and `θ` is `C^∞` and time-independent, then
`Sheet Γ ht (frames ι X) (D ι (net θ X)) (grad ι θ)` holds. -/
lemma Exact.sheet (a : Exact ι Γ ht θ X) (d : Nice X) (k : Reg θ) (m : Step ht θ 0) :
    Sheet Γ ht (frames ι X) (D ι (net θ X)) (grad ι θ) := by
  have s := m.grad k (show Reg (0 : Field P T) from contDiff_const) ι
  rw [grad_zero] at s
  exact ⟨a.path.frames d ι,a.area,tangent_net ι d k,s,a.repeatX.frames ι,
    (a.repeatX.net a.repeatT).D ι,a.repeatT.grad ι⟩

variable {U' : P → Transverse.Datum T K false}

/-- The tone `chord J C n h a` whose amplitude jet `a` is the solution, selected by the family `U'`
of initial-value scalar data (boundary condition `false`: zero value and zero derivative at time
`0`), of the scalar equation with right-hand side `w₂ h`, where `w₂ = (branch J n).1.2` is the
second component of `w = F ℓ`. -/
def strike (J : Tensor P T) (C : Mat P T) (n : Plane)
    (U' : P → Transverse.Datum T K false) (h : Field P T) :=
  chord J C n h (answer U' ((branch J n).1.2 * h))

/-- On a sheet `(J, C, x)` with `n ≠ 0`, if the coefficient jet of the scalar datum `U' p` is
`pitchJet J x n` at every parameter `p`, and `h` is time-independent and `Γ`-periodic, then the tone
`strike J C n U' h` satisfies `Tone.Shape Γ ht J.1 C n`. -/
lemma Sheet.strike (l : Sheet Γ ht J C x) (i : n ≠ 0)
    (d : ∀ p, (U' p).a = encode (pitchJet J x n) p)
    (z : Step ht h 0) (t : Repeats Γ h) :
    (Fiber.strike J C n U' h).Shape Γ ht J.1 C n := by
  have v := answer_spec ht d ((branch J n).1.2 * h)
  have o := answer_repeat d (l.rep.pitchJet l.repX n) (((l.rep.branch n).a.y).mul t)
  exact chord_shape l.area l.tangent l.change z l.rep l.repC t i v.1 o v.2.1

omit [NormedSpace ℝ P] in
/-- On a sheet `(J, C, x)` the scalar field `pitch x n` is time-independent. -/
lemma Sheet.frozen (l : Sheet Γ ht J C x) (n : Plane) : Step ht (pitch x n) 0 := by
  have q := (Moves.face (P:=P) ht n).quiet
  have b := ((l.still.x.prod q.x).add (l.still.y.prod q.y)).neg
  rw [add_zero,neg_zero] at b
  exact b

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
variable {U' : P → Transverse.Datum T K false}

/-- The size constant `W + y + B + f` of `chord_size`, with `y = 4·(2·A·A)·W` bounding the
displacement body and `f = A·(2·A·(2·A·(y + B) + 2·A·y))` the scalar `α`; here `A` bounds the
background and the carrier, `B` the temperature amplitude and `W` the amplitude jet. -/
def chordCost (A B W : ℝ) :=
  let y := 4*(2*A*A)*W
  let f := A*(2*A*(2*A*(y+B)+2*A*y))
  W+y+B+f

/-- Size of a chord. If the background satisfies `Band ι r A J C x`, the carrier satisfies `‖n‖ ≤ A`
and `|(n · n)⁻¹| ≤ A`, the temperature amplitude `h` satisfies `Fast S ρ r B` and the amplitude jet
`a` satisfies `FastJet S ρ r M`, then the tone `chord J C n h a` has weighted size
`chordCost A B M`. -/
lemma chord_size (q : Band ι r A J C x) (b : ‖n‖ ≤ A) (i : |(pair n n)⁻¹| ≤ A)
    (v : Fast S ρ r B h) (u : FastJet S ρ r M a) :
    (chord J C n h a).Size S ρ r (chordCost A B M) := by
  have j := Uniform.face ι T v.rad b
  have w : BBody r (2*A*A) (branch J n) := (q.flow.arm j.perp).bound
  have y := u.byBody w
  have p := ((y.net v).times q.flow.a.bound.turn).sub (y.a.times q.net.bound.turn)
  have m := ((Mult.lit ι T _ v.rad).mono i).sup
  have c := (p.pair' j.bound).mul' m
  have a₀ := v.nn
  have a₁ := u.a.nn
  have a₂ := y.a.x.nn
  have a₃ := c.nn
  refine ⟨u.mono ?_,y.mono ?_,v.mono ?_,c.mono ?_⟩ <;>
    unfold chordCost <;> linarith only [a₀,a₁,a₂,a₃]

/-- The size constant of `Band.strike`: `chordCost A B W` with the amplitude bound
`W = modeCost T K M · ((2·A·A)·B)` supplied by the scalar solution operator applied to the
right-hand side `w₂ h`. -/
def strikeCost (T K M A B : ℝ) := chordCost A B (modeCost T K M*((2*A*A)*B))

/-- Size of a strike. If the background satisfies `Band ι r A J C x`, `‖n‖ ≤ A`, `|(n · n)⁻¹| ≤ A`,
the temperature amplitude `h` satisfies `Fast S ρ r B`, and the scalar data `U'` with coefficient
jet `pitchJet J x n` satisfy `ModeBound S ρ r N M`, then the tone `strike J C n U' h` has weighted
size `strikeCost T K M A B`. -/
lemma Band.strike (q : Band ι r A J C x) (b : ‖n‖ ≤ A) (i : |(pair n n)⁻¹| ≤ A)
    (v : Fast S ρ r B h) (e : ModeBound S ρ r N M (pitchJet J x n) U') :
    (Fiber.strike J C n U' h).Size S ρ r (strikeCost T K M A B) := by
  have w : BBody r (2*A*A) (branch J n) :=
    (q.flow.arm (Uniform.face ι T v.rad b).perp).bound
  exact chord_size q b i v (e.solve (v.mul' w.a.y))

/-- The weighted size of a tone is monotone in the constant: `m.Size S ρ r A` and `A ≤ B` give
`m.Size S ρ r B`. -/
lemma Tone.Size.mono {m : Tone P T} (a : m.Size S ρ r A) (i : A ≤ B) : m.Size S ρ r B :=
  ⟨a.c.mono i,a.y.mono i,a.heat.mono i,a.force.mono i⟩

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

/-- If `f` vanishes outside `S` and has the Gevrey-2 bound `Bound r A`, and `0 ≤ e`, `0 ≤ K` satisfy
`e ≤ K · ρ.w t` for all times `t`, then `e • f` has the weighted bound `Fast S ρ r (K·A)`: the small
factor `e` pays for the division by the weight. -/
lemma Fast.floor (a : Inside S f) (b : Bound r A f) (h : 0≤e) (k : 0≤K)
    (i : ∀ t, e ≤ K*ρ.w t) : Fast S ρ r (K*A) (e • f) := by
  have c : ‖e • ρ.inv‖ ≤ K := by
    apply (ContinuousMap.norm_le _ k).mpr
    intro t
    change ‖e * (ρ.w t)⁻¹‖ ≤ K
    have p := ρ.pos t
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_mul_inv,
      div_le_iff₀ p]
    exact i t
  refine ⟨fun p m => by rw [Pi.smul_apply,a p m,smul_zero],?_⟩
  have q : unweight ρ (e • f) = fun p => ContinuousLinearMap.mul ℝ (Line T) (e • ρ.inv) (f p) := by
    funext p
    change ρ.inv * (e • f p) = (e • ρ.inv) * f p
    rw [mul_smul_comm,smul_mul_assoc]
  rw [q]
  exact b.map _ (mul_norm_line c)

/-- For a beam `d` with constant `l` and `e > 0`, if `f` vanishes outside `S` and has the Gevrey-2
bound `Bound r A`, then `e • f` satisfies `Fast S ρ r (l·A)` for the time weight
`ρ = gauges (d.first u) 0`, the weight `e · d.amp 0` of the initial-value datum at the parameter
`0`. -/
lemma Beam.heat (d : Beam ht M H l β) (u : 0<e) (a : Inside S f) (b : Bound r A f) :
    Fast S (gauges (d.first u) 0) r (l*A) (e • f) :=
  Fast.floor a b u.le (d.data 0).lp.le (d.impulse u 0)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A constant multiple `c • h` of a time-independent field `h` is time-independent. -/
lemma Step.scaled (a : Step ht h 0) (c : ℝ) : Step ht (c • h) 0 := by
  simpa only [smul_zero] using a.scale c

/-- The vector field `x + h n`, with `n` the constant vector field `face n`. With `x` the lifted
`∇θ` and `h` the angular derivative `(∂_z ψ) h` of the temperature of the emitted wave it is the
principal temperature gradient `Signal.heatStar` (`Tone.Size.hot`). -/
def heatHat (x : Vec P T) (h : Field P T) (n : Plane) :=
  x + byScalar h (face n)

/-- The matrix field `C + z ⊗ n`, where `(z ⊗ n)ᵢⱼ = zᵢ nⱼ`. With `C` the lifted `D (net θ X)` and
`z` the angular derivative `(∂_z ψ) H₀` of the net acceleration of the emitted wave it is the
principal matrix `Signal.netStar` (`Tone.Size.net`). -/
def netHat (C : Mat P T) (z : Vec P T) (n : Plane) :=
  C + outer z (face n)

/-- The matrix jet `J + (Y ⊗ n, Y' ⊗ n, Y'' ⊗ n)` for a body `Y = (Y, Y', Y'')`. With `J` the
lifted `frames ι X` and `Y` the angular derivative `(∂_z ψ) (Y₀, Y₀', Y₀'')` of the displacement
body of the emitted wave it is the principal deformation jet `Signal.flowStar`
(`Tone.Size.flow`). -/
def flowHat (J : Tensor P T) (Y : Body P T) (n : Plane) :=
  J + on3 (fun y => outer y (face n)) Y

namespace Tone
variable {m : Tone P T}

/-- For a tone `m` of some weighted size and a `C^∞` profile `u`, the principal deformation jet
`Signal.flowStar` of the emitted signal is `flowHat` of the lifted background jet `frames ι X` and
the body `(∂_z u) · (Y₀, Y₀', Y₀'')`. -/
lemma Size.flow (b : m.Size S ρ r A) (h : Reg u) (ι : Hom Plane P) (X : Body P T) (n : Plane) :
    (m.emit u v).flowStar ι X n =
    flowHat (upT (frames ι X)) (veil (dz u) (upB m.y)) n := by
  rw [Signal.flowStar,show (m.emit u v).y = veil u (upB m.y) from rfl,dz_veil h b.y.reg]
  rfl

/-- For a tone `m` of some weighted size and a `C^∞` profile `u`, the principal temperature gradient
`Signal.heatStar` of the emitted signal is `heatHat` of the lifted gradient `∇θ` and the scalar
`(∂_z u) h`. -/
lemma Size.hot (b : m.Size S ρ r A) (h : Reg u) (ι : Hom Plane P) (θ : Field P T) (n : Plane) :
    (m.emit u v).heatStar ι θ n =
    heatHat (upV (grad ι θ)) (dz u*up m.heat) n := by
  rw [Signal.heatStar,show (m.emit u v).heat = u*up m.heat from rfl,dz_reverse h b.heat.reg]
  rfl

/-- For a tone `m` of some weighted size and a `C^∞` profile `u`, the principal matrix
`Signal.netStar` of the emitted signal is `netHat` of the lifted matrix `D (net θ X)` and the vector
`(∂_z u) H₀`, where `H₀ = net m.heat m.y`. -/
lemma Size.net (b : m.Size S ρ r A) (h : Reg u) (ι : Hom Plane P) (θ : Field P T)
    (X : Body P T) (n : Plane) :
    (m.emit u v).netStar ι θ X n =
    netHat (upM (D ι (Fiber.net θ X))) (byScalar (dz u) (upV (Fiber.net m.heat m.y))) n := by
  have g : Good (veil u (upB m.y)).2.2 :=
    ⟨reg_mul h b.y.reg.c.x.up,reg_mul h b.y.reg.c.y.up⟩
  rw [Signal.netStar,show (m.emit u v).heat = u*up m.heat from rfl,
    show (m.emit u v).y = veil u (upB m.y) from rfl,
    dz_net g (reg_mul h b.heat.reg.up),dz_veil h b.y.reg,dz_reverse h b.heat.reg,net_veil]
  rfl

end Tone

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

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Two scalar fields with the same time derivative `h` that agree at time `0` are equal. -/
lemma Step.same (i : Step ht f h) (j : Step ht g h)
    (q : ∀ p, f p (start ht) = g p (start ht)) : f=g := by
  funext p
  apply ContinuousMap.ext
  intro t
  have e := (i p t).trans (j p t).symm
  rw [q] at e
  exact sub_left_injective e

/-- A time-independent field equals its value at time `0`: `f p t = f p 0` for all `p` and `t`. -/
lemma Step.time (i : Step ht f 0) (p : P) (t : Time T) : f p t = f p (start ht) := by
  have e := (i p t).trans (Rate.zero (E:=ℝ) ht t).symm
  exact sub_eq_zero.mp (e.trans (sub_self (0:ℝ)))

/-- If the jet `a = (a, a', a'')` is a jet in time with `a(0) = a'(0) = 0` (`Ends ht false a`) and
`f` is time-independent, then `mark f a` has the same properties. -/
lemma Ends.mark (h : Ends ht false a) (z : Step ht f 0) : Ends ht false (Fiber.mark f a) := by
  have i : Gone a.2.1 (start ht) := h.other
  exact ⟨h.run.mark z,h.init.mul f,i.mul f⟩

/-- The second-order pairing `ode a b = a₁ b₁ + a₂ b₂ + a₃ b₃` is homogeneous in the second jet:
`ode a (mark f b) = f · ode a b`. -/
lemma ode_mark (a b : Jet P T) (f : Field P T) : ode a (mark f b) = f * ode a b := by
  unfold ode mark on3
  ring

namespace Beam
variable (d : Beam ht M H l β)

/-- The first coordinate `x` of the ray of the beam `d`, as a field of the parameter `p` and
time. -/
def horizontal : Field P T := fun p => (d.ray p).x
/-- The second coordinate `y` of the ray of the beam `d`, as a field of the parameter `p` and
time. -/
def vertical : Field P T := fun p => (d.ray p).y
/-- The parameter `β` of the beam as a field: at each `p` the constant function of time with value
`β p`. -/
def bias (_d : Beam ht M H l β) : Field P T := fun p => β p • 1
/-- The amplitude jet `(c, c', c'')` of the beam `d` for a temperature amplitude `h`: at each
parameter, the solution with `c(0) = c'(0) = 0` (selected by the initial-value data `d.first u`,
`u : 0 < e`) of the scalar equation `ode d.coeff (c, c', c'') = x h`, i.e. `(p c')' - β x c = x h`
with `p = x² + y²` and `x = d.horizontal`. This is the companion's equation for `c`. -/
def hit (u : 0<e) (h : Field P T) := answer (d.first u) (d.horizontal*h)

/-- The field `d.bias` is time-independent. -/
lemma bias_step : Step ht d.bias 0 :=
  fun p => by
    have i := (Step.one (P:=P) ht).scaled (β p) p
    exact i

/-- `d.bias · d.horizontal = d.source`, i.e. the potential of the ray is `β x`. -/
lemma bias_mul : d.bias * d.horizontal = d.source := by
  funext p
  change (β p • (1 : Line T)) * (d.ray p).x = β p • (d.ray p).x
  rw [smul_mul_assoc,one_mul]

/-- The top coefficient `p = x² + y²` of `d.coeff` has time derivative the middle coefficient
`p'`. -/
lemma mass_step : Step ht d.coeff.2.2 d.coeff.2.1 := fun p => (d.ray p).dr

/-- The pulse component `A = d.seed` has time derivative `x B`, where `x = d.horizontal` and
`B = d.amp`. -/
lemma seed_step : Step ht d.seed (d.horizontal*d.amp) := fun p => (d.ray p).pulse.da
/-- The pulse component `A = d.seed` vanishes at time `0`. -/
lemma seed_gone : Gone d.seed (start ht) := fun p => (d.ray p).pulse.inactive

/-- The amplitude jet `d.hit u h` is a jet in time whose first two entries vanish at time `0`, for
every field `h`. -/
lemma hit_ends (u : 0<e) (h : Field P T) : Ends ht false (d.hit u h) :=
  (answer_spec ht (d.first_coeff u) _).1

/-- The amplitude jet solves the scalar equation: `ode d.coeff (d.hit u h) = d.horizontal · h`, for
every field `h`. -/
lemma hit_ode (u : 0<e) (h : Field P T) : ode d.coeff (d.hit u h) = d.horizontal*h :=
  (answer_spec ht (d.first_coeff u) _).2.1

/-- First amplitude identity, as jets. For a time-independent `h`,
`β (c, c', c'') = h (B - 1, B', B'')`, where `(c, c', c'') = d.hit u h` and
`(B - 1, B', B'') = (d.amp - 1, d.speed, d.accel)` is the solution for the right-hand side
`d.source`: both sides solve the same scalar equation with zero initial data, so they agree by
uniqueness. -/
lemma hit_amplitude (u : 0<e) (z : Step ht h 0) :
    mark d.bias (d.hit u h) = mark h (d.amp-1,d.speed,d.accel) := by
  have q := answer_spec ht (d.first_coeff u) (h*d.source)
  rw [←d.answer_eq u]
  refine Eq.trans (q.2.2 _ ((d.hit_ends u h).mark d.bias_step) ?_)
    (q.2.2 _ ((answer_spec ht (d.first_coeff u) d.source).1.mark z) ?_).symm
  · rw [ode_mark, d.hit_ode,←mul_assoc,d.bias_mul,mul_comm]
  rw [ode_mark,(answer_spec ht (d.first_coeff u) d.source).2.1]

end Beam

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

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Beam
variable (d : Beam ht M H l β)

/-- First amplitude identity `β c = h (B - 1)` of the companion: for a time-independent `h`,
`d.bias · c = h · (d.amp - 1)` with `c` the first entry of `d.hit u h`. -/
lemma zero_hit (u : 0<e) (z : Step ht h 0) :
    d.bias * (d.hit u h).1 = h * (d.amp-1) :=
  congrArg Prod.fst (d.hit_amplitude u z)

/-- Second amplitude identity `p c' = h A` of the companion: for a time-independent `h`,
`(x² + y²) · c' = h · d.seed`, with `c'` the middle entry of `d.hit u h`. Both sides have the same
time derivative and vanish at time `0`. -/
lemma hit_speed (u : 0<e) (z : Step ht h 0) :
    d.coeff.2.2 * (d.hit u h).2.1 = h * d.seed := by
  have m := d.hit_ode u h
  have f := d.zero_hit u z
  change (-(d.source))*(d.hit u h).1 + d.coeff.2.1*(d.hit u h).2.1 +
    d.coeff.2.2*(d.hit u h).2.2 = _ at m
  have b := d.hit_ends u h
  have a : Gone (d.hit u h).2.1 (start ht) := b.other
  have w : d.coeff.2.1*(d.hit u h).2.1 + d.coeff.2.2*(d.hit u h).2.2 =
      h * (d.horizontal*d.amp) := by
    rw [←d.bias_mul] at m
    linear_combination m + d.horizontal*f
  have g := d.mass_step.mul b.run.vel
  rw [w] at g
  exact g.same (z.const_mul d.seed_step) (fun p =>
    ((a.mul d.coeff.2.2) p).trans ((d.seed_gone.mul h) p).symm)

/-- For a time-independent `h`, the amplitude jet `(c, c', c'') = d.hit u h` satisfies
`p c'' = x (h B) - p' c'`, with `p = x² + y²`, `x = d.horizontal` and `B = d.amp`. -/
lemma hit_pressure (u : 0<e) (z : Step ht h 0) :
    d.coeff.2.2*(d.hit u h).2.2 =
    d.horizontal*(h*d.amp) - d.coeff.2.1*(d.hit u h).2.1 := by
  have m := d.hit_ode u h
  change (-(d.source))*(d.hit u h).1 + d.coeff.2.1*(d.hit u h).2.1 +
    d.coeff.2.2*(d.hit u h).2.2 = _ at m
  rw [←d.bias_mul] at m
  linear_combination m + d.horizontal*(d.zero_hit u z)

/-- The beam `d` follows the vector triple `W = (W, W', W'')` rotated by a quarter turn: the ray
covector is `(x, y) = (W₂, -W₁) = -perp W`, its time derivative is `(v, w) = (W'₂, -W'₁)`, and the
parameter field `d.bias` equals `b`. No condition is imposed on `W''`. -/
structure Tracks (W : Body P T) (b : Field P T) : Prop where
  /-- The first coordinate of the ray is the second component of `W`. -/
  x : d.horizontal = W.1.2
  /-- The second coordinate of the ray is minus the first component of `W`. -/
  y : d.vertical = -W.1.1
  /-- The first velocity coordinate of the ray is the second component of `W'`. -/
  v : (fun p => (d.ray p).v) = W.2.1.2
  /-- The second velocity coordinate of the ray is minus the first component of `W'`. -/
  w : (fun p => (d.ray p).w) = -W.2.1.1
  /-- The parameter field `d.bias` (the value `β p`, constant in time) equals `b`. -/
  fixed : d.bias = b

namespace Tracks
variable {d}

/-- If the beam `d` tracks `(W, f)`, then its coefficient jet `d.coeff = (-β x, p', p)` equals
`polar W f`. -/
lemma coeff (q : d.Tracks W f) : d.coeff = polar W f := by
  have t : d.coeff.1 = -d.source := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change d.coeff.1 = -(f*W.1.2)
    rw [t,←d.bias_mul,q.fixed,q.x]
  · let v : Field P T := fun p => (d.ray p).v
    let w : Field P T := fun p => (d.ray p).w
    change v*d.horizontal + d.horizontal*v + (w*d.vertical+d.vertical*w) =
      pair W.2.1 W.1 + pair W.1 W.2.1
    rw [q.x,q.y,show v = _ from q.v,show w = _ from q.w]
    simp only [pair]
    ring
  change d.horizontal*d.horizontal + d.vertical*d.vertical = pair W.1 W.1
  rw [q.x,q.y]
  simp only [pair]
  ring

/-- If the beam `d` tracks `(W, f)` and `h` is time-independent, then `f · c = h · (d.amp - 1)`,
with `c` the first entry of `d.hit u h`. -/
lemma bias (q : d.Tracks W f) (u : 0<e) (z : Step ht h 0) :
    f * (d.hit u h).1 = h * (d.amp-1) := q.fixed ▸ d.zero_hit u z

/-- If the beam `d` tracks `(W, f)` and `h` is time-independent, then `(W · W) · c' = h · d.seed`,
with `c'` the middle entry of `d.hit u h`. -/
lemma speed (q : d.Tracks W f) (u : 0<e) (z : Step ht h 0) :
    pair W.1 W.1 * (d.hit u h).2.1 = h * d.seed := by
  have e := d.hit_speed u z
  rw [q.coeff] at e
  exact e

end Tracks
end Beam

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

/-- The beam `d` is tuned to the background `(J, x)` and the carrier `n`: it tracks the body
`branch J n = (w, w', w'')`, `w = F ℓ`, with parameter field `pitch x n` (see `Beam.Tracks`), and in
addition its acceleration `(r, s)` is `(w''₂, -w''₁)`. -/
structure Resonance (d : Beam ht M H l β) (J : Tensor P T) (x : Vec P T)
    (n : Plane) : Prop extends d.Tracks (branch J n) (pitch x n) where
  /-- The first acceleration coordinate of the ray is the second component of `w''`. -/
  r : (fun p => (d.ray p).r) = (branch J n).2.2.2
  /-- The second acceleration coordinate of the ray is minus the first component of `w''`. -/
  s : (fun p => (d.ray p).s) = -(branch J n).2.2.1

namespace Resonance

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Under `Resonance d J x n`, the coefficient jet of the initial-value datum `d.first u p` is
`pitchJet J x n` evaluated at `p`. -/
lemma data (i : Resonance d J x n) (u : 0<e) (p : P) :
    (d.first u p).a = encode (pitchJet J x n) p := by
  rw [d.first_coeff,i.toTracks.coeff];rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Under `Resonance d J x n`, the coefficient jet of the two-endpoint datum `d.last u z p` is
`pitchJet J x n` evaluated at `p`. -/
lemma data_end (i : Resonance d J x n) (u : 0<e) (z : 0≤N) (p : P) :
    (d.last u z p).a = encode (pitchJet J x n) p := by
  rw [d.last_coeff,i.toTracks.coeff];rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Under `Resonance d J x n`, the tone `strike J C n (d.first u) h` is the chord
`chord J C n h (d.hit u h)` built from the amplitude jet of the beam. -/
lemma emitted (i : Resonance d J x n) (C : Mat P T) (u : 0<e) (h : Field P T) :
    strike J C n (d.first u) h = chord J C n h (d.hit u h) := by
  rw [strike,Beam.hit,i.x]

/-- Size of the tone of a tuned beam. Assume `Resonance d J x n`, `e > 0`, the beam bounds
`d.Control r K B`, `S` closed with the amplitude `d.amp` comparable on `S` to its value at `0`
within a factor `2` (`Beam.Control.Local d S`), the background bound `Band ι r A J C x`, `‖n‖ ≤ A`,
`|(n · n)⁻¹| ≤ A`, and a cutoff `f` vanishing outside `S` with `Bound r N f`. Then the tone with
temperature amplitude `e • f` and amplitude jet `d.hit u (e • f)` has weighted size
`strikeCost T (3 l⁴) 2 A (l·N)` on `S` for the time weight `gauges (d.first u) 0`. -/
lemma size (i : Resonance d J x n) (u : 0<e)
    (c : d.Control r K B) (o : IsClosed S) (a : Beam.Control.Local d S)
    (q : Band ι r A J C x) (m : ‖n‖ ≤ A) (j : |(pair n n)⁻¹| ≤ A)
    (v : Inside S f) (w : Bound r N f) :
    (chord J C n (e • f) (d.hit u (e • f))).Size S (gauges (d.first u) 0) r
      (strikeCost T (Transverse.Positive.constant l) 2 A (l*N)) := by
  rw [←i.emitted]
  have g := c.head o a u
  rw [i.toTracks.coeff] at g
  exact q.strike m j (d.heat u v w) g

/-- Shape of the tone of a tuned beam. Assume `Resonance d J x n`, `Sheet Γ ht J C x`, `n ≠ 0`, and
`h` time-independent and `Γ`-periodic. Then `chord J C n h (d.hit u h)` satisfies
`Tone.Shape Γ ht J.1 C n`. -/
lemma shape (i : Resonance d J x n) (u : 0<e) (q : Sheet Γ ht J C x)
    (m : n ≠ 0) (v : Repeats Γ h) (w : Step ht h 0) :
    (chord J C n h (d.hit u h)).Shape Γ ht J.1 C n := by
  rw [←i.emitted]
  exact q.strike m (i.data u) w v

end Resonance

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

/-- The tone of a beam `d` on a background `(J, C)` with carrier `n` and cutoff `f`: the chord with
temperature amplitude `h = e • f` (the companion's `h = η f`, with `w : 0 < e`) and amplitude jet
`d.hit w (e • f)`. -/
def tone (d : Beam ht M H l β) (J : Tensor P T) (C : Mat P T) (n : Plane)
    (w : 0<e) (f : Field P T) := chord J C n (e • f) (d.hit w (e • f))

/-- The oscillation inserted on the background `(θ, X)`: the signal emitted, with profile `u = ψ`
and primitive `v = Ψ`, by the tone of the beam `d` for `J = frames ι X` and `C = D (net θ X)`. -/
def sound (d : Beam ht M H l β) (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n : Plane) (w : 0<e) (f : Field P T) (u v : Field (P × ℝ) T) :=
  (tone d (frames ι X) (D ι (net θ X)) n w f).emit u v

/-- The size constant of `Ingredients.main` for the inserted oscillation: `Tone.price A A' N` with
`A' = strikeCost T (3 l⁴) 2 A (l·N)` the size of the tone, where `A` bounds the background, the
carrier and the time weight, and `N` bounds the cutoff and the profile. -/
def soundCost (T l A N : ℝ) :=
  Tone.price A (strikeCost T (Transverse.Positive.constant l) 2 A (l*N)) N

/-- The complete list of hypotheses on a beam `d`, a carrier `n`, a cutoff `f`, a profile `(u, v)`,
a set `S` and constants `r`, `A`, `N` under which the oscillation `sound d ι θ X n w f u v` on a
background `(θ, X)` is a packet (`Ingredients.packet`) of controlled size (`Ingredients.main`). -/
structure Ingredients (d : Beam ht M H l β) (ι : Hom Plane P) (Γ : Set P)
    (θ : Field P T) (X : Body P T) (n : Plane) (w : 0<e) (f : Field P T)
    (u v : Field (P × ℝ) T) (S : Set P) (r A N : ℝ) : Prop where
  /-- The beam is tuned to the background: `Resonance` with `J = frames ι X` and `x = ∇θ`. -/
  res : Resonance d (frames ι X) (grad ι θ) n
  /-- The carrier has norm at most `A` (sup norm on `ℝ × ℝ`). -/
  dir : ‖n‖ ≤ A
  /-- The reciprocal of `n · n = n₁² + n₂²` is at most `A` in absolute value. -/
  inv : |(pair n n)⁻¹| ≤ A
  /-- The carrier is nonzero. -/
  ne : n ≠ 0
  /-- The beam satisfies the Gevrey bounds `d.Control r K B` for some constants `K`, `B`. -/
  control : ∃ K B, d.Control r K B
  /-- The set `S` is closed. -/
  closed : IsClosed S
  /-- On `S` the amplitude `d.amp` is comparable to its value at the parameter `0`, within a factor
  `2` in both directions at every time. -/
  nearby : Beam.Control.Local d S
  /-- The time weight of the initial-value datum at the parameter `0` has sup norm at most `A`. -/
  gauge : ‖(gauges (d.first w) 0).w‖ ≤ A
  /-- The cutoff `f` vanishes outside `S`. -/
  support : Inside S f
  /-- The cutoff `f` has the Gevrey-2 bound of radius `r` and size `N`. -/
  cut : Bound r N f
  /-- The cutoff `f` does not depend on time. -/
  steady : Step ht f 0
  /-- The cutoff `f` is invariant under translation by `Γ`. -/
  repeats : Repeats Γ f
  /-- `(u, v)` is a wave profile with primitive, of size `N`, periodic under `Γ × ℤ`. -/
  profile : Profile Γ ht r N u v

namespace Ingredients
variable {a' : 0<e} (gi : Ingredients d ι Γ θ X n a' f u v S r A N)

include gi
/-- Under `Ingredients` and the background bound `Stored ι r A θ X`, the tone of the beam has
weighted size `strikeCost T (3 l⁴) 2 A (l·N)` on `S` for the time weight `gauges (d.first a') 0`. -/
lemma size (q : Stored ι r A θ X) :
    (tone d (frames ι X) (D ι (net θ X)) n a' f).Size S (gauges (d.first a') 0) r
      (strikeCost T (Transverse.Positive.constant l) 2 A (l*N)) := by
  obtain ⟨_,_,c⟩ := gi.control
  exact gi.res.size a' c gi.closed gi.nearby q gi.dir gi.inv gi.support gi.cut

/-- Under `Ingredients` and the background bound `Stored ι r A θ X`, the inserted oscillation
`sound d ι θ X n a' f u v` satisfies `Signal.Main S ρ r (soundCost T l A N)` for the time weight
`ρ = gauges (d.first a') 0`. -/
lemma main (q : Stored ι r A θ X) :
    (sound d ι θ X n a' f u v).Main S (gauges (d.first a') 0) r (soundCost T l A N) :=
  (gi.size q).main gi.profile gi.gauge

/-- Under `Ingredients` and `Stored ι r A θ X`, if `(θ, X)` is an exact solution
(`Exact ι Γ ht θ X`) with `C^∞` components and `θ` is `C^∞` and time-independent, then the inserted
oscillation `sound d ι θ X n a' f u v` is a packet: `Signal.Packet ι Γ ht θ X n`. -/
lemma packet (q : Stored ι r A θ X) (z : Exact ι Γ ht θ X) (a : Nice X)
    (b : Reg θ) (c : Step ht θ 0) : (sound d ι θ X n a' f u v).Packet ι Γ ht θ X n :=
  (gi.res.shape a' (z.sheet a b c) gi.ne (gi.repeats.scale e)
    (gi.steady.scaled e)).packet (gi.size q) gi.profile

end Ingredients

end
end BoussinesqWholePlane.Fiber
