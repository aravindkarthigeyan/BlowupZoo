/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Dense

/-!
# Inserting one oscillation: exact residuals and the quantitative insertion theorem

A wave of wavelength `δ` (the companion's `μ`) is added to an exact solution `(θ, X)` (in the
sense of `Exact`) over a parameter space `P`. The new angle `z` is an extra real coordinate, so
the wave lives on `P × ℝ`; physical derivatives are taken along the enlarged embedding
`tower ι n δ : x ↦ (ι x, δ⁻¹ n·x)`, where `n` is the material carrier, while
`still ι : x ↦ (ι x, 0)` differentiates at the old scale only. Old fields are lifted (`up`) to be
independent of `z`.

The file first shows that if the wave satisfies the two first-order laws `areaLaw` and `momLaw`,
then the trial `X + δ Y`, `θ + δ h₁` solves the area and momentum equations up to explicit defects
of size `δ²` involving old-scale derivatives only. It then bounds these defects and the material
coefficients of the trial in the weighted norms `Fast`, and applies the Newton scheme of
`Proof/Dense.lean` to obtain an exact solution over the enlarged parameter space.

Conventions: a `Field P T` assigns to each parameter a continuous function of time on `[0,T]`;
`Vec` and `Mat` are pairs and 2×2 arrays (pairs of rows) of fields; `Jet`, `Body` and `Tensor`
are triples of fields, vectors and matrices, used for a quantity with its first and second time
derivatives. `net θ X = X_tt - (0, θ)` is the acceleration minus buoyancy.

## Main definitions

* `stream`, `coil`: the rotated gradient of a scalar field, and of a jet.
* `areaLaw`, `momLaw`: the first-order flux and momentum laws of a wave.
* `Signal`: the fields of a wave, with the trial `Signal.path`, `Signal.temp` and its defects
  `Signal.defect`, `Signal.error`.
* `Signal.Packet`, `Signal.Size`, `Signal.Main`, `Signal.Admissible`: qualitative, quantitative
  and pointwise hypotheses on a wave.
* `Signal.flowStar`, `Signal.netStar`, `Signal.heatStar`: the principal coefficients `F_*`, `C_*`,
  `x_*` (the terms of the trial coefficients with no explicit power of `δ`); `Band`, `Stored`,
  `Signal.Star`, `Signal.Gap`: multiplier bounds for coefficients and their differences.
* `Signal.Flight`, `Signal.Fit`, `Signal.Arrival`: hypotheses and conclusion of the insertion.

## Main results

* `area_lift`, `momentum_lift`: the area and momentum equations of the trial with defects `δ²`.
* `Signal.Packet.trial`: the trial is a `Trial` for the Newton scheme.
* `Signal.Size.errors`, `Signal.Size.slow`, `Signal.Main.star`: the bounds `E₀`, `D₀`, `P₀`.
* `Signal.Gap.base`: stability of the standing hypotheses `Base` near the principal coefficients.
* `Signal.Flight.insert`: the exact insertion theorem.

Companion: part "One oscillation", subsections "Canceling the first-order flux and pressure",
"Verifying the exact residuals", "A quantitative insertion theorem" and "Making the frequency
choice" (pages 31, 32, 34 and 35 of the PDF).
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

/-- The rotated gradient `(∇f)^⊥ = (-∂_y f, ∂_x f)` of a scalar field `f` on the parameter space,
where `∂_x`, `∂_y` are the derivatives along the physical directions `ι e_x`, `ι e_y`. It is the
divergence-free vector field with stream function `f`. -/
def stream (ι : Hom Plane P) (f : Field P T) := perp (grad ι f)
/-- The rotated gradient `stream ι` applied to each of the three entries of a jet `a` (a scalar
field together with its first and second time derivatives), giving a `Body`. -/
def coil (ι : Hom Plane P) (a : Jet P T) := on3 (stream ι) a

/-- If both components of the vector field `x` are `C^∞` in the parameter, so are those of `c • x`,
for every real `c`. This is Mathlib's `ContDiff.smul` applied to `contDiff_const` in each
component. -/
lemma Good.scale (d : Good x) (c : ℝ) : Good (c • x) :=
  ⟨contDiff_const.smul d.x,contDiff_const.smul d.y⟩

/-- If the scalar field `f` is `C^∞` in the parameter, both components of its rotated gradient
`stream ι f` are `C^∞`. -/
lemma Reg.stream (h : Reg f) (ι : Hom Plane P) : Good (Fiber.stream ι f) := (h.grad ι).perp

/-- The rotated gradient of a `C^∞` scalar field is divergence free: `div ι (stream ι f) = 0`. -/
lemma div_stream (h : Reg f) (ι : Hom Plane P) : div ι (stream ι f) = 0 := by
  simp only [div,stream,perp,grad,dx,dy,col_neg,col_comm (ι ex) (ι ey) h,neg_add_cancel]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `y` is the time derivative of the vector field `x` componentwise (`Moves ht x y`), then `perp
y = (-y₂, y₁)` is the time derivative of `perp x`. -/
lemma Moves.perp (a : Moves ht x y) : Moves ht (Fiber.perp x) (Fiber.perp y) :=
  ⟨a.y.neg,a.x⟩

/-- If `g` is the time derivative of `f` (in the integrated sense `Step ht f g`) and both are `C^∞`
in the parameter, then `stream ι g` is the time derivative of `stream ι f`: the rotated gradient
commutes with the time derivative. -/
lemma Step.stream (a : Step ht f g) (i : Reg f) (j : Reg g) (ι : Hom Plane P) :
    Moves ht (Fiber.stream ι f) (Fiber.stream ι g) := (a.grad i j ι).perp

/-- If the jet `b` consists of a scalar field followed by its first and second time derivatives
(`Varies ht b`) and its three entries are `C^∞` in the parameter, then `coil ι b` consists of a
vector field followed by its first and second time derivatives (`Motion`). -/
lemma Varies.coil (a : Varies ht b) (k : Three Reg b) (ι : Hom Plane P) :
    Motion ht (Fiber.coil ι b) :=
  ⟨a.pos.stream k.a k.b ι,a.vel.stream k.b k.c ι⟩

/-- If the `C^∞` scalar field `f` vanishes at time `t` for every parameter, then so does its rotated
gradient `stream ι f`. -/
lemma Gone.stream (a : Gone f t) (c : Reg f) (ι : Hom Plane P) :
    Vanishes (Fiber.stream ι f) t := Vanishes.mk (a.col c _).neg (a.col c _)

/-- If the scalar field `f` is invariant under translation of the parameter by every element of `Γ`,
so are both components of `stream ι f`. -/
lemma Repeats.stream (a : Repeats Γ f) (ι : Hom Plane P) : Periods Γ (Fiber.stream ι f) :=
  (a.grad ι).perp

/-- If the three entries of the jet `a` are invariant under translation by `Γ`, so are the three
entries of `coil ι a`. -/
lemma Recurs.coil (h : Recurs Γ a) (ι : Hom Plane P) : Cyclic Γ (Fiber.coil ι a) :=
  ⟨h.a.stream ι,h.b.stream ι,h.c.stream ι⟩

/-- Splitting of the rotated gradient along the enlarged embedding `tower ι n δ`, which sends `x` to
`(ι x, δ⁻¹ n·x)`: for `δ ≠ 0` and any field `u` on `P × ℝ`, `δ • stream (tower ι n δ) u = (∂_z u)
n^⊥ + δ • stream (still ι) u`, where `∂_z` is the derivative in the new coordinate and `still ι`
differentiates along the old directions only. -/
lemma tower_stream (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane) (u : Field (P × ℝ) T) :
    δ • stream (tower ι n δ) u =
      byScalar (dz u) (perp (face n)) + δ • stream (still ι) u := by
  rw [stream,←perp_scale,tower_grad h,perp_add,perp_scale]
  apply congrArg (· + _)
  apply Prod.ext <;> simp [byScalar,perp]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- Multiplication of a vector by a scalar field commutes with real scalars: `byScalar f (c • x) = c
• byScalar f x`. This is Mathlib's `smul_comm` for pairs. -/
lemma by_scale (x : Vec P T) (f : Field P T) (c : ℝ) :
    byScalar f (c • x) = c • byScalar f x := smul_comm f c x

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
/-- Multiplication of a vector by a scalar field is additive in the vector: `byScalar f (x + y) =
byScalar f x + byScalar f y`. This is Mathlib's `smul_add` for pairs. -/
lemma by_add (x y : Vec P T) (f : Field P T) :
    byScalar f (x+y) = byScalar f x + byScalar f y := smul_add f x y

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

/-- The flux `flux ι x = (x₁ ∂_y x₂, -x₁ ∂_x x₂)` is minus the first component times the rotated
gradient of the second: `flux ι x = -x₁ (∇x₂)^⊥`. No regularity is needed. -/
lemma flux_stream (ι : Hom Plane P) (x : Vec P T) :
    flux ι x = -byScalar x.1 (stream ι x.2) := by
  apply Prod.ext <;> simp [flux,stream,perp,grad,byScalar]

/-- The flux is quadratic: if both components of `x` are `C^∞` then `flux ι (c • x) = c² • flux ι x`
(stated with `c • c •`). -/
lemma flux_scale (ι : Hom Plane P) (a : Good x) (c : ℝ) :
    flux ι (c • x) = c • c • flux ι x := by
  apply Prod.ext <;> simp only [flux,Prod.smul_fst,Prod.smul_snd,dx,dy,col_smul _ _ a.y,
    smul_mul_assoc,mul_smul_comm,smul_neg]

/-- Iterated scalar multiplication of a pair: `f (g x) = (f g) x`. -/
lemma byScalar_mul {R : Type*} [CommRing R] (f g : R) (x : Duo R) :
    byScalar f (byScalar g x) = byScalar (f*g) x := smul_smul f g x

/-- Splitting of the flux along the enlarged embedding: for `δ ≠ 0` and a vector field `y` on `P ×
ℝ`, `δ • flux (tower ι n δ) y = -(y₁ ∂_z y₂) n^⊥ + δ • flux (still ι) y`. -/
lemma tower_flux (h : δ≠0) (ι : Hom Plane P) (n : Plane) (y : Vec (P × ℝ) T) :
    δ • flux (tower ι n δ) y =
      -byScalar (y.1*dz y.2) (perp (face n)) + δ • flux (still ι) y := by
  rw [flux_stream,flux_stream,smul_neg,←by_scale,tower_stream h,by_add,by_scale,smul_neg]
  rw [byScalar_mul]
  exact neg_add _ _

/-- Determinant expansion with the Piola identity. Let `x`, `y` have `C^∞` components, let `f` be a
`C^∞` scalar field and `s` a real number, and assume `det (I + D x) = 1` (`area ι x = 1`). Then `div
(s (∇f)^⊥ - (cof (I + D x) y + flux ι y)) = 1 - det (I + D (x + y))`, all derivatives being taken
along `ι`. This is the divergence identity behind `area_lift`. -/
lemma area_adjoint (a : Good x) (b : Good y) (c : Reg f) (s : ℝ)
    (j : area ι x = 1) :
    div ι (s • stream ι f - (times (cof (frame ι x)) y + flux ι y)) =
      1-area ι (x+y) := by
  have g := ((a.frame ι).cof.times b)
  rw [div_sub ι ((c.stream ι).scale _) (g.add (b.flux ι)),div_scale _ _ (c.stream ι),
    div_stream c,smul_zero,div_add ι g (b.flux ι),div_flux ι b,piola ι a b,j]
  abel

/-- The first-order flux law of the wave: for a matrix field `F`, a vector field `y` and a scalar
field `f` on `P × ℝ`, the identity `cof F y - (y₁ ∂_z y₂) n^⊥ = (∂_z f) n^⊥`, where `cof F` is the
adjugate matrix, `∂_z` the derivative in the last coordinate and `n^⊥ = perp (face n)` the constant
field `(-n₂, n₁)`. In the application `F` is the lifted old deformation gradient, `y` the wave
displacement and `f` the flux primitive `χ` of the companion. -/
def areaLaw (n : Plane) (F : Mat (P × ℝ) T) (y : Vec (P × ℝ) T)
    (f : Field (P × ℝ) T) :=
  times (cof F) y - byScalar (y.1*dz y.2) (perp (face n)) =
    byScalar (dz f) (perp (face n))

/-- The area equation of the trial holds with an explicit defect of order `δ²`. Assume `δ ≠ 0`, `x`
has `C^∞` components on `P` with `det (I + D x) = 1` along `ι`, the vector field `ξ` and the scalar
field `u` on `P × ℝ` are `C^∞`, and `areaLaw` holds for the lifted matrix `I + D x`, `ξ` and `u`.
Then along `tower ι n δ` the divergence of `δ² ((∇_o u)^⊥ - flux_o ξ)` equals `1 - det (I + D (up x
+ δ ξ))`, where the subscript `o` means derivatives along `still ι` only. -/
lemma area_lift (h : δ ≠ 0) (a : Good x) (b : Good ξ) (c : Reg u) (j : area ι x = 1)
    (z : areaLaw n (upM (frame ι x)) ξ u) :
    div (tower ι n δ) (δ^2 • (stream (still ι) u - flux (still ι) ξ)) =
      1-area (tower ι n δ) (upV x + δ • ξ) := by
  let L := tower ι n δ
  have q : frame L (upV x) = upM (frame ι x) := frame_up _ _ a
  have w : area L (upV x) = 1 := by rw [area,q];exact congrArg up j
  rw [← area_adjoint a.up (b.scale δ) c (δ^2) w]
  apply congrArg (div (tower ι n δ))
  unfold areaLaw at z
  change _ = δ^2 • stream L u - (times (cof (frame L (upV x))) (δ • ξ) + flux L (δ • ξ))
  rw [q,times_scale,flux_scale _ b,pow_two,mul_smul,mul_smul]
  unfold L
  rw [tower_stream h,tower_flux h,← z]
  simp only [smul_add,smul_sub,smul_neg]
  abel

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
omit [NormedSpace ℝ P] [NormedAddCommGroup P]

/-- Matrix-vector multiplication is homogeneous in the matrix: `(s F) x = s (F x)`. -/
lemma scale_times (F : Mat P T) (x : Vec P T) (s : ℝ) :
    times (s • F) x = s • times F x := by
  apply Prod.ext <;> simp only [times,pair,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,smul_add]

/-- The transpose `turn` commutes with multiplication by a real scalar. -/
lemma turn_scale (s : ℝ) (F : Mat P T) : turn (s • F) = s • turn F := rfl

/-- Over a commutative ring, the transpose of the outer product `x ⊗ y` applied to `z` is
`(x·z) y`. -/
lemma outer_pair {R : Type*} [CommRing R] (x y z : Duo R) :
    times (turn (outer x y)) z = byScalar (pair x z) y := by
  apply Prod.ext <;> simp only [times,turn,outer,pair,byScalar] <;> ring

/-- The net acceleration `net θ X = X_tt - (0, θ)` (third entry of the body minus the buoyancy
vector) is affine-compatible: `net (θ + d h) (X + d Y) = net θ X + d net h Y`. -/
lemma net_scale_add (d : ℝ) (θ h : Field P T) (X Y : Body P T) :
    net (θ+d • h) (X+d • Y) = net θ X+d • net h Y := by
  have q : forcing (θ+d • h) = forcing θ+d • forcing h := by
    apply Prod.ext <;> simp [forcing]
  rw [net,net,net,q,smul_sub]
  change X.2.2+d • Y.2.2 - _ = _
  abel

end

/-- The first-order momentum law of the wave: for matrix fields `F`, `C`, vector fields `Y`, `K` and
a scalar field `u` on `P × ℝ`, the identity `Fᵀ K - Cᵀ Y + (∂_z Y · K) n = (∂_z u) n`, with `n` the
constant field `face n`. In the application `F` is the lifted old deformation gradient, `C` the
lifted gradient of the old net acceleration, `Y` the wave displacement, `K` its net acceleration and
`u` the pressure primitive `π` of the companion. -/
def momLaw (n : Plane) (F C : Mat (P × ℝ) T) (Y K : Vec (P × ℝ) T)
    (u : Field (P × ℝ) T) :=
  times (turn F) K - times (turn C) Y + byScalar (pair (dzV Y) K) (face n) =
    byScalar (dz u) (face n)

/-- Consequence of the momentum law for the enlarged derivative. If `δ ≠ 0` and `momLaw n F C ξ η u`
holds, then `Fᵀ η - Cᵀ ξ + (δ D_+ ξ)ᵀ η = δ ∇_+ u + δ ((D_o ξ)ᵀ η - ∇_o u)`, where `+` denotes
derivatives along `tower ι n δ` and `o` derivatives along `still ι`. -/
lemma momLaw.main {F C : Mat (P × ℝ) T} (h : δ≠0) (ι : Hom Plane P)
    (z : momLaw n F C ξ η u) :
    times (turn F) η - times (turn C) ξ + times (turn (δ • D (tower ι n δ) ξ)) η =
      δ • grad (tower ι n δ) u + δ • (times (turn (D (still ι) ξ)) η - grad (still ι) u) := by
  unfold momLaw at z
  rw [tower_D h,tower_grad h,turn_add,add_times,outer_pair,turn_scale,scale_times,
    ←add_assoc,z,smul_sub]
  abel

/-- Product-rule algebra for the trial momentum. Let `x`, `y`, `z` have `C^∞` components and write
`F = I + D x`. If `Fᵀ w - (D y)ᵀ z + (δ D z)ᵀ w = δ ∇f + δ E`, then `(I + D (x + δ z))ᵀ (y + δ w) -
δ² E = Fᵀ y + δ ∇(y·z) + δ² ∇f`. All derivatives are along `ι`; used in `momentum_lift` with `y` the
old net acceleration and `z`, `w` the wave and its net acceleration. -/
lemma momentum_lift_aux (a : Good x) (b : Good y) (c : Good z)
    (h : times (turn (frame ι x)) w - times (turn (D ι y)) z + times (turn (δ • D ι z)) w =
      δ • grad ι f + δ • E) :
    times (turn (frame ι (x+δ • z))) (y+δ • w) - δ^2 • E =
      times (turn (frame ι x)) y + δ • grad ι (pair y z) + δ^2 • grad ι f := by
  rw [frame_add _ a (c.scale δ),D_scale ι δ c,turn_add,add_times,times_add,times_add,
    times_scale,times_scale,grad_pair _ b c,pow_two,mul_smul,mul_smul]
  have q := congrArg (δ • ·) h
  rw [turn_scale,scale_times _ y,scale_times _ w]
  rw [turn_scale,scale_times,smul_add,smul_sub,smul_add] at q
  rw [smul_add]
  linear_combination (norm := abel) q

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

/-- The momentum equation of the trial holds with an explicit defect of order `δ²`. Assume `δ ≠ 0`,
`(θ, X)` is an exact solution for `ι` with periods `Γ`, the displacement `X.1` has `C^∞` components,
`net θ X` has an energy bound along `ι`, and on `P × ℝ` the displacement `Q.1` and the scalar `π'`
have energy bounds along `tower ι n δ`. If `momLaw` holds for the lifted coefficients `I + D X.1`
and `D (net θ X)`, the wave `Q.1`, its net acceleration `net u Q` and `π'`, then `pull` of the trial
`(up θ + δ u, upB X + δ Q)` minus `δ² ((D_o Q.1)ᵀ (net u Q) - ∇_o π')` lies in `freeᗮ` (the
orthogonal complement of the divergence-free fields) on every fibre of `tower ι n δ` and at every
time. -/
lemma momentum_lift (h : δ≠0) (c : Exact ι Γ ht θ X) (a : Good X.1)
    (b : VectorBound ι r A (net θ X)) (k : VectorBound (tower ι n δ) r B Q.1)
    (l : Energy (tower ι n δ) r M π')
    (law : momLaw n (upM (frame ι X.1)) (upM (D ι (net θ X))) Q.1 (net u Q) π') :
    Located (tower ι n δ) freeᗮ
      (pull (tower ι n δ) (up θ+δ • u) (upB X+δ • Q) -
        δ^2 • (times (turn (D (still ι) Q.1)) (net u Q) - grad (still ι) π')) := by
  let φ := δ⁻¹ • carrier n
  have y := law.main h ι
  rw [←frame_up ι φ a,←D_up ι φ b.good] at y
  rw [pull,net_scale_add]
  have p := momentum_lift_aux a.up (b.up φ).good k.good y
  rw [show (upB X+δ • Q).1 = upV X.1+δ • Q.1 from rfl,
    show net (up θ) (upB X) = upV (net θ X) from rfl]
  erw [p]
  exact ((c.up a φ).mom.add (((b.up φ).grad_pair k).smul _)).add (l.grad.smul _)

/-- The data of one inserted wave over the enlarged parameter space `P × ℝ` (old parameters and the
new angle `z`), on the time interval `[0,T]`. -/
structure Signal (P : Type) (T : ℝ) where
  /-- The wave displacement `Y` together with its velocity and acceleration. -/
  y : Body (P × ℝ) T
  /-- The temperature profile `h₁` of the wave. -/
  heat : Field (P × ℝ) T
  /-- The scalar flux primitive `χ` together with its first and second time derivatives. -/
  flow : Jet (P × ℝ) T
  /-- The scalar pressure primitive `π`. -/
  press : Field (P × ℝ) T

namespace Signal
variable (b' : Signal P T)

/-- The trial trajectory `X_a = X + δ Y`: the old body `X`, lifted to be independent of the new
angle, plus `δ` times the wave (displacement, velocity and acceleration together). -/
def path (X : Body P T) (δ : ℝ) := upB X + δ • b'.y
/-- The trial temperature `Θ_a = θ + δ h₁`, with the old temperature lifted to `P × ℝ`. -/
def temp (θ : Field P T) (δ : ℝ) := up θ + δ • b'.heat
/-- The unscaled flux defect `(∇_o χ)^⊥ - flux_o Y` as a triple: its second and third entries are
the corresponding expressions for the time derivatives (`coil` of the jet `flow`, and the product
rule `jetFlux` for the flux). All space derivatives are taken along `still ι`, that is at the old
scale. -/
def drift (ι : Hom Plane P) := coil (still ι) b'.flow - jetFlux (still ι) b'.y
/-- The unscaled momentum defect `(D_o Y)ᵀ H₁ - ∇_o π`, where `H₁ = net heat y` is the net
acceleration of the wave and all derivatives are taken along `still ι`. -/
def force (ι : Hom Plane P) :=
  times (turn (D (still ι) b'.y.1)) (net b'.heat b'.y) - grad (still ι) b'.press
/-- The flux defect `U_a = δ² • drift ι` of the trial. -/
def defect (ι : Hom Plane P) (δ : ℝ) := δ^2 • b'.drift ι
/-- The momentum defect `E_a = δ² • force ι` of the trial. -/
def error (ι : Hom Plane P) (δ : ℝ) := δ^2 • b'.force ι

/-- The qualitative conditions making the signal `b'` a wave that can be inserted into the old
solution `(θ, X)` over `ι` with periods `Γ` and carrier `n`: time-derivative relations, zero initial
data, periodicity in the enlarged period set `nextPeriods Γ = Γ × ℤ`, and the two first-order laws
`areaLaw` and `momLaw` with the old coefficients. -/
structure Packet (b' : Signal P T) (ι : Hom Plane P) (Γ : Set P) (ht : 0<T)
    (θ : Field P T) (X : Body P T) (n : Plane) : Prop where
  /-- The second and third entries of `y` are the first and second time derivatives of the first. -/
  move : Motion ht b'.y
  /-- The wave displacement vanishes at the initial time, at every parameter. -/
  zero : Vanishes b'.y.1 (start ht)
  /-- The temperature profile is independent of time (its time derivative is `0`). -/
  steady : Step ht b'.heat 0
  /-- The second and third entries of `flow` are the first and second time derivatives of the
  first. -/
  spool : Varies ht b'.flow
  /-- The flux primitive vanishes at the initial time, at every parameter. -/
  gone : Gone b'.flow.1 (start ht)
  /-- All three entries of `y` are invariant under translation by `nextPeriods Γ`. -/
  repY : Cyclic (nextPeriods Γ) b'.y
  /-- The temperature profile is invariant under translation by `nextPeriods Γ`. -/
  repHeat : Repeats (nextPeriods Γ) b'.heat
  /-- All three entries of `flow` are invariant under translation by `nextPeriods Γ`. -/
  repFlow : Recurs (nextPeriods Γ) b'.flow
  /-- The pressure primitive is invariant under translation by `nextPeriods Γ`. -/
  repPress : Repeats (nextPeriods Γ) b'.press
  /-- The flux law `areaLaw` for the lifted old deformation gradient `I + D X.1`, the wave
  displacement and the flux primitive. -/
  area : areaLaw n (upM (frame ι X.1)) b'.y.1 b'.flow.1
  /-- The momentum law `momLaw` for the lifted `I + D X.1` and `D (net θ X)`, the wave displacement,
  its net acceleration `net heat y` and the pressure primitive. -/
  mom : momLaw n (upM (frame ι X.1)) (upM (D ι (net θ X))) b'.y.1 (net b'.heat b'.y) b'.press

/-- Quantitative control of the signal: every field of `b'` vanishes outside `tube S = S × ℝ` and,
after division by the positive time weight `ρ.w`, satisfies the derivative bound `Bound r A` at
radius `r` (this is `Fast (tube S) ρ r A`). -/
structure Size (b' : Signal P T) (S : Set P) (ρ : Clock T) (r A : ℝ) : Prop where
  /-- The weighted bound for the displacement, velocity and acceleration of the wave. -/
  y : FastBody (tube S) ρ r A b'.y
  /-- The weighted bound for the temperature profile. -/
  heat : Fast (tube S) ρ r A b'.heat
  /-- The weighted bound for the flux primitive and its first two time derivatives. -/
  flow : FastJet (tube S) ρ r A b'.flow
  /-- The weighted bound for the pressure primitive. -/
  press : Fast (tube S) ρ r A b'.press

end Signal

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

/-- Both components of the vector field `x` satisfy the derivative bound `Bound r A`: they are `C^∞`
in the parameter, with `n`-th derivatives bounded at every point by some `aₙ` such that all partial
sums of `∑ rⁿ/(n!)² aₙ` are at most `A` (sup norm in time; no weight and no support condition). -/
abbrev BVec (r A : ℝ) (x : Vec P T) := Both (Bound r A) x
/-- All four entries of the matrix field `F` satisfy `Bound r A`. -/
abbrev BMat (r A : ℝ) (F : Mat P T) := Each (Bound r A) F
/-- All three entries of the jet `a` satisfy `Bound r A`. -/
abbrev BJet (r A : ℝ) (a : Jet P T) := Three (Bound r A) a
/-- All three entries (displacement, velocity, acceleration) of the body `X` satisfy `BVec r A`. -/
abbrev BBody (r A : ℝ) (X : Body P T) := Three (BVec r A) X
/-- All three matrices of the tensor `J` satisfy `BMat r A`. -/
abbrev BTensor (r A : ℝ) (J : Tensor P T) := Three (BMat r A) J

/-- A multiplier bound `Uniform ι r A` on a vector field implies the plain derivative bound `BVec r
A` on its components. -/
lemma Uniform.bound (h : Uniform ι r A x) : BVec r A x := ⟨h.x.sup,h.y.sup⟩
/-- A multiplier bound `MatrixBound ι r A` on a matrix field implies the plain derivative bound
`BMat r A` on its entries. -/
lemma MatrixBound.bound (h : MatrixBound ι r A F) : BMat r A F :=
  ⟨Uniform.bound h.x,Uniform.bound h.y⟩
/-- A multiplier bound `TensorSup ι r A` on a triple of matrix fields implies the plain derivative
bound `BTensor r A`. -/
lemma TensorSup.bound (h : TensorSup ι r A J) : BTensor r A J := ⟨h.a.bound,h.b.bound,h.c.bound⟩


/-- A vector field with a weighted bound `FastVec` has `C^∞` components. -/
lemma FastVec.reg (h : FastVec S ρ r A x) : Good x := ⟨h.x.reg,h.y.reg⟩
/-- The constant in `FastVec S ρ r A x` may be increased: `A ≤ B` gives `FastVec S ρ r B x`. -/
lemma FastVec.mono (h : FastVec S ρ r A x) (i : A≤B) : FastVec S ρ r B x :=
  ⟨h.x.mono i,h.y.mono i⟩
/-- The radius in `FastVec S ρ r A x` may be decreased to any `s` with `0 < s ≤ r`. -/
lemma FastVec.shrink (h : FastVec S ρ r A x) (i : 0<s) (j : s≤r) : FastVec S ρ s A x :=
  ⟨h.x.shrink i j,h.y.shrink i j⟩
/-- If `FastVec S ρ r A x` then `c • x` satisfies the bound with constant `|c| A`. -/
lemma FastVec.scale (h : FastVec S ρ r A x) (c : ℝ) : FastVec S ρ r (|c| *A) (c • x) :=
  ⟨h.x.scale c,h.y.scale c⟩
/-- Weighted bounds add: `FastVec` with constants `A` for `x` and `B` for `y` gives `A + B` for `x +
y` (same support set, weight and radius). -/
lemma FastVec.add (h : FastVec S ρ r A x) (m : FastVec S ρ r B y) : FastVec S ρ r (A+B) (x+y) :=
  ⟨h.x.add m.x,h.y.add m.y⟩
/-- `FastVec` with constants `A` for `x` and `B` for `y` gives constant `A + B` for `x - y`. -/
lemma FastVec.sub (h : FastVec S ρ r A x) (m : FastVec S ρ r B y) : FastVec S ρ r (A+B) (x-y) :=
  ⟨h.x.sub m.x,h.y.sub m.y⟩
/-- `FastVec S ρ r A` is preserved by negation. -/
lemma FastVec.neg (h : FastVec S ρ r A x) : FastVec S ρ r A (-x) :=
  ⟨h.x.neg,h.y.neg⟩
/-- Removing the weight: if `FastVec S ρ r A x` and the weight has sup norm `‖ρ.w‖ ≤ K`, then the
components of `x` satisfy the unweighted bound `Bound r (K A)`. -/
lemma FastVec.plain (h : FastVec S ρ r A x) (k : ‖ρ.w‖ ≤ K) : BVec r (K*A) x :=
  ⟨h.x.plain k,h.y.plain k⟩
/-- From a weighted bound to an energy bound. If `FastVec S ρ r A x`, the part of each fibre of `ι`
lying in `S` is contained in a compact set of square-root area at most `B` (`Tile ι S B`) and `‖ρ.w‖
≤ K`, then `x` has the energy bound `VectorBound ι r (B (K A))`. -/
lemma FastVec.energy (h : FastVec S ρ r A x) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    VectorBound ι r (B*(K*A)) x := ⟨h.x.energy t k,h.y.energy t k⟩
/-- From a weighted bound to a multiplier bound. If `FastVec S ρ r A x`, `Tile ι S B` holds for some
`B` and `‖ρ.w‖ ≤ K`, then `x` has the multiplier bound `Uniform ι r (K A)`. -/
lemma FastVec.mult (h : FastVec S ρ r A x) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    Uniform ι r (K*A) x := ⟨h.x.mult t k,h.y.mult t k⟩
/-- Change of weight: if `FastVec S ρ r A x`, `K ≥ 0` and `ρ.w t ≤ K ν.w t` for all `t` (`domin ρ ν
K`), then `FastVec S ν r (K A) x`. -/
lemma FastVec.change (h : FastVec S ρ r A x) (b : domin ρ ν K) (k : 0≤K) : FastVec S ν r (K*A) x :=
  ⟨h.x.change b k,h.y.change b k⟩

/-- A jet with a weighted bound `FastJet` has three `C^∞` entries. -/
lemma FastJet.reg (h : FastJet S ρ r A a) : Three Reg a := ⟨h.a.reg,h.b.reg,h.c.reg⟩
/-- The constant in `FastJet S ρ r A a` may be increased: `A ≤ B` gives `FastJet S ρ r B a`. -/
lemma FastJet.mono (h : FastJet S ρ r A a) (i : A≤B) : FastJet S ρ r B a :=
  ⟨h.a.mono i,h.b.mono i,h.c.mono i⟩
/-- The radius in `FastJet S ρ r A a` may be decreased to any `s` with `0 < s ≤ r`. -/
lemma FastJet.shrink (h : FastJet S ρ r A a) (i : 0<s) (j : s≤r) : FastJet S ρ s A a :=
  ⟨h.a.shrink i j,h.b.shrink i j,h.c.shrink i j⟩
/-- If `FastJet S ρ r A a` then `c • a` satisfies the bound with constant `|c| A`. -/
lemma FastJet.scale (h : FastJet S ρ r A a) (c : ℝ) : FastJet S ρ r (|c| *A) (c • a) :=
  ⟨h.a.scale c,h.b.scale c,h.c.scale c⟩
/-- `FastJet` with constants `A` for `a` and `B` for `b` gives constant `A + B` for `a + b`. -/
lemma FastJet.add (h : FastJet S ρ r A a) (m : FastJet S ρ r B b) : FastJet S ρ r (A+B) (a+b) :=
  ⟨h.a.add m.a,h.b.add m.b,h.c.add m.c⟩
/-- `FastJet` with constants `A` for `a` and `B` for `b` gives constant `A + B` for `a - b`. -/
lemma FastJet.sub (h : FastJet S ρ r A a) (m : FastJet S ρ r B b) : FastJet S ρ r (A+B) (a-b) :=
  ⟨h.a.sub m.a,h.b.sub m.b,h.c.sub m.c⟩
/-- `FastJet S ρ r A` is preserved by negation. -/
lemma FastJet.neg (h : FastJet S ρ r A a) : FastJet S ρ r A (-a) :=
  ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- Removing the weight: if `FastJet S ρ r A a` and `‖ρ.w‖ ≤ K`, then the three entries of `a`
satisfy the unweighted bound `Bound r (K A)`. -/
lemma FastJet.plain (h : FastJet S ρ r A a) (k : ‖ρ.w‖ ≤ K) : BJet r (K*A) a :=
  ⟨h.a.plain k,h.b.plain k,h.c.plain k⟩
/-- If `FastJet S ρ r A a`, `Tile ι S B` and `‖ρ.w‖ ≤ K`, then the three entries of `a` have the
energy bound `Energy ι r (B (K A))`. -/
lemma FastJet.energy (h : FastJet S ρ r A a) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    JetEnergy ι r (B*(K*A)) a := ⟨h.a.energy t k,h.b.energy t k,h.c.energy t k⟩
/-- If `FastJet S ρ r A a`, `Tile ι S B` for some `B` and `‖ρ.w‖ ≤ K`, then the three entries of `a`
have the multiplier bound `Mult ι r (K A)`. -/
lemma FastJet.mult (h : FastJet S ρ r A a) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    JetSup ι r (K*A) a := ⟨h.a.mult t k,h.b.mult t k,h.c.mult t k⟩
/-- Change of weight: if `FastJet S ρ r A a`, `K ≥ 0` and `ρ.w t ≤ K ν.w t` for all `t`, then
`FastJet S ν r (K A) a`. -/
lemma FastJet.change (h : FastJet S ρ r A a) (b : domin ρ ν K) (k : 0≤K) : FastJet S ν r (K*A) a :=
  ⟨h.a.change b k,h.b.change b k,h.c.change b k⟩

/-- A body with a weighted bound `FastBody` has `C^∞` components in all three entries. -/
lemma FastBody.reg (h : FastBody S ρ r A X) : Nice X := ⟨h.a.reg,h.b.reg,h.c.reg⟩
/-- The constant in `FastBody S ρ r A X` may be increased: `A ≤ B` gives `FastBody S ρ r B X`. -/
lemma FastBody.mono (h : FastBody S ρ r A X) (i : A≤B) : FastBody S ρ r B X :=
  ⟨h.a.mono i,h.b.mono i,h.c.mono i⟩
/-- The radius in `FastBody S ρ r A X` may be decreased to any `s` with `0 < s ≤ r`. -/
lemma FastBody.shrink (h : FastBody S ρ r A X) (i : 0<s) (j : s≤r) : FastBody S ρ s A X :=
  ⟨h.a.shrink i j,h.b.shrink i j,h.c.shrink i j⟩
/-- If `FastBody S ρ r A X` then `c • X` satisfies the bound with constant `|c| A`. -/
lemma FastBody.scale (h : FastBody S ρ r A X) (c : ℝ) : FastBody S ρ r (|c| *A) (c • X) :=
  ⟨h.a.scale c,h.b.scale c,h.c.scale c⟩
/-- `FastBody` with constants `A` for `X` and `B` for `Y` gives constant `A + B` for `X + Y`. -/
lemma FastBody.add (h : FastBody S ρ r A X) (m : FastBody S ρ r B Y) : FastBody S ρ r (A+B) (X+Y) :=
  ⟨h.a.add m.a,h.b.add m.b,h.c.add m.c⟩
/-- `FastBody` with constants `A` for `X` and `B` for `Y` gives constant `A + B` for `X - Y`. -/
lemma FastBody.sub (h : FastBody S ρ r A X) (m : FastBody S ρ r B Y) : FastBody S ρ r (A+B) (X-Y) :=
  ⟨h.a.sub m.a,h.b.sub m.b,h.c.sub m.c⟩
/-- `FastBody S ρ r A` is preserved by negation. -/
lemma FastBody.neg (h : FastBody S ρ r A X) : FastBody S ρ r A (-X) :=
  ⟨h.a.neg,h.b.neg,h.c.neg⟩
/-- Removing the weight: if `FastBody S ρ r A X` and `‖ρ.w‖ ≤ K`, then all components of the three
entries of `X` satisfy the unweighted bound `Bound r (K A)`. -/
lemma FastBody.plain (h : FastBody S ρ r A X) (k : ‖ρ.w‖ ≤ K) : BBody r (K*A) X :=
  ⟨h.a.plain k,h.b.plain k,h.c.plain k⟩
/-- If `FastBody S ρ r A X`, `Tile ι S B` and `‖ρ.w‖ ≤ K`, then `X` has the energy bound `BodyEnergy
ι r (B (K A))`. -/
lemma FastBody.energy (h : FastBody S ρ r A X) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    BodyEnergy ι r (B*(K*A)) X := ⟨h.a.energy t k,h.b.energy t k,h.c.energy t k⟩
/-- If `FastBody S ρ r A X`, `Tile ι S B` for some `B` and `‖ρ.w‖ ≤ K`, then `X` has the multiplier
bound `BodySup ι r (K A)`. -/
lemma FastBody.mult (h : FastBody S ρ r A X) (t : Tile ι S B) (k : ‖ρ.w‖ ≤ K) :
    BodySup ι r (K*A) X := ⟨h.a.mult t k,h.b.mult t k,h.c.mult t k⟩
/-- Change of weight: if `FastBody S ρ r A X`, `K ≥ 0` and `ρ.w t ≤ K ν.w t` for all `t`, then
`FastBody S ν r (K A) X`. -/
lemma FastBody.change (h : FastBody S ρ r A X) (b : domin ρ ν K) (k : 0≤K) :
    FastBody S ν r (K*A) X :=
  ⟨h.a.change b k,h.b.change b k,h.c.change b k⟩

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
namespace Signal
variable {b' : Signal P T}

/-- For a packet over a body `X` whose entries are successive time derivatives (`Motion ht X`), the
trial trajectory `X + δ Y` has the same property, for every real `δ`. -/
lemma Packet.path (c : b'.Packet ι Γ ht θ X n) (a : Motion ht X) (δ : ℝ) :
    Motion ht (b'.path X δ) := a.up.add (c.move.scale _)

/-- For a packet over a time-independent temperature `θ` (`Step ht θ 0`), the trial temperature `θ +
δ h₁` is time-independent, for every real `δ`. -/
lemma Packet.stable (c : b'.Packet ι Γ ht θ X n) (a : Step ht θ 0) (δ : ℝ) :
    Step ht (b'.temp θ δ) 0 := by
  have i := a.up.add (c.steady.scale δ)
  rw [smul_zero,show Fiber.up (0:Field P T) = 0 from rfl,add_zero] at i
  exact i

/-- A signal with bounds `Size` is smooth: the three entries of `y` have `C^∞` components and the
three entries of `flow` are `C^∞`. -/
lemma Size.reg (k : b'.Size S ρ r A) : Nice b'.y ∧ Three Reg b'.flow :=
  ⟨k.y.reg,k.flow.reg⟩

/-- The radius in a `Size` bound is positive. -/
lemma Size.rad (k : b'.Size S ρ r A) : 0<r := k.heat.rad
/-- The constant in a `Size` bound is nonnegative. -/
lemma Size.nn (k : b'.Size S ρ r A) : 0≤A := k.heat.nn

/-- The trial is an approximate solution with explicit defects (companion, "Verifying the exact
residuals"). Let `b'` be a packet over an exact solution `(θ, X)` for `ι` with periods `Γ`, where
`X` and `θ` have energy bounds at radius `r`, let `b'` satisfy `Size S ρ r A` with `Tile ι S B`, and
let `δ ≠ 0`. Then the trial temperature and trajectory form a `Trial` for the enlarged embedding
`tower ι n δ` with periods `nextPeriods Γ`, flux defect `b'.defect ι δ` and momentum defect
`b'.error ι δ`: the divergence of the defect displacement is `1 - det F_a` and `pull` minus the
momentum defect lies in `freeᗮ`. -/
lemma Packet.trial (c : b'.Packet ι Γ ht θ X n) (a : Exact ι Γ ht θ X)
    (p : BodyEnergy ι r M X) (j : Energy ι r N θ)
    (k : b'.Size S ρ r A) (z : Tile ι S B) (h : δ≠0) :
    Trial (tower ι n δ) (nextPeriods Γ) ht (b'.temp θ δ) (b'.path X δ)
      (b'.defect ι δ) (b'.error ι δ) := by
  have y := k.y.reg
  have f := k.flow.reg
  have i : Tile (tower ι n δ) (tube S) B := z.more _
  refine ⟨c.path a.path δ,((c.spool.coil f (still ι)).sub (c.move.flux y _)).scale _,
    a.init.up.add (c.zero.scale _),((c.gone.stream f.a _).sub (c.zero.flux _)).scale _,
    a.repeatT.up.add (c.repHeat.scale _),a.repeatX.up.add (c.repY.scale _),
    ((c.repFlow.coil (still ι)).sub (c.repY.flux _)).scale _,
    (((c.repY.net c.repHeat).times (c.repY.a.D (still ι)).turn).sub
      (c.repPress.grad _)).scale _,?_,?_⟩
  · exact area_lift h p.nice.a y.a f.a a.area c.area
  exact momentum_lift h a p.nice.a (p.net j) (k.y.a.energy i le_rfl)
    (k.press.energy i le_rfl) c.mom

/-- If the signal satisfies `Size S ρ r A`, `S` is tiled by `ι` (`Tile ι S B`) and the old body `X`
has an energy bound at radius `r` along `ι`, then for all `n` and `δ` the trial trajectory has some
finite energy bound at radius `r` along `tower ι n δ`. -/
lemma Size.pathEnergy (k : b'.Size S ρ r A) (z : Tile ι S B) (p : BodyEnergy ι r M X)
    (n : Plane) (δ : ℝ) :
    ∃ D, BodyEnergy (tower ι n δ) r D (b'.path X δ) :=
  ⟨_,(p.up _).add ((k.y.energy (z.more _) le_rfl).scale _)⟩

/-- If the signal satisfies `Size S ρ r A`, `Tile ι S B` holds and the old temperature `θ` has an
energy bound at radius `r` along `ι`, then for all `n` and `δ` the trial temperature has some finite
energy bound at radius `r` along `tower ι n δ`. -/
lemma Size.heatEnergy (k : b'.Size S ρ r A) (z : Tile ι S B) (p : Energy ι r M θ)
    (n : Plane) (δ : ℝ) :
    ∃ D, Energy (tower ι n δ) r D (b'.temp θ δ) :=
  ⟨_,(p.up _).add ((k.heat.energy (z.more _) le_rfl).scale _)⟩

end Signal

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

/-- If `x` has the weighted bound `FastVec S ρ r A` and `y` the unweighted bound `BVec r B`, the dot
product `x·y` satisfies `Fast S ρ r (2 B A)`. -/
lemma FastVec.pair (a : FastVec S ρ r A x) (b : BVec r B y) :
    Fast S ρ r (2*B*A) (Fiber.pair x y) :=
  ((a.x.mul b.x).add (a.y.mul b.y)).mono (le_of_eq (by ring))

/-- The same as `FastVec.pair` with the factors in the other order: `y·x` satisfies `Fast S ρ r (2 B
A)` when `FastVec S ρ r A x` and `BVec r B y`. -/
lemma FastVec.pair' (a : FastVec S ρ r A x) (b : BVec r B y) :
    Fast S ρ r (2*B*A) (Fiber.pair y x) :=
  ((a.x.mul' b.x).add (a.y.mul' b.y)).mono (le_of_eq (by ring))

/-- If `FastVec S ρ r A x` and the matrix field `F` satisfies `BMat r B`, then the product `F x`
satisfies `FastVec S ρ r (2 B A)`. -/
lemma FastVec.times (a : FastVec S ρ r A x) (b : BMat r B F) :
    FastVec S ρ r (2*B*A) (Fiber.times F x) := ⟨a.pair' b.x,a.pair' b.y⟩

/-- If `FastVec S ρ r A x` and the scalar field `f` satisfies `Bound r B`, then `f x` satisfies
`FastVec S ρ r (B A)`. -/
lemma FastVec.byScalar (a : FastVec S ρ r A x) (b : Bound r B f) :
    FastVec S ρ r (B*A) (Fiber.byScalar f x) := ⟨a.x.mul' b,a.y.mul' b⟩

/-- If the scalar field `f` satisfies `Fast S ρ r A` and the vector field `x` satisfies `BVec r B`,
then `f x` satisfies `FastVec S ρ r (A B)`. -/
lemma Fast.byVec (a : Fast S ρ r A f) (b : BVec r B x) :
    FastVec S ρ r (A*B) (byScalar f x) := ⟨a.mul b.x,a.mul b.y⟩

/-- `FastVec S ρ r A` is preserved by the rotation `perp x = (-x₂, x₁)`. -/
lemma FastVec.perp (a : FastVec S ρ r A x) :
    FastVec S ρ r A (Fiber.perp x) := ⟨a.y.neg,a.x⟩

/-- If `Fast S ρ r A f` then the buoyancy vector `forcing f = (0, f)` satisfies
`FastVec S ρ r A`. -/
lemma Fast.forcing (a : Fast S ρ r A f) :
    FastVec S ρ r A (Fiber.forcing f) := ⟨(Fast.zero a.rad).mono a.nn,a⟩

/-- If `FastBody S ρ r A X` and `Fast S ρ r B θ`, the net acceleration `net θ X = X_tt - (0, θ)`
satisfies `FastVec S ρ r (A + B)`. -/
lemma FastBody.net (a : FastBody S ρ r A X) (b : Fast S ρ r B θ) :
    FastVec S ρ r (A+B) (Fiber.net θ X) := a.c.sub b.forcing

/-- The first components of the three entries of a body with `FastBody S ρ r A` form a jet with
`FastJet S ρ r A`. -/
lemma FastBody.fst (h : FastBody S ρ r A X) : FastJet S ρ r A (parallel X) :=
  ⟨h.a.x,h.b.x,h.c.x⟩

/-- The second components of the three entries of a body with `FastBody S ρ r A` form a jet with
`FastJet S ρ r A`. -/
lemma FastBody.snd (h : FastBody S ρ r A X) : FastJet S ρ r A (acrossRow X) :=
  ⟨h.a.y,h.b.y,h.c.y⟩

/-- Two jets with the bound `FastJet S ρ r A`, taken as first and second components, form a body
with `FastBody S ρ r A`. -/
lemma FastJet.rows (h : FastJet S ρ r A a) (k : FastJet S ρ r A b) :
    FastBody S ρ r A (Fiber.rows a b) := ⟨⟨h.a,k.a⟩,⟨h.b,k.b⟩,⟨h.c,k.c⟩⟩

/-- Leibniz product of jets: if `FastJet S ρ r A a` and `BJet r B b`, then `jetMul a b` (the product
`a₀ b₀` with its first and second time derivatives expressed by the product rule) satisfies `FastJet
S ρ r (4 B A)`. -/
lemma FastJet.mul (h : FastJet S ρ r A a) (k : BJet r B b) :
    FastJet S ρ r (4*B*A) (jetMul a b) := by
  have := h.a.nn
  have := k.a.nn
  exact ⟨(h.a.mul k.a).mono (by nlinarith),
    ((h.b.mul k.a).add (h.a.mul k.b)).mono (by nlinarith),
    (((h.c.mul k.a).add (h.b.mul k.b)).add
      ((h.b.mul k.b).add (h.a.mul k.c))).mono (le_of_eq (by ring))⟩

/-- The same as `FastJet.mul` with the factors in the other order: `jetMul b a` satisfies `FastJet S
ρ r (4 B A)`. -/
lemma FastJet.mul' (h : FastJet S ρ r A a) (k : BJet r B b) :
    FastJet S ρ r (4*B*A) (jetMul b a) := by rw [jetMul_comm];exact h.mul k

/-- If `FastBody S ρ r A X` and the scalar jet `a` satisfies `BJet r B`, the Leibniz product `jetBy
a X` of the scalar jet with the body satisfies `FastBody S ρ r (4 B A)`. -/
lemma FastBody.byJet (h : FastBody S ρ r A X) (k : BJet r B a) :
    FastBody S ρ r (4*B*A) (jetBy a X) := (h.fst.mul' k).rows (h.snd.mul' k)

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

/-- The entrywise bound `BMat r A` is preserved by the transpose. -/
lemma BMat.turn (a : BMat r A F) : BMat r A (Fiber.turn F) :=
  ⟨⟨a.x.x,a.y.x⟩,⟨a.x.y,a.y.y⟩⟩

/-- The first components of the three entries of a body with `BBody r A` form a jet with
`BJet r A`. -/
lemma BBody.fst (a : BBody r A X) : BJet r A (parallel X) := ⟨a.a.x,a.b.x,a.c.x⟩
/-- The second components of the three entries of a body with `BBody r A` form a jet with `BJet r
A`. -/
lemma BBody.snd (a : BBody r A X) : BJet r A (acrossRow X) := ⟨a.a.y,a.b.y,a.c.y⟩

/-- If the scalar jet `a` satisfies `FastJet S ρ r A` and the body `X` satisfies `BBody r B`, the
Leibniz product `jetBy a X` satisfies `FastBody S ρ r (4 B A)`. -/
lemma FastJet.byBody (h : FastJet S ρ r A a) (k : BBody r B X) :
    FastBody S ρ r (4*B*A) (jetBy a X) := (h.mul k.fst).rows (h.mul k.snd)

/-- If `FastBody S ρ r A X` and the matrix jet `J` satisfies `BTensor r B`, then `actOn J X` (the
product `J₀ X₀` with its first and second time derivatives expressed by the product rule) satisfies
`FastBody S ρ r (8 B A)`. -/
lemma FastBody.act (h : FastBody S ρ r A X) (k : BTensor r B J) :
    FastBody S ρ r (8*B*A) (actOn J X) := by
  have := h.a.x.nn
  have := k.a.x.x.nn
  exact ⟨(h.a.times k.a).mono (by nlinarith),
    ((h.a.times k.b).add (h.b.times k.a)).mono (by nlinarith),
    (((h.a.times k.c).add (h.b.times k.b)).add
      ((h.b.times k.b).add (h.c.times k.a))).mono (le_of_eq (by ring))⟩

/-- If `FastBody S ρ r A X` and the derivatives `jetD ι X` satisfy `BTensor r B`, then the flux with
its two time derivatives, `jetFlux ι X`, satisfies `FastBody S ρ r (4 B A)`. -/
lemma FastBody.flux (h : FastBody S ρ r A X) (k : BTensor r B (jetD ι X)) :
    FastBody S ρ r (4*B*A) (jetFlux ι X) :=
  (h.fst.mul (b:=jetCol (ι ey) (acrossRow X)) ⟨k.a.y.y,k.b.y.y,k.c.y.y⟩).rows
    (h.fst.mul (b:=jetCol (ι ex) (acrossRow X)) ⟨k.a.y.x,k.b.y.x,k.c.y.x⟩).neg

/-- Differentiation costs radius. If `Fast S ρ r A f`, `S` is closed, `0 < s < r` and `‖ι‖ ≤ B`,
then `grad ι f` satisfies `FastVec S ρ s (B (tax r s A))`, where `tax r s = 4r/(r-s)²`. -/
lemma Fast.grad (h : Fast S ρ r A f) (l : IsClosed S) (i : 0<s) (j : s<r) (k : ‖ι‖ ≤ B) :
    FastVec S ρ s (B*(tax r s*A)) (Fiber.grad ι f) :=
  ⟨h.col l _ i j (ex_image k),h.col l _ i j (ey_image k)⟩

/-- If `FastJet S ρ r A a`, `S` is closed, `0 < s < r` and `‖ι‖ ≤ B`, then the rotated gradients
`coil ι a` satisfy `FastBody S ρ s (B (tax r s A))`. -/
lemma FastJet.coil (h : FastJet S ρ r A a) (l : IsClosed S)
    (i : 0<s) (j : s<r) (k : ‖ι‖ ≤ B) : FastBody S ρ s (B*(tax r s*A)) (Fiber.coil ι a) :=
  ⟨(h.a.grad l i j k).perp,(h.b.grad l i j k).perp,(h.c.grad l i j k).perp⟩

/-- If `BVec r A x`, `0 < s < r` and `‖ι‖ ≤ B`, then the derivative matrix `D ι x` satisfies `BMat s
(B (tax r s A))`. -/
lemma BVec.der (a : BVec r A x) (hs : 0<s) (e : s<r) (k : ‖ι‖ ≤ B) :
    BMat s (B*(tax r s*A)) (D ι x) :=
  ⟨⟨a.x.col _ hs e (ex_image k),a.x.col _ hs e (ey_image k)⟩,
    ⟨a.y.col _ hs e (ex_image k),a.y.col _ hs e (ey_image k)⟩⟩

/-- If `BBody r A X`, `0 < s < r` and `‖ι‖ ≤ B`, then the derivative matrices `jetD ι X` of the
three entries satisfy `BTensor s (B (tax r s A))`. -/
lemma BBody.der (a : BBody r A X) (hs : 0<s) (e : s<r) (k : ‖ι‖ ≤ B) :
    BTensor s (B*(tax r s*A)) (jetD ι X) :=
  ⟨a.a.der hs e k,a.b.der hs e k,a.c.der hs e k⟩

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
namespace Signal
variable {b' : Signal P T}

/-- The constant `M tax(r,s) A (1 + 4 K A)` bounding the unscaled defects `drift` and `force` at the
smaller radius `s`, for a signal of size `A` at radius `r`, with `‖ι‖ ≤ M` and weight bounded by
`K`. With `s = r/2` and `K = A` it is `L₀ = (16 M/r) A (1 + 4A²)` of the companion. -/
def loss (r s M K A : ℝ) := M*tax r s*A*(1+4*K*A)

/-- Weighted bound for the unscaled flux defect. If `b'` satisfies `Size S ρ r A`, `S` is closed, `0
< s < r`, `‖ι‖ ≤ M` and `‖ρ.w‖ ≤ K`, then `b'.drift ι` satisfies `FastBody (tube S) ρ s (loss r s M
K A)`. -/
lemma Size.drift (k : b'.Size S ρ r A) (l : IsClosed S) (i : 0<s) (j : s<r)
    (m : ‖ι‖ ≤ M) (w : ‖ρ.w‖ ≤ K) :
    FastBody (tube S) ρ s (loss r s M K A) (b'.drift ι) := by
  have q := (still_bound ι).trans m
  have c := k.flow.coil (tube_closed l) i j q
  have d := (k.y.shrink i j.le).flux ((k.y.plain w).der i j q)
  exact (c.sub d).mono (le_of_eq (by unfold loss;ring))

/-- Weighted bound for the unscaled momentum defect. If `b'` satisfies `Size S ρ r A`, `S` is
closed, `0 < s < r`, `‖ι‖ ≤ M` and `‖ρ.w‖ ≤ K`, then `b'.force ι` satisfies `FastVec (tube S) ρ s
(loss r s M K A)`. -/
lemma Size.force (k : b'.Size S ρ r A) (l : IsClosed S) (i : 0<s) (j : s<r)
    (m : ‖ι‖ ≤ M) (w : ‖ρ.w‖ ≤ K) :
    FastVec (tube S) ρ s (loss r s M K A) (b'.force ι) := by
  have q := (still_bound ι).trans m
  have c := k.press.grad (tube_closed l) i j q
  have d := ((k.y.net k.heat).shrink i j.le).times ((k.y.a.plain w).der i j q).turn
  exact (d.sub c).mono (le_of_eq (by unfold loss;ring))

/-- The energy size `δ² B K loss(r,s,M,K,A)` of the two defects of the trial; `B` is the tiling
constant of the support and `K` the bound on the weight. With `s = r/2` and `B = K = A` it is
`E₀ = μ² A² L₀` of the companion (`δ` in the role of `μ`). -/
def price (r s M K A B δ : ℝ) := δ^2 * (B*(K*loss r s M K A))

/-- Energy bounds for the defects of the trial. If `b'` satisfies `Size S ρ r A`, `S` is closed, `0
< s < r`, `‖ι‖ ≤ M`, `‖ρ.w‖ ≤ K` and `Tile ι S B`, then for all `n` and `δ` the flux defect
`b'.defect ι δ` and the momentum defect `b'.error ι δ` have energy bounds `price r s M K A B δ` at
radius `s` along `tower ι n δ`. -/
lemma Size.errors (k : b'.Size S ρ r A) (l : IsClosed S) (i : 0<s) (j : s<r)
    (m : ‖ι‖ ≤ M) (w : ‖ρ.w‖ ≤ K) (z : Tile ι S B) (n : Plane) (δ : ℝ) :
    Errors (tower ι n δ) s (price r s M K A B δ) (b'.defect ι δ) (b'.error ι δ) := by
  have t : Tile (tower ι n δ) (tube S) B := z.more _
  have u := ((k.drift l i j m w).energy t w).scale (δ^2)
  have v := ((k.force l i j m w).energy t w).scale (δ^2)
  rw [abs_of_nonneg (sq_nonneg _)] at u v
  exact ⟨u,v⟩

/-- The radius in a `Size` bound may be decreased to any `s` with `0 < s ≤ r`. -/
lemma Size.shrink (k : b'.Size S ρ r A) (i : 0<s) (j : s≤r) : b'.Size S ρ s A :=
  ⟨k.y.shrink i j,k.heat.shrink i j,k.flow.shrink i j,k.press.shrink i j⟩

/-- The constant in a `Size` bound may be increased. -/
lemma Size.mono (k : b'.Size S ρ r A) (e : A≤B) : b'.Size S ρ r B :=
  ⟨k.y.mono e,k.heat.mono e,k.flow.mono e,k.press.mono e⟩

/-- Change of weight in a `Size` bound: if `K ≥ 0` and `ρ.w t ≤ K ν.w t` for all `t`, then `Size S ρ
r A` implies `Size S ν r (K A)`. -/
lemma Size.change (k : b'.Size S ρ r A) (d : domin ρ ν K) (w : 0≤K) :
    b'.Size S ν r (K*A) :=
  ⟨k.y.change d w,k.heat.change d w,k.flow.change d w,k.press.change d w⟩

end Signal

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

/-- If the three entries of the body `X` have `C^∞` components, so do those of `d • X`. -/
lemma Nice.scale (a : Nice X) (d : ℝ) : Nice (d • X) :=
  ⟨a.a.scale d,a.b.scale d,a.c.scale d⟩

/-- If `TensorSup ι r A J` then `d • J` has the multiplier bound with constant `|d| A`. -/
lemma TensorSup.scale (a : TensorSup ι r A J) (d : ℝ) :
    TensorSup ι r (|d| * A) (d • J) := ⟨a.a.scale d,a.b.scale d,a.c.scale d⟩

/-- Multiplier bounds `TensorSup` with constants `A` for `J` and `B` for `J'` give constant `A + B`
for `J - J'`. -/
lemma TensorSup.sub {J' : Tensor P T} (a : TensorSup ι r A J) (b : TensorSup ι r B J') :
    TensorSup ι r (A+B) (J-J') := ⟨a.a.sub b.a,a.b.sub b.b,a.c.sub b.c⟩

/-- The gradient along `ι` is additive on `C^∞` scalar fields. This is Mathlib's `fderiv_add`
in each component, through `col_add`. -/
lemma grad_sum (ι : Hom Plane P) (a : Reg f) (b : Reg g) :
    grad ι (f+g) = grad ι f + grad ι g := Prod.ext (col_add _ a b) (col_add _ a b)

/-- The gradient along `ι` commutes with multiplication of a `C^∞` scalar field by a real number.
This is Mathlib's `fderiv_const_smul` in each component, through `col_smul`. -/
lemma grad_scale (ι : Hom Plane P) (d : ℝ) (a : Reg f) :
    grad ι (d • f) = d • grad ι f := Prod.ext (col_smul _ _ a) (col_smul _ _ a)

/-- If the three entries of `X` have `C^∞` components and `θ` is `C^∞`, the net acceleration `net θ
X` has `C^∞` components. -/
lemma Nice.net (a : Nice X) (c : Reg θ) : Good (Fiber.net θ X) :=
  a.c.sub ⟨contDiff_const,c⟩

namespace Signal
variable (b' : Signal P T)

/-- The principal deformation coefficients `(F_*, (F_*)_t, (F_*)_tt)`: the lifted old triple `frames
ι X = (I + D X, D X_t, D X_tt)` plus the outer products `(∂_z Y) ⊗ n`, `(∂_z Y_t) ⊗ n`, `(∂_z Y_tt)
⊗ n`. These are the terms of the trial coefficients carrying no explicit power of `δ`. -/
def flowStar (ι : Hom Plane P) (X : Body P T) (n : Plane) :=
  upT (frames ι X) + on3 (fun x => outer x (face n)) (dzB b'.y)

/-- The principal material temperature gradient `x_* = ∇θ + (∂_z h₁) n`, with `∇θ` taken along `ι`
and lifted to `P × ℝ`. -/
def heatStar (ι : Hom Plane P) (θ : Field P T) (n : Plane) :=
  upV (grad ι θ) + byScalar (dz b'.heat) (face n)

/-- The principal gradient of the net acceleration `C_* = D (net θ X) + ∂_z (net heat y) ⊗ n`, with
the old term taken along `ι` and lifted to `P × ℝ`. -/
def netStar (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (n : Plane) :=
  upM (D ι (net θ X)) + outer (dzV (net b'.heat b'.y)) (face n)

variable {b'}
/-- Expansion of the trial deformation coefficients. If `δ ≠ 0` and the three entries of `X` and of
`b'.y` have `C^∞` components, then `frames (tower ι n δ) (b'.path X δ) = b'.flowStar ι X n + δ •
jetD (still ι) b'.y`. -/
lemma expand (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane) (a : Nice X) (b : Nice b'.y) :
    frames (tower ι n δ) (b'.path X δ) =
      b'.flowStar ι X n + δ • jetD (still ι) b'.y := by
  rw [path,frames_add _ a.up (b.scale _),jetD_scale _ _ b,tower_jet h,flowStar]
  unfold tower
  rw [frames_up _ _ a,add_assoc]

/-- Expansion of the trial temperature gradient. If `δ ≠ 0` and `θ`, `b'.heat` are `C^∞`, then `grad
(tower ι n δ) (b'.temp θ δ) = b'.heatStar ι θ n + δ • grad (still ι) b'.heat`. -/
lemma expand_temp (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane) (a : Reg θ) (b : Reg b'.heat) :
    grad (tower ι n δ) (b'.temp θ δ) =
      b'.heatStar ι θ n + δ • grad (still ι) b'.heat := by
  have y : Reg (δ • b'.heat) := contDiff_const.smul b
  rw [temp,grad_sum _ a.up y,grad_scale _ _ b,tower_grad h,heatStar]
  unfold tower
  rw [grad_up _ _ a,add_assoc]

/-- Expansion of the gradient of the trial net acceleration. If `δ ≠ 0` and `net θ X`, `net b'.heat
b'.y` have `C^∞` components, then `D (tower ι n δ)` of the net acceleration of the trial equals
`b'.netStar ι θ X n + δ • D (still ι) (net b'.heat b'.y)`. -/
lemma expand_net (h : δ ≠ 0) (ι : Hom Plane P) (n : Plane)
    (a : Good (net θ X)) (b : Good (net b'.heat b'.y)) :
    D (tower ι n δ) (net (b'.temp θ δ) (b'.path X δ)) =
      b'.netStar ι θ X n + δ • D (still ι) (net b'.heat b'.y) := by
  rw [temp,path,net_scale_add,show net (up θ) (upB X)=upV (net θ X) from rfl,
    D_add _ a.up (b.scale _),D_scale _ _ b,tower_D h,netStar]
  unfold tower
  rw [D_up _ _ a,add_assoc]

end Signal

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

/-- A joint multiplier bound with constant `A` at radius `r` along `ι` for a triple of matrix fields
`J`, a matrix field `C` and a vector field `x`. -/
structure Band (ι : Hom Plane P) (r A : ℝ) (J : Tensor P T) (C : Mat P T)
    (x : Vec P T) : Prop where
  /-- The multiplier bound for the three matrix fields. -/
  flow : TensorSup ι r A J
  /-- The multiplier bound for the matrix field. -/
  net : MatrixBound ι r A C
  /-- The multiplier bound for the vector field. -/
  heat : Uniform ι r A x

/-- The five material coefficients of `(θ, X)` have multiplier bound `A` at radius `r` along `ι`:
the triple `frames ι X = (I + D X, D X_t, D X_tt)`, the matrix `D (net θ X)` and the temperature
gradient `grad ι θ`. -/
abbrev Stored (ι : Hom Plane P) (r A : ℝ) (θ : Field P T) (X : Body P T) :=
  Band ι r A (frames ι X) (D ι (net θ X)) (grad ι θ)

namespace Band
variable {J' : Tensor P T}

/-- The constant of a `Band` may be increased. -/
lemma mono (h : Band ι r A J C x) (e : A ≤ B) :
    Band ι r B J C x := ⟨h.flow.mono e,h.net.mono e,h.heat.mono e⟩
/-- The radius of a `Band` may be decreased to any `s` with `0 < s ≤ r`. -/
lemma shrink (h : Band ι r A J C x) (i : 0<s) (j : s≤r) :
    Band ι s A J C x := ⟨h.flow.shrink i j,h.net.shrink i j,h.heat.shrink i j⟩
/-- Multiplying the three members of a `Band` by a real `d` multiplies the constant by `|d|`. -/
lemma scale (h : Band ι r A J C x) (d : ℝ) :
    Band ι r (|d| * A) (d • J) (d • C) (d • x) :=
  ⟨h.flow.scale d,h.net.scale d,h.heat.scale d⟩
/-- `Band`s with constants `A` and `B` add to a `Band` with constant `A + B` for the sums. -/
lemma add (h : Band ι r A J C x) (k : Band ι r B J' F y) :
    Band ι r (A+B) (J+J') (C+F) (x+y) := ⟨h.flow.add k.flow,h.net.add k.net,h.heat.add k.heat⟩
/-- If `(J, C, x)` has a `Band` with constant `A` and the differences `(J' - J, F - C, y - x)` have
one with constant `B`, then `(J', F, y)` has a `Band` with constant `A + B`. -/
lemma close (h : Band ι r A J C x) (k : Band ι r B (J'-J) (F-C) (y-x)) :
    Band ι r (A+B) J' F y := by
  simpa only [add_sub_cancel] using h.add k
/-- A `Band` along `ι` lifts to `P × ℝ`: the lifted fields satisfy the same bound along `ι.prod φ`,
for every continuous linear `φ : Plane → ℝ`. -/
lemma up (h : Band ι r A J C x) (φ : Hom Plane ℝ) :
    Band (ι.prod φ) r A (upT J) (upM C) (upV x) :=
  ⟨h.flow.up φ,h.net.up φ,h.heat.up φ⟩
end Band

namespace Signal
variable {b' : Signal P T}

/-- The five material coefficients of the pair `(b'.temp θ δ, W)` along `tower ι n δ` differ from
the principal coefficients `flowStar`, `netStar`, `heatStar` by at most `A` in multiplier norm at
radius `r` (a `Band` for the three differences). -/
def Gap (b' : Signal P T) (ι : Hom Plane P) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (r A : ℝ) (W : Body (P × ℝ) T) :=
  Band (tower ι n δ) r A
    (frames (tower ι n δ) W - b'.flowStar ι X n)
    (D (tower ι n δ) (net (b'.temp θ δ) W) - b'.netStar ι θ X n)
    (grad (tower ι n δ) (b'.temp θ δ) - b'.heatStar ι θ n)

/-- The principal coefficients `flowStar`, `netStar`, `heatStar` have multiplier bound `A` at radius
`r` along `tower ι n δ`. -/
abbrev Star (b' : Signal P T) (ι : Hom Plane P) (n : Plane) (δ : ℝ)
    (θ : Field P T) (X : Body P T) (r A : ℝ) :=
  Band (tower ι n δ) r A (b'.flowStar ι X n) (b'.netStar ι θ X n) (b'.heatStar ι θ n)

/-- If the coefficients of `(b'.temp θ δ, Q)` are within `B` of the principal ones and the principal
ones are bounded by `A`, then they are bounded by `A + B`: `Stored (tower ι n δ) r (A + B) (b'.temp
θ δ) Q`. -/
lemma Gap.stored (g : b'.Gap ι n δ θ X r B Q) (h : b'.Star ι n δ θ X r A) :
    Stored (tower ι n δ) r (A+B) (b'.temp θ δ) Q := h.close g

/-- The radius in a `Gap` may be decreased to any `s` with `0 < s ≤ r`. -/
lemma Gap.shrink (g : b'.Gap ι n δ θ X r B Q) (i : 0<s) (j : s≤r) :
    b'.Gap ι n δ θ X s B Q := Band.shrink g i j

/-- The constant in a `Gap` may be increased. -/
lemma Gap.mono (g : b'.Gap ι n δ θ X r B Q) (e : B ≤ A) :
    b'.Gap ι n δ θ X r A Q := Band.mono g e

end Signal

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

/-- Multiplier bound for a gradient in other directions. If `Mult ι r A f`, `0 < s < r` and `κ` is a
continuous linear map from the plane to `P` with `‖κ‖ ≤ M`, then `grad κ f` has the multiplier bound
`Uniform ι s (M (tax r s A))` along `ι`. -/
lemma Mult.dir (a : Mult ι r A f) (hs : 0<s) (l : s<r)
    {κ : Hom Plane P} (k : ‖κ‖ ≤ M) :
    Uniform ι s (M*(tax r s*A)) (grad κ f) :=
  ⟨a.col _ hs l (ex_image k),a.col _ hs l (ey_image k)⟩

/-- If `Uniform ι r A x`, `0 < s < r` and `‖κ‖ ≤ M`, then the derivative matrix `D κ x` has the
multiplier bound `MatrixBound ι s (M (tax r s A))`. -/
lemma Uniform.dir (a : Uniform ι r A x) (hs : 0<s) (l : s<r)
    {κ : Hom Plane P} (k : ‖κ‖ ≤ M) :
    MatrixBound ι s (M*(tax r s*A)) (D κ x) :=
  ⟨a.x.dir hs l k,a.y.dir hs l k⟩

/-- If `BodySup ι r A X`, `0 < s < r` and `‖κ‖ ≤ M`, then `jetD κ X` has the multiplier bound
`TensorSup ι s (M (tax r s A))`. -/
lemma BodySup.dir (a : BodySup ι r A X) (hs : 0<s) (l : s<r)
    {κ : Hom Plane P} (k : ‖κ‖ ≤ M) :
    TensorSup ι s (M*(tax r s*A)) (jetD κ X) :=
  ⟨a.a.dir hs l k,a.b.dir hs l k,a.c.dir hs l k⟩

namespace Signal
variable {b' : Signal P T}

/-- The constant `|δ| M tax(r,s) K (A + A)` bounding the distance of the trial coefficients from the
principal ones. With `s = r/2` and `K = A` it is `D₀ = 2 |δ| (16 M/r) A²` of the companion. -/
def driftCost (r s K M A δ : ℝ) := |δ| * (M*(tax r s*(K*(A+A))))

/-- The trial coefficients are close to the principal ones. If `b'` satisfies `Size S ρ r A`, `Tile
ι S B` holds, `δ ≠ 0`, `0 < s < r`, `‖ρ.w‖ ≤ K`, `‖ι‖ ≤ M`, the entries of `X` have `C^∞` components
and `θ` is `C^∞`, then `b'.Gap` holds for the trial trajectory `b'.path X δ` at radius `s` with
constant `driftCost r s K M A δ`: each difference is `δ` times one old-scale derivative of the
wave. -/
lemma Size.slow (b : b'.Size S ρ r A) (t : Tile ι S B) (h : δ ≠ 0)
    (i : 0<s) (j : s<r) (k : ‖ρ.w‖ ≤ K) (m : ‖ι‖ ≤ M) (n : Plane)
    (y : Nice X) (p : Reg θ) :
    b'.Gap ι n δ θ X s (driftCost r s K M A δ) (b'.path X δ) := by
  have z : Tile (tower ι n δ) (tube S) B := t.more _
  have c := (still_bound ι).trans m
  have f := b.reg.1
  have l := le_add_of_nonneg_right b.nn (a:=A)
  have u := ((b.y.mono l).mult z k).dir i j c
  have v := ((b.heat.mono l).mult z k).dir i j c
  have w := ((b.y.net b.heat).mult z k).dir i j c
  unfold Gap
  rw [expand h ι n y f, expand_net h ι n (y.net p) (f.net b.heat.reg),
    expand_temp h ι n p b.heat.reg,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨u.scale _,w.scale _,v.scale _⟩

/-- Adding a correction to a `Gap`. If `(b'.temp θ δ, U₁)` has a `Gap` with constant `A`, the
entries of `U₁`, `U₂` have `C^∞` components, `b'.temp θ δ` is `C^∞`, and the derivatives `jetD
(tower ι n δ) U₂` have multiplier bound `B` at radius `r`, then `U₁ + U₂` has a `Gap` with constant
`A + B`. -/
lemma Gap.add (g : b'.Gap ι n δ θ X r A U₁) (y : Nice U₁) (d : Reg (b'.temp θ δ))
    (h : TensorSup (tower ι n δ) r B (jetD (tower ι n δ) U₂)) (u : Nice U₂) :
    b'.Gap ι n δ θ X r (A+B) (U₁+U₂) := by
  unfold Gap
  rw [frames_add _ y u, net_add, D_add _ (y.net d) u.c,
    add_sub_right_comm,add_sub_right_comm (D _ _)]
  exact ⟨g.flow.add h,g.net.add h.c,g.heat.mono (le_add_of_nonneg_right h.a.x.x.sup.nn)⟩

end Signal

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

/-- The constant scalar field with value `z` has multiplier bound `|z|` at every radius `r > 0`. -/
lemma Mult.lit (ι : Hom Plane P) (T z : ℝ) (i : 0<r) :
    Mult ι r |z| (Fiber.lit (P:=P) (T:=T) z) := by
  have h := (Mult.one (T:=T) (ι:=ι) i).scale z
  rw [mul_one,←Algebra.algebraMap_eq_smul_one] at h
  exact h

/-- If `‖n‖ ≤ M` (sup norm on `ℝ × ℝ`) and `r > 0`, the constant vector field `face n` has
multiplier bound `M` at radius `r`. -/
lemma Uniform.face (ι : Hom Plane P) (T : ℝ) (i : 0<r) (h : ‖n‖ ≤ M) :
    Uniform ι r M (Fiber.face (T:=T) n) :=
  ⟨(Mult.lit ι T _ i).mono ((norm_fst_le n).trans h),
    (Mult.lit ι T _ i).mono ((norm_snd_le n).trans h)⟩

/-- Multiplier bounds `A` for `x` and `B` for `y` give the bound `A B` for the outer product `x ⊗
y`. -/
lemma Uniform.outer (a : Uniform ι r A x) (b : Uniform ι r B y) :
    MatrixBound ι r (A*B) (Fiber.outer x y) :=
  ⟨b.byScalar a.x,b.byScalar a.y⟩

/-- If the body `X` has multiplier bound `A` and the vector field `y` has multiplier bound `B`, the
three outer products of the entries of `X` with `y` have multiplier bound `A B`. -/
lemma BodySup.outer (a : BodySup ι r A X) (b : Uniform ι r B y) :
    TensorSup ι r (A*B) (on3 (fun x => Fiber.outer x y) X) :=
  ⟨a.a.outer b,a.b.outer b,a.c.outer b⟩

/-- The derivative in the new angle commutes with `net`: if the acceleration `Q.2.2` has `C^∞`
components and `u` is `C^∞`, then `∂_z (net u Q) = net (∂_z u) (∂_z Q)`. -/
lemma dz_net (a : Good Q.2.2) (b : Reg u) :
    dzV (net u Q) = net (dz u) (dzB Q) := by
  apply Prod.ext
  · change dz (Q.2.2.1-0) = dz Q.2.2.1-0
    simp
  exact dz_sub a.y b

namespace Signal
variable {b' : Signal P T}

/-- The bounds on the signal needed for the principal coefficients: `Size S ρ r A` together with the
same weighted bound for the derivatives in the new angle of `y` and of `heat`. -/
structure Main (b' : Signal P T) (S : Set P) (ρ : Clock T) (r A : ℝ) : Prop where
  /-- The weighted bounds `Size` for all four fields of the signal. -/
  size : b'.Size S ρ r A
  /-- The weighted bound for `∂_z` of the displacement, velocity and acceleration of the wave. -/
  y : FastBody (tube S) ρ r A (dzB b'.y)
  /-- The weighted bound for `∂_z` of the temperature profile. -/
  heat : Fast (tube S) ρ r A (dz b'.heat)

/-- The constant in a `Main` bound may be increased. -/
lemma Main.mono (h : b'.Main S ρ r A) (a : A≤B) :
    b'.Main S ρ r B := ⟨h.size.mono a,h.y.mono a,h.heat.mono a⟩

/-- The radius in a `Main` bound may be decreased to any `s` with `0 < s ≤ r`. -/
lemma Main.shrink (h : b'.Main S ρ r A) (i : 0<s) (j : s≤r) :
    b'.Main S ρ s A := ⟨h.size.shrink i j,h.y.shrink i j,h.heat.shrink i j⟩

/-- Change of weight in a `Main` bound: if `K ≥ 0` and `ρ.w t ≤ K ν.w t` for all `t`, then `Main S ρ
r A` implies `Main S ν r (K A)`. -/
lemma Main.change (h : b'.Main S ρ r A) (c : domin ρ ν K) (w : 0≤K) :
    b'.Main S ν r (K*A) := ⟨h.size.change c w,h.y.change c w,h.heat.change c w⟩

/-- Multiplier bound for the principal coefficients. If `b'` satisfies `Main S ρ r A`, the old
coefficients satisfy `Stored ι r e θ X`, `Tile ι S B` holds, `‖ρ.w‖ ≤ K` and `‖n‖ ≤ M`, then for
every `δ` the principal coefficients satisfy `b'.Star` at radius `r` with constant `e + K (A + A)
M`. -/
lemma Main.star (b : b'.Main S ρ r A) (p : Stored ι r e θ X) (t : Tile ι S B)
    (k : ‖ρ.w‖ ≤ K) (m : ‖n‖ ≤ M) (δ : ℝ) :
    b'.Star ι n δ θ X r (e+K*(A+A)*M) := by
  have u : Tile (tower ι n δ) (tube S) B := t.more _
  have v := Uniform.face (tower ι n δ) T b.size.rad m
  have h := le_add_of_nonneg_right b.size.nn (a:=A)
  have y := ((b.y.mono h).mult u k).outer v
  have d := ((b.y.net b.heat).mult u k).outer v
  have q := v.byScalar ((b.heat.mono h).mult u k)
  have c := Band.up p (δ⁻¹ • carrier n)
  unfold Star netStar
  rw [dz_net b.size.reg.1.c b.size.heat.reg]
  exact ⟨c.flow.add y,c.net.add d,c.heat.add q⟩

end Signal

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
namespace Signal
variable {b' : Signal P T}

/-- Pointwise admissibility of the principal coefficients with constant `K` on the time interval
`[0,T]`: the conditions on `K` and `T` and the two quadratic-form inequalities for `F_* =
(b'.flowStar ι X n).1` and `C_* = b'.netStar ι θ X n` which, after a small perturbation, give the
hypotheses `Base` of the Newton scheme. -/
structure Admissible (b' : Signal P T) (ι : Hom Plane P) (θ : Field P T)
    (X : Body P T) (n : Plane) (K : ℝ) : Prop where
  /-- The constant satisfies `K ≥ 2`. -/
  start : 2 ≤ K
  /-- The time horizon is positive. -/
  time : 0 < T
  /-- The constant dominates the time horizon: `4T ≤ K`. -/
  span : 4*T ≤ K
  /-- The constant dominates the inverse time horizon: `1 ≤ K T`. -/
  inv : 1 ≤ K*T
  /-- Lower bound for the principal deformation gradient: `|v|² ≤ (K/4)² |F_* v|²` for all vectors
  `v`, at every parameter and time. -/
  lower : ∀ p t, lowerAt (K/2/2) (entries (b'.flowStar ι X n).1 p t)
  /-- Lower bound for the principal pressure form: `-|F_* v|² ≤ 2 (2T)² (F_* v)·(C_* v)` for all
  vectors `v`, at every parameter and time. -/
  pressure : ∀ p t, cushion (2*T) (entries (b'.flowStar ι X n).1 p t)
    (entries (b'.netStar ι θ X n) p t)

/-- From closeness to the principal coefficients to the standing hypotheses of the Newton scheme. If
`(b'.temp θ δ, Q)` has a `Gap` with constant `B`, the principal coefficients satisfy `Star` with
constant `A` and are `Admissible` with constant `K`, and `A + B ≤ K/8`, `B ≤ margin (K/2)`, then
`Base (tower ι n δ) r K (b'.temp θ δ) Q` holds. -/
lemma Gap.base (g : b'.Gap ι n δ θ X r B Q) (a : b'.Star ι n δ θ X r A)
    (c : b'.Admissible ι θ X n K) (k : A+B ≤ K/8) (l : B ≤ margin (K/2)) :
    Base (tower ι n δ) r K (b'.temp θ δ) Q := by
  have o := c.start
  have s := c.time
  have i := c.span
  have t := (g.stored a).mono k
  have y := g.flow.a.x.x.sup.nn
  have u := g.flow.a.mono l
  have v := g.net.mono l
  have q (p : P × ℝ) (t' : Time T) :=
    point_margin (K:=K/2) (by linarith) (T:=2*T) (by positivity) (by linarith)
      (c.lower p t') (c.pressure p t')
      ((a.flow.a.entries p t').trans (by linarith : A ≤ K/2))
      ((t.flow.a.entries p t').trans (by linarith : K/8 ≤ K/2))
      ((t.net.entries p t').trans (by linarith : K/8 ≤ K/2))
      (u.entries p t') (v.entries p t')
  refine ⟨c.time,by linarith,by linarith,c.inv,t.flow,t.net,fun p t => (q p t).1,?_⟩
  intro p t v
  have j := (q p t).2 v
  have e := sq_nonnegative
    (times (entries (frame (tower ι n δ) Q.1) p t) v)
  change -sq (times (entries (frame (tower ι n δ) Q.1) p t) v) ≤
    (2*T)^2*pair (times (entries (frame (tower ι n δ) Q.1) p t) v)
      (times (entries (D (tower ι n δ) (net (b'.temp θ δ) Q)) p t) v) at j
  linarith only [j,e]

end Signal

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
namespace Signal
variable {b' : Signal P T}
variable {d : ℕ} {R ε : ℝ}

/-- The coefficient discrepancy `D₀` of the trial at radius `r/2`: `driftCost` with weight bound and
size both equal to `A` and `‖ι‖ ≤ R`, that is `|δ| R (16/r) (2A²)`. -/
def strain (r R A δ : ℝ) := driftCost r (r/2) A R A δ
/-- The energy size `E₀` of the defects of the trial at radius `r/2`: `price` with tiling constant,
weight bound and size all equal to `A` and `‖ι‖ ≤ R`. -/
def load (r R A δ : ℝ) := price r (r/2) R A A A δ
/-- The bound `P₀ = A + 2A³` for the principal coefficients, written `A + A (A + A) A`. -/
def principal (A : ℝ) := A+A*(A+A)*A

/-- The hypotheses of the insertion theorem: an exact old solution `(θ, X)` over `ι` with periods
`Γ` and covering exponent `d` (`Mesh ι Γ d`; the number of old angles in the companion), a wave `b'`
with carrier `n` supported over `S`, and a single constant `A` bounding the old coefficients, the
square-root support area, the weight, the carrier and the wave at radius `r ≤ 1`; `R` bounds `‖ι‖`
and `K` is the admissibility constant. -/
structure Flight (b' : Signal P T) (ι : Hom Plane P) (Γ : Set P) (ht : 0<T) (θ : Field P T)
    (X : Body P T) (n : Plane) (S : Set P) (ρ : Clock T) (r A R K : ℝ) (d : ℕ) : Prop where
  /-- The old pair `(θ, X)` is an exact solution for `ι` with periods `Γ`. -/
  old : Exact ι Γ ht θ X
  /-- The old temperature is independent of time. -/
  steady : Step ht θ 0
  /-- `Mesh ι Γ d`: for every `0 < h ≤ 1`, the image under `ι` of the ball of radius `h` is covered,
  modulo the periods `Γ`, by at most `(2/h)^d` balls of radius `h` in `P`. -/
  mesh : Mesh ι Γ d
  /-- The old body has some finite energy bound at radius `r`. -/
  energy : ∃ L, BodyEnergy ι r L X
  /-- The old temperature has some finite energy bound at radius `r`. -/
  heat : ∃ L, Energy ι r L θ
  /-- The five old material coefficients have multiplier bound `A` at radius `r`. -/
  stored : Stored ι r A θ X
  /-- The support set `S` is closed. -/
  closed : IsClosed S
  /-- `Tile ι S A`: the part of each fibre of `ι` lying in `S` is contained in a compact set of
  square-root area at most `A`, locally uniformly in the base point. -/
  tile : Tile ι S A
  /-- The time weight has sup norm at most `A`. -/
  clock : ‖ρ.w‖ ≤ A
  /-- The carrier has norm at most `A`. -/
  direction : ‖n‖ ≤ A
  /-- The embedding `ι` has operator norm at most `R`. -/
  size : ‖ι‖ ≤ R
  /-- The radius is at most `1`. -/
  rad : r≤1
  /-- The wave is a packet over the old solution with carrier `n`. -/
  packet : b'.Packet ι Γ ht θ X n
  /-- The wave and its derivatives in the new angle have weighted bounds `A` at radius `r`. -/
  main : b'.Main S ρ r A
  /-- The principal coefficients are admissible with constant `K`. -/
  admissible : b'.Admissible ι θ X n K

/-- The conditions on the wavelength `δ`, the derivative scale `M` and the Newton rate `ε` under
which the insertion can be carried out, in terms of the constants `r`, `A`, `R`, `K`, `d` of a
`Flight`. -/
structure Fit (r A R K : ℝ) (d : ℕ) (δ M ε : ℝ) : Prop where
  /-- The wavelength is positive. -/
  pitch : 0<δ
  /-- `M` bounds the enlarged embedding: `max R (2A/δ) ≤ M`. -/
  large : max R (δ⁻¹*(2*A)) ≤ M
  /-- The trial coefficients stay below `K/8`: `P₀ + D₀ ≤ K/8`. -/
  comfort : principal A + strain r R A δ ≤ K/8
  /-- The discrepancy `D₀` is within the stability margin `margin (K/2)`. -/
  perturb : strain r R A δ ≤ margin (K/2)
  /-- The Newton rate is positive. -/
  speed : 0<ε
  /-- The Newton rate is at most `1/2`. -/
  short : ε ≤ 1/2
  /-- The smallness condition `Dense.small` of the Newton scheme with `d + 1` angles at radius `r/2`
  and defect size `E₀ = load r R A δ`: `stride (d+1) * outlay (r/2) K M (d+1) * E₀ ≤ ε`. -/
  small : stride (d+1) * outlay (r/2) K M (d+1) * load r R A δ ≤ ε
  /-- The condition `Dense.limit` of the Newton scheme: `2 (outlay (r/2) K M (d+1) * E₀) ≤ margin
  K`. -/
  limit : 2*(outlay (r/2) K M (d+1) * load r R A δ) ≤ margin K

namespace Flight
variable (a' : b'.Flight ι Γ ht θ X n S ρ r A R K d) (q : Fit r A R K d δ M ε)

include a'

/-- The radius of a `Flight` is positive. -/
lemma pos : 0<r := a'.main.size.rad
/-- The three entries of the old body of a `Flight` have `C^∞` components. -/
lemma nice : Nice X := a'.energy.choose_spec.nice
/-- The old temperature of a `Flight` is `C^∞`. -/
lemma smooth : Reg θ := a'.heat.choose_spec.smooth
/-- For every `δ` the three entries of the trial trajectory of a `Flight` have `C^∞` components. -/
lemma nicePath (δ : ℝ) : Nice (b'.path X δ) :=
  (a'.main.size.pathEnergy a'.tile a'.energy.choose_spec n δ).choose_spec.nice
/-- For every `δ` the trial temperature of a `Flight` is `C^∞`. -/
lemma smoothTemp (δ : ℝ) : Reg (b'.temp θ δ) :=
  (a'.main.size.heatEnergy a'.tile a'.heat.choose_spec n δ).choose_spec.smooth

/-- In a `Flight` the principal coefficients have multiplier bound `principal A = A + 2A³` at radius
`r/2`, for every `δ`. -/
lemma star (δ : ℝ) : b'.Star ι n δ θ X (r/2) (principal A) :=
  (a'.main.star a'.stored a'.tile a'.clock a'.direction δ).shrink
    (half_pos a'.pos) (half_le_self a'.pos.le)

/-- In a `Flight` with `δ ≠ 0` the coefficients of the trial are within `strain r R A δ` of the
principal ones at radius `r/2`. -/
lemma gap (h : δ ≠ 0) : b'.Gap ι n δ θ X (r/2) (strain r R A δ) (b'.path X δ) :=
  a'.main.size.slow a'.tile h (half_pos a'.pos) (half_lt_self a'.pos) a'.clock a'.size n
    a'.nice a'.smooth

include q
/-- Under `Flight` and `Fit` the enlarged embedding satisfies `‖tower ι n δ‖ ≤ M`. -/
lemma bound : ‖tower ι n δ‖ ≤ M := by
  apply (tower_bound q.pitch).trans
  exact (max_le_max a'.size (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left a'.direction (by norm_num)) (inv_pos.mpr q.pitch).le)).trans q.large

/-- Under `Flight` and `Fit` the trial satisfies all hypotheses `Dense` of the Newton scheme: over
`tower ι n δ` with periods `nextPeriods Γ` and `d + 1` angles, at radius `r/2`, with constant `K`,
derivative scale `M`, defect size `load r R A δ` and rate `ε`. -/
lemma dense :
    Dense (tower ι n δ) (nextPeriods Γ) ht (r/2) K M (load r R A δ) ε (d+1)
      (b'.temp θ δ) (b'.path X δ) (b'.defect ι δ) (b'.error ι δ) := by
  have i := half_pos a'.pos
  have j := half_lt_self a'.pos
  obtain ⟨_,v⟩ := a'.main.size.pathEnergy a'.tile a'.energy.choose_spec n δ
  obtain ⟨_,w⟩ := a'.main.size.heatEnergy a'.tile a'.heat.choose_spec n δ
  exact ⟨(a'.gap q.pitch.ne').base (a'.star _) a'.admissible q.comfort q.perturb,
    a'.packet.trial a'.old a'.energy.choose_spec a'.heat.choose_spec
      a'.main.size a'.tile q.pitch.ne',a'.mesh.more _,
    a'.main.size.errors a'.closed i j a'.size a'.clock a'.tile _ _,
    ⟨_,v.shrink i j.le⟩,⟨_,w.shrink i j.le⟩,a'.bound q,j.le.trans a'.rad,
    q.speed,q.short,q.small,q.limit⟩

end Flight
end Signal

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
namespace Signal
variable {b' : Signal P T}
variable {d : ℕ} {R ε : ℝ}

/-- The radius at which the inserted solution is controlled: half of `exitRadius (r/2) K`. -/
def landing (r K : ℝ) := exitRadius (r/2) K/2
/-- The bound `Δ` for the distance of the coefficients of the inserted solution from the principal
ones: `D₀` plus the cost `stretch (r/2) K M (d+1)` of the Newton correction times `E₀`. -/
def discrepancy (r R A K M δ : ℝ) (d : ℕ) :=
  strain r R A δ + stretch (r/2) K M (d+1) * load r R A δ

/-- The landing radius is positive when `0 < r` and `1 ≤ K`. -/
lemma landing_pos (h : 0<r) (o : 1≤K) : 0<landing r K :=
  half_pos (exitRadius_pos (half_pos h) o)

/-- The landing radius is at most `r/2` when `0 < r` and `1 ≤ K`. -/
lemma landing_le (h : 0<r) (o : 1≤K) : landing r K ≤ r/2 :=
  (half_le_self (exitRadius_pos (half_pos h) o).le).trans (exitRadius_le (half_pos h) o)

/-- The conclusion of the insertion theorem for a body `Y` on `P × ℝ`, given a `Flight` and a `Fit`:
`Y` with the trial temperature is an exact solution over the enlarged embedding, with energy and
coefficient bounds at the landing radius. -/
structure Arrival
    (a' : b'.Flight ι Γ ht θ X n S ρ r A R K d) (q : Fit r A R K d δ M ε)
    (Y : Body (P × ℝ) T) : Prop where
  /-- The pair `(b'.temp θ δ, Y)` is an exact solution for `tower ι n δ` with periods `nextPeriods
  Γ`. -/
  exactPath : Exact (tower ι n δ) (nextPeriods Γ) ht (b'.temp θ δ) Y
  /-- The new temperature is independent of time. -/
  frozen : Step ht (b'.temp θ δ) 0
  /-- The new body has some finite energy bound at the landing radius. -/
  energy : ∃ B, BodyEnergy (tower ι n δ) (landing r K) B Y
  /-- The new temperature has some finite energy bound at the landing radius. -/
  heat : ∃ B, Energy (tower ι n δ) (landing r K) B (b'.temp θ δ)
  /-- The five new material coefficients have multiplier bound `P₀ + Δ` at the landing radius. -/
  stored : Stored (tower ι n δ) (landing r K)
    (principal A + discrepancy r R A K M δ d) (b'.temp θ δ) Y
  /-- The new coefficients are within `Δ = discrepancy r R A K M δ d` of the principal ones at the
  landing radius. -/
  gap : b'.Gap ι n δ θ X (landing r K) (discrepancy r R A K M δ d) Y
  /-- The difference `Y - b'.path X δ` is an output of the Newton scheme started from the trial
  (`Dense.Output`), with its energy and geometric tail bounds. -/
  correction : (a'.dense q).Output (Y-b'.path X δ)

/-- Exact insertion (companion, "Making the frequency choice"). Given a `Flight` and a `Fit`, there
is a body `Y` on `P × ℝ` satisfying `Arrival`: with the trial temperature `θ + δ h₁` it is an exact
solution over `tower ι n δ`, it equals the trial trajectory plus a Newton correction, and its
coefficients are within `discrepancy` of the principal ones at radius `landing r K`. -/
theorem Flight.insert (a' : b'.Flight ι Γ ht θ X n S ρ r A R K d) (q : Fit r A R K d δ M ε) :
    ∃ Y, Arrival a' q Y := by
  have h := a'.dense q
  have o := h.base.one
  have l := landing_pos a'.pos o
  have e := landing_le a'.pos o
  obtain ⟨Z,b⟩ := h.endpoint
  have i : landing r K ≤ limitRadius (r/2) K :=
    (half_le_self (exitRadius_pos h.base.rad o).le).trans (exitRadius_lt h.base.rad o).le
  have z := (a'.gap q.pitch.ne').shrink l e
  have t := z.add (a'.nicePath δ) (a'.smoothTemp δ) b.der b.energy.nice
  refine ⟨b'.path X δ+Z,b.exactPath,a'.packet.stable a'.steady _,
    ⟨_,(h.energy.choose_spec.shrink l e).add (b.energy.shrink l i)⟩,
    ⟨_,h.heat.choose_spec.shrink l e⟩,t.stored ((a'.star δ).shrink l e),t,?_⟩
  rw [add_sub_cancel_left]
  exact b

end Signal

end
end BoussinesqWholePlane.Fiber
