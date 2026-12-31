/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Phase

/-!
# The phase approximation survives the Newton iteration

When a new angle is inserted, the exact coefficients of the trial solution are a leading symbol
plus `μ` times a remainder in the multiplier class (`Symbol.Near`, the companion's (13.7)). This
module shows that this representation, and membership of the normalized quantities in the new
energy class `p.next`, persist through every Newton step and through the limit of the iteration.
All statements are about families indexed by `k : ℕ` and hold eventually along the horizon filter
`m.along`. "Normalized" means multiplied by `p.amp k = (δ_k μ_k)⁻¹` (the hats of the companion).

The file has three layers. The namespace `Normalize` contains the pointwise algebra: how the
Newton updates `newFlux`, `newError`, `rhs` and the coefficients `frames`, `D (net ·)` behave under
scalar multiplication and under rescaling of the embedding `ι`. The namespace `Phase` adds closure
properties of the classes `Trio`, `Part`, `Curve`, `Coef`, `Flow` (products by the Leibniz rule,
flux, net force, restriction in time, and membership in `whole D` from quantitative bounds). The
namespace `Phase.Symbol` runs the induction on the Newton steps and passes to the limit.

## Main definitions

* `Normalize.mixed`, `Normalize.tr`: the quadratic flux and the trace with the derivative supplied
  as a separate argument, so that it can be rescaled independently.
* `Phase.Symbol.amp`, `Phase.Symbol.big`, `Phase.Symbol.bigV`: the normalization factor
  `(δ_k μ_k)⁻¹` and the normalized families.
* `Phase.Symbol.HopAlong`: one Newton step (`Hop`) performed eventually along the family.
* `Phase.Symbol.Process`, `Phase.Symbol.Process.Controlled`, `Phase.Symbol.Process.Produces`: a
  family of Newton iterations (`Dense`), the hypotheses under which it is controlled in the class,
  and the statement that a family is a limit of the iterations.

## Main results

* `Phase.Symbol.Valid.begin_wave`, `Phase.Symbol.Valid.begin_defect`: the trial with the inserted
  wave has coefficients of the form (13.7), and its normalized defects lie in the energy class.
* `Phase.Symbol.Valid.round`: one Newton step preserves membership of the normalized correction,
  flux and momentum error in the energy class.
* `Phase.Symbol.Process.Controlled.round`, `Phase.Symbol.Process.Controlled.tail`,
  `Phase.Symbol.Process.Controlled.limit`: every partial correction, and then the exact normalized
  correction, lies in the energy class.
* `Phase.Symbol.Process.Controlled.output`, `Phase.Symbol.Process.Controlled.increment`: the
  coefficients of the exact solution again have the form (13.7), and the increment divided by
  `δ_k` lies in the energy class.

This formalizes Section 13.5 of the companion ("The same approximation survives Newton
correction").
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

namespace Normalize
variable {μ d σ' : ℝ} {b' : Signal P T}

/-- The quadratic flux with the undifferentiated field and its derivative supplied separately:
for a vector triple `X` and a matrix triple `J` it is the triple of `(X₁ J₂₂, -(X₁ J₂₁))` with its
first two time derivatives by the Leibniz rule (`jetMul`). With `J = jetD ι X` it is
`jetFlux ι X`. -/
def mixed (X : Body P T) (J : Tensor P T) : Body P T :=
  rows (jetMul (parallel X) (on3 (fun M => M.2.2) J))
    (-(jetMul (parallel X) (on3 (fun M => M.2.1) J)))

/-- The quadratic flux triple of `X` is `mixed` applied to `X` and its own derivative triple:
`jetFlux ι X = mixed X (jetD ι X)` (definitional). -/
lemma jetFlux_eq (ι : Hom Plane P) (X : Body P T) :
    jetFlux ι X = mixed X (jetD ι X) := rfl

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The Leibniz product of scalar triples is homogeneous in the first factor:
`jetMul (s • a) b = s • jetMul a b` for real `s`. -/
lemma jet_mul (a b : Jet P T) (s : ℝ) :
    jetMul (s • a) b = s • jetMul a b := by
  apply Prod.ext
  · exact smul_mul_assoc _ _ _
  apply Prod.ext <;> simp only [jetMul,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,smul_add]

/-- The Leibniz product of scalar triples is homogeneous in the second factor:
`jetMul a (s • b) = s • jetMul a b` for real `s`. -/
lemma jet_mul_right (a b : Jet P T) (s : ℝ) :
    jetMul a (s • b) = s • jetMul a b := by
  rw [jetMul_comm,jet_mul,jetMul_comm]

/-- Assembling two scalar triples into a vector triple commutes with scalar multiplication:
`rows (s • a) (s • b) = s • rows a b`. -/
lemma row_scale (a b : Jet P T) (s : ℝ) :
    rows (s • a) (s • b) = s • rows a b := rfl

/-- The product of a scalar triple with a vector triple is homogeneous in the vector:
`jetBy a (s • X) = s • jetBy a X`. -/
lemma jet_by (a : Jet P T) (X : Body P T) (s : ℝ) :
    jetBy a (s • X) = s • jetBy a X := by
  change rows (jetMul a (s • parallel X)) (jetMul a (s • acrossRow X)) = _
  rw [jet_mul_right,jet_mul_right,row_scale]
  rfl

/-- `mixed` is homogeneous in the undifferentiated argument: `mixed (s • X) J = s • mixed X J`. -/
lemma mixed_scale (X : Body P T) (J : Tensor P T) (s : ℝ) :
    mixed (s • X) J = s • mixed X J := by
  unfold mixed
  rw [show parallel (s • X) = s • parallel X from rfl,jet_mul,jet_mul,←smul_neg,row_scale]

/-- `mixed` is homogeneous in the derivative argument: `mixed X (s • J) = s • mixed X J`. -/
lemma mixed_scale_right (X : Body P T) (J : Tensor P T) (s : ℝ) :
    mixed X (s • J) = s • mixed X J := by
  unfold mixed
  change rows (jetMul (parallel X) (s • on3 (fun M => M.2.2) J))
    (-(jetMul (parallel X) (s • on3 (fun M => M.2.1) J))) = _
  rw [jet_mul_right,jet_mul_right,←smul_neg,row_scale]

end

/-- Rescaling the embedding rescales the derivative triple: `jetD (d • ι) X = d • jetD ι X` for
every real `d`, with no regularity assumption on `X`. -/
lemma jetD_left (ι : Hom Plane P) (X : Body P T) (d : ℝ) :
    jetD (d • ι) X = d • jetD ι X :=
  Prod.ext (Split.D_scaled ..) (Prod.ext (Split.D_scaled ..) (Split.D_scaled ..))

/-- Rescaling the embedding rescales the quadratic flux triple:
`jetFlux (d • ι) X = d • jetFlux ι X`, since the flux contains exactly one derivative. -/
lemma flux_left (ι : Hom Plane P) (X : Body P T) (d : ℝ) :
    jetFlux (d • ι) X = d • jetFlux ι X := by
  rw [jetFlux_eq,jetFlux_eq,jetD_left,mixed_scale_right]

/-- If the vector triple `Z` is smooth (`Nice Z`) and `μ (δ σ') = 1`, then
`jetD ι Z = μ • jetD (δ • ι) (σ' • Z)`: a derivative of `Z` is `μ` times the derivative, along the
rescaled embedding `δ • ι`, of the normalized quantity `σ' • Z`. -/
lemma coefficient (ι : Hom Plane P) (k : Nice Z) (l : μ * (δ * σ') = 1) :
    jetD ι Z = μ • jetD (δ • ι) (σ' • Z) := by
  rw [jetD_left,jetD_scale _ _ k,smul_smul δ σ',smul_smul,l,one_smul]


/-- The trace `M₁₁ + M₂₂` of each of the three slots of a matrix triple. For `J = jetD ι U` it is
the divergence triple `jetDiv ι U`. -/
def tr (J : Tensor P T) : Jet P T := on3 (fun M => M.1.1+M.2.2) J

/-- The area-defect flux after a Newton step, multiplied by `s`, in terms of normalized
quantities: `s • newFlux ι U W Z = jetBy (tr (jetD ι U)) (s • W) - mixed (s • Z) (jetD ι Z)`, i.e.
`(div U) (s W) - 𝒥` with one factor of the quadratic flux of `Z` replaced by `s Z`. -/
lemma flux (ι : Hom Plane P) (U W Z : Body P T) (s : ℝ) :
    s • newFlux ι U W Z =
      jetBy (tr (jetD ι U)) (s • W) - mixed (s • Z) (jetD ι Z) := by
  rw [newFlux,smul_sub,jet_by,mixed_scale]
  rfl

/-- The momentum error after a Newton step, multiplied by `s`:
`s • newError ι Z = (D Z)ᵀ (s • Z_tt)`, where `Z_tt` is the third slot of `Z`. -/
lemma momentum (ι : Hom Plane P) (Z : Body P T) (s : ℝ) :
    s • newError ι Z = times (turn (D ι Z.1)) (s • Z.2.2) :=
  (times_scale _ _ _).symm

/-- The right side of the Newton step is linear in the defects:
`s • rhs ι θ X U E = -(s • E) - 𝓛 (s • U)`, where `𝓛 = linear (frames ι X) (D ι (net θ X))` is the
linearized momentum operator at the trial `X`. -/
lemma source (ι : Hom Plane P) (θ : Field P T) (X U : Body P T) (E : Vec P T) (s : ℝ) :
    s • rhs ι θ X U E =
      -(s • E) - linear (frames ι X) (D ι (net θ X)) (s • U) := by
  rw [rhs,smul_sub,smul_neg,linear_scale]

end Normalize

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

namespace Normalize
variable {μ d σ' : ℝ} {b' : Signal P T}

/-- Deformation gradient of the trial with an inserted wave. Let `δ ≠ 0`, `μ d = δ`, and let `X`
and the wave profile `b'.y` be smooth. Then the frame triple of `b'.path X δ = upB X + δ • b'.y`
along the new embedding `tower ι n δ` equals the leading symbol `b'.flowStar ι X n` plus `μ` times
the derivative triple of `b'.y` along the slow embedding `Split.slow ι d = d • still ι`. -/
lemma start_flow (h : δ≠0) (p : μ*d=δ) (q : Nice X) (l : Nice b'.y) :
    frames (tower ι n δ) (b'.path X δ) =
      b'.flowStar ι X n + μ • jetD (Split.slow ι d) b'.y := by
  rw [Signal.expand h _ _ q l,Split.slow,jetD_left,smul_smul,p]

/-- Force coefficient of the trial with an inserted wave. Let `δ ≠ 0`, `μ d = δ`, let `X`, `b'.y`
be smooth vector triples and `θ`, `b'.heat` smooth fields. Then the derivative along
`tower ι n δ` of the net force of `(b'.temp θ δ, b'.path X δ)` equals the leading symbol
`b'.netStar ι θ X n` plus `μ` times the derivative along `Split.slow ι d` of the net force
`net b'.heat b'.y` of the wave. -/
lemma start_net (h : δ≠0) (p : μ*d=δ) (q : Nice X) (l : Reg θ)
    (w : Nice b'.y) (g : Reg b'.heat) :
    D (tower ι n δ) (net (b'.temp θ δ) (b'.path X δ)) =
      b'.netStar ι θ X n + μ • D (Split.slow ι d) (net b'.heat b'.y) := by
  rw [Signal.expand_net h _ _ (q.net l) (w.net g),Split.slow,Split.D_scaled,smul_smul,p]

/-- Normalized area defect of an inserted wave. If `σ' δ² = d`, then `σ'` times `b'.defect ι δ`
equals `coil (Split.slow ι d) b'.flow - jetFlux (Split.slow ι d) b'.y`: the rotated slow gradient
of the stream triple `b'.flow` minus the quadratic flux of the profile `b'.y` in the slow
derivatives (the companion's `(∇_s χ)^⊥ - 𝒥_s(Y)`). -/
lemma start_defect (b' : Signal P T) (ι : Hom Plane P) (p : σ'*δ^2=d) :
    σ' • b'.defect ι δ =
      coil (Split.slow ι d) b'.flow - jetFlux (Split.slow ι d) b'.y := by
  rw [Signal.defect,smul_smul,p,Signal.drift,smul_sub,Split.slow,Split.coil_scaled,flux_left]

/-- Normalized momentum error of an inserted wave. If `σ' δ² = d`, then `σ'` times `b'.error ι δ`
equals `(D_s y)ᵀ H₁ - ∇_s π`, where `D_s`, `∇_s` are taken along `Split.slow ι d`, `y` is the first
slot of `b'.y`, `H₁ = net b'.heat b'.y` and `π = b'.press`. -/
lemma start_error (b' : Signal P T) (ι : Hom Plane P) (p : σ'*δ^2=d) :
    σ' • b'.error ι δ = times (turn (D (Split.slow ι d) b'.y.1))
      (net b'.heat b'.y) - grad (Split.slow ι d) b'.press := by
  rw [Signal.error,smul_smul,p,Signal.force,smul_sub,Split.slow,Split.D_scaled,
    turn_scale,scale_times,Split.grad_scaled]

/-- The representation of the frame triple persists under a correction. If
`frames ι X = J + μ • L`, `X` and `Z` are smooth and `μ (δ σ') = 1`, then
`frames ι (X + Z) = J + μ • (L + jetD (δ • ι) (σ' • Z))`: the remainder `L` changes by the
derivative, along `δ • ι`, of the normalized correction `σ' • Z`. -/
lemma frame_increment {J L : Tensor P T} (j : frames ι X = J+μ • L)
    (i : Nice X) (k : Nice Z) (l : μ * (δ * σ') = 1) :
    frames ι (X+Z) = J+μ • (L + jetD (δ • ι) (σ' • Z)) := by
  rw [frames_add _ i k,j,coefficient _ k l,smul_add,add_assoc]

/-- The representation of the force coefficient persists under a correction. If
`D ι (net θ X) = F + μ • G`, `X` and `Z` are smooth vector triples, `θ` is a smooth field and
`μ (δ σ') = 1`, then `D ι (net θ (X + Z)) = F + μ • (G + D (δ • ι) (σ' • Z_tt))`, where `Z_tt` is
the third slot of `Z`. -/
lemma net_increment (j : D ι (net θ X) = F+μ • G)
    (i : Nice X) (q : Reg θ) (k : Nice Z) (l : μ * (δ * σ') = 1) :
    D ι (net θ (X+Z)) = F+μ • (G+D (δ • ι) (σ' • Z.2.2)) := by
  have h : D ι Z.2.2 = μ • D (δ • ι) (σ' • Z.2.2) :=
    congrArg (fun J => J.2.2) (coefficient ι k l)
  rw [net_add,D_add _ (i.net q) k.c,j,h,smul_add,add_assoc]

end Normalize

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}
variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- Membership of a family of matrix fields in the multiplier class `Coef C` depends only on the
family eventually along `m.along`: if `Coef C F` and `F k = G k` eventually, then `Coef C G`. -/
lemma Coef.congr (l : Coef C F) (j : ∀ᶠ k in m.along, F k = G k) : Coef C G :=
  ⟨l.x.congr (j.mono fun _ e => congrArg Prod.fst e),
    l.y.congr (j.mono fun _ e => congrArg Prod.snd e)⟩

/-- Membership of a family of matrix triples in the multiplier class `Flow C` depends only on the
family eventually along `m.along`: if `Flow C J` and `J k = K k` eventually, then `Flow C K`. -/
lemma Flow.congr (l : Flow C J) (j : ∀ᶠ k in m.along, J k = K k) : Flow C K :=
  ⟨l.a.congr (j.mono fun _ e => congrArg Prod.fst e),
    l.b.congr (j.mono fun _ e => congrArg (fun v => v.2.1) e),
    l.c.congr (j.mono fun _ e => congrArg (fun v => v.2.2) e)⟩

/-- The class `Trio C η` of families of scalar triples is closed under negation. -/
lemma Trio.neg (l : Trio C η i) : Trio C η (-i) := ⟨l.a.neg,l.b.neg,l.c.neg⟩

/-- Leibniz product in the classes: if the scalar triples `i` lie in `Trio C η` and the triples
`j` in the multiplier class `Trio C false`, then the family `jetMul (i k) (j k)` (the product with
its first two time derivatives) lies in `Trio C η`. -/
lemma Trio.mul' (p : Trio C η i) (q : Trio C false j) :
    Trio C η (fun k => jetMul (i k) (j k)) :=
  ⟨p.a.mul' q.a,(p.b.mul' q.a).add (p.a.mul' q.b),
    ((p.c.mul' q.a).add (p.b.mul' q.b)).add ((p.b.mul' q.b).add (p.a.mul' q.c))⟩

/-- Two families of scalar triples in `Trio C η` assemble, as first and second components, into
a family of vector triples in `Curve C η`. -/
lemma Trio.rows (p : Trio C η i) (q : Trio C η j) :
    Curve C η (fun k => Fiber.rows (i k) (j k)) :=
  ⟨⟨p.a,q.a⟩,⟨p.b,q.b⟩,⟨p.c,q.c⟩⟩

/-- If the family of matrix triples `J` lies in the multiplier class `Flow C`, then its slotwise
trace `Normalize.tr (J k)` lies in the multiplier class `Trio C false`. -/
lemma Flow.trace (p : Flow C J) : Trio C false (fun k => Normalize.tr (J k)) :=
  ⟨p.a.x.x.add p.a.y.y,p.b.x.x.add p.b.y.y,p.c.x.x.add p.c.y.y⟩

/-- If the vector triples `X` lie in `Curve C η` and the matrix triples `J` in the multiplier
class `Flow C`, then the family `Normalize.mixed (X k) (J k)` lies in `Curve C η`. -/
lemma Curve.mixed (l : Curve C η X) (q : Flow C J) :
    Curve C η (fun k => Normalize.mixed (X k) (J k)) := by
  have t : Trio C η (fun k => parallel (X k)) := ⟨l.a.x,l.b.x,l.c.x⟩
  have g : Trio C false (fun k => on3 (fun M => M.2.2) (J k)) :=
    ⟨q.a.y.y,q.b.y.y,q.c.y.y⟩
  have h : Trio C false (fun k => on3 (fun M => M.2.1) (J k)) :=
    ⟨q.a.y.x,q.b.y.x,q.c.y.x⟩
  exact (t.mul' g).rows (t.mul' h).neg

/-- The quadratic flux preserves the class: if `X` lies in `Curve C η` and the embeddings `I k`
of the plane into `D.P k` have norms of rate at most zero (`Cost m 0`), then the family
`jetFlux (I k) (X k)` lies in `Curve C η`. -/
lemma Curve.flux (l : Curve C η X) (p : Cost m 0 (fun k => ‖I k‖)) :
    Curve C η (fun k => jetFlux (I k) (X k)) :=
  l.mixed (l.forget.diff p)

/-- If the vector triples `X` lie in `Curve C η` and the scalar fields `f` in `InSpace C η`, then
the net forces `net (f k) (X k) = X_tt - (0, f)` form a family in `Part C η`. -/
lemma Curve.net (l : Curve C η X) (h : InSpace C η f) :
    Part C η (fun k => Fiber.net (f k) (X k)) :=
  l.c.sub (t:=fun k => forcing (f k)) ⟨InSpace.zero ..,h⟩

/-- Restriction in time of vector triples. If `B` is a family of shorter time intervals
`[0, B.U k] ⊆ [0, D.T k]` and restriction maps the class `C` into `C'` (`Folds B C C'`), then
`Curve C η X` implies `Curve C' η` for the restricted family `cutB (B.le k) (X k)`. -/
lemma Curve.cut {B : Prefix D} {C' : Space B.deck} (l : Curve C η X) (h : Folds B C C') :
    Curve C' η (fun k => cutB (B.le k) (X k)) :=
  ⟨⟨h l.a.x,h l.a.y⟩,⟨h l.b.x,h l.b.y⟩,⟨h l.c.x,h l.c.y⟩⟩

/-- Restriction in time of matrix fields: if restriction to the shorter intervals of `B` maps `C`
into `C'` (`Folds B C C'`), then `Coef C F` implies `Coef C'` for the family
`cutM (B.le k) (F k)`. -/
lemma Coef.cut {B : Prefix D} {C' : Space B.deck} (l : Coef C F) (h : Folds B C C') :
    Coef C' (fun k => cutM (B.le k) (F k)) :=
  ⟨⟨h l.x.x,h l.x.y⟩,⟨h l.y.x,h l.y.y⟩⟩

/-- Restriction in time of matrix triples: if restriction to the shorter intervals of `B` maps
`C` into `C'` (`Folds B C C'`), then `Flow C J` implies `Flow C'` for the family
`cutT (B.le k) (J k)`. -/
lemma Flow.cut {B : Prefix D} {C' : Space B.deck} (l : Flow C J) (h : Folds B C C') :
    Flow C' (fun k => cutT (B.le k) (J k)) := ⟨l.a.cut h,l.b.cut h,l.c.cut h⟩

/-- Restriction in time of vector fields: if restriction to the shorter intervals of `B` maps `C`
into `C'` (`Folds B C C'`), then `Part C η x` implies `Part C' η` for the family
`cutV (B.le k) (x k)`. -/
lemma Part.cut {B : Prefix D} {C' : Space B.deck} (l : Part C η x) (h : Folds B C C') :
    Part C' η (fun k => cutV (B.le k) (x k)) := ⟨h l.x,h l.y⟩

/-- Quantitative bounds give membership in the largest class. Let the radii `r` be broad and the
sizes `u` have rate at most zero (`Cost m 0 u`). If eventually the matrix triple `J n` is
`D.Γ n`-periodic and all its entries have the multiplier bound `u n` at radius `r n`
(`TensorSup`), then `J` lies in `Flow (whole D)`, where `whole D` is the class of all families of
order zero. -/
lemma Flow.ofRegular (p : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, CyclicMat (D.Γ n) (J n) ∧
      TensorSup (D.ι n) (r n) (u n) (J n)) :
    Flow (whole D) J := by
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  all_goals apply Order.mult p k
  all_goals filter_upwards [h] with n y
  · exact ⟨y.1.a.x.x,y.2.a.x.x⟩
  · exact ⟨y.1.a.x.y,y.2.a.x.y⟩
  · exact ⟨y.1.a.y.x,y.2.a.y.x⟩
  · exact ⟨y.1.a.y.y,y.2.a.y.y⟩
  · exact ⟨y.1.b.x.x,y.2.b.x.x⟩
  · exact ⟨y.1.b.x.y,y.2.b.x.y⟩
  · exact ⟨y.1.b.y.x,y.2.b.y.x⟩
  · exact ⟨y.1.b.y.y,y.2.b.y.y⟩
  · exact ⟨y.1.c.x.x,y.2.c.x.x⟩
  · exact ⟨y.1.c.x.y,y.2.c.x.y⟩
  · exact ⟨y.1.c.y.x,y.2.c.y.x⟩
  · exact ⟨y.1.c.y.y,y.2.c.y.y⟩

/-- Let the radii `r` be broad and the sizes `u` have rate at most zero. If eventually the matrix
field `F n` is `D.Γ n`-periodic and its entries have the multiplier bound `u n` at radius `r n`
(`MatrixBound`), then `F` lies in `Coef (whole D)`. -/
lemma Coef.ofRegular (p : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, PeriodicMat (D.Γ n) (F n) ∧
      MatrixBound (D.ι n) (r n) (u n) (F n)) :
    Coef (whole D) F :=
  ⟨⟨Order.mult p k (h.mono fun _ y => ⟨y.1.x.x,y.2.x.x⟩),
    Order.mult p k (h.mono fun _ y => ⟨y.1.x.y,y.2.x.y⟩)⟩,
    ⟨Order.mult p k (h.mono fun _ y => ⟨y.1.y.x,y.2.y.x⟩),
    Order.mult p k (h.mono fun _ y => ⟨y.1.y.y,y.2.y.y⟩)⟩⟩

/-- Let the radii `r` be broad and the sizes `u` have rate at most zero. If eventually the vector
field `x n` is `D.Γ n`-periodic and its components have the multiplier bound `u n` at radius `r n`
(`Uniform`), then `x` lies in the multiplier class `Part (whole D) false`. -/
lemma Part.ofRegular (p : Broad m r) (k : Cost m 0 u)
    (h : ∀ᶠ n in m.along, Periods (D.Γ n) (x n) ∧ Uniform (D.ι n) (r n) (u n) (x n)) :
    Part (whole D) false x :=
  ⟨Order.mult p k (h.mono fun _ y => ⟨y.1.x,y.2.x⟩),
    Order.mult p k (h.mono fun _ y => ⟨y.1.y,y.2.y⟩)⟩

end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m}
namespace Symbol
variable {p : Symbol D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- The normalization factor `(δ_k μ_k)⁻¹` of the Newton quantities at index `k`: corrections,
fluxes and momentum errors are multiplied by it before they are compared with the energy class
`p.next`. These are the hats of Section 13.5 of the companion, which divide by `λ_* = μ ε` in the
companion's letters; the companion's `μ`, `ε` are `p.δ`, `p.μ` here. -/
def amp (p : Symbol D) (k : ℕ) := (p.δ k * p.μ k)⁻¹
/-- The family of vector triples `X` normalized by `p.amp`: `k ↦ (δ_k μ_k)⁻¹ • X k`. -/
def big (p : Symbol D) (X : p.deck.J2) : p.deck.J2 := fun k => p.amp k • X k
/-- The family of vector fields `E` normalized by `p.amp`: `k ↦ (δ_k μ_k)⁻¹ • E k`. -/
def bigV (p : Symbol D) (E : p.deck.F2) : p.deck.F2 := fun k => p.amp k • E k
/-- The frame triples `(1 + D X, D X_t, D X_tt)` of a family of displacement triples on the
pushed deck `p.deck`, with derivatives along the new embeddings `p.deck.ι k`. -/
def framesOf (p : Symbol D) (X : p.deck.J2) : p.deck.J4 :=
  fun k => frames (p.deck.ι k) (X k)
/-- The force coefficients `C = D (X_tt - (0, θ))` of a family of trials `(θ, X)` on the pushed
deck `p.deck`, with derivatives along the new embeddings `p.deck.ι k`. -/
def netOf (p : Symbol D) (θ : p.deck.Fn) (X : p.deck.J2) : p.deck.F4 :=
  fun k => Fiber.D (p.deck.ι k) (net (θ k) (X k))
/-- The derivative triples `(D X, D X_t, D X_tt)` of a family of vector triples on the pushed
deck `p.deck`, with derivatives along the new embeddings `p.deck.ι k`. -/
def derivative (p : Symbol D) (X : p.deck.J2) : p.deck.J4 :=
  fun k => jetD (p.deck.ι k) (X k)

namespace Valid
variable (h : p.Valid)
include h

/-- For a valid symbol, eventually along `m.along` the normalization satisfies
`μ_k (δ_k amp_k) = 1` and `amp_k δ_k² = d_k`. These are the scalar identities assumed in
`Normalize.coefficient` and in `Normalize.start_defect`; they follow from `δ_k ≠ 0` and
`μ_k d_k = δ_k`. -/
lemma scale_law : ∀ᶠ k in m.along, p.μ k * (p.δ k * p.amp k) = 1 ∧
    p.amp k * (p.δ k)^2 = p.d k := by
  filter_upwards [h.point] with k t
  have δ := t.2.1
  have y := t.2.2.1
  have μ : p.μ k ≠ 0 := left_ne_zero_of_mul (y.trans_ne δ)
  unfold amp
  constructor
  · field_simp
  field_simp
  linarith

/-- For a valid symbol `p`: if the normalized family `p.big X` lies in the energy class
`Curve p.next true` and eventually every `X k` is smooth, then the derivative triples
`p.derivative X` along the new embeddings lie in the multiplier class `Flow p.next`. -/
lemma derivative (l : Curve p.next true (p.big X)) (w : ∀ᶠ k in m.along, Nice (X k)) :
    Flow p.next (p.derivative X) := by
  apply ((l.forget.diff h.normal).scale h.cost).congr
  filter_upwards [h.scale_law,w] with k e n
  exact (Normalize.coefficient (p.deck.ι k) n e.1).symm

/-- The representation `Near` is stable under corrections in the class. Let `p` be valid, let
the coefficients `(p.framesOf X, p.netOf θ X)` satisfy `p.Near` (leading symbol plus `μ` times
multipliers of the class `p.next`), let the normalized correction `p.big Z` lie in
`Curve p.next true`, and let eventually `X k`, `Z k` be smooth triples and `θ k` a smooth field.
Then the coefficients of `X + Z` with the same `θ` satisfy `p.Near`. -/
lemma more (l : p.Near (p.framesOf X) (p.netOf θ X)) (v : Curve p.next true (p.big Z))
    (w : ∀ᶠ k in m.along, Nice (X k) ∧ Reg (θ k) ∧ Nice (Z k)) :
    p.Near (p.framesOf (X+Z)) (p.netOf θ (X+Z)) := by
  obtain ⟨L,G,f,g,t⟩ := l
  have u := v.forget.diff h.normal
  refine ⟨_,_,f.add u,g.add u.c,?_⟩
  filter_upwards [t,h.scale_law,w] with k d e i
  exact ⟨Normalize.frame_increment d.1 i.1 i.2.2 e.1,
    Normalize.net_increment d.2 i.1 i.2.1 i.2.2 e.1⟩

/-- The initial trial with the inserted wave has coefficients of the form (13.7). Let `p` be
valid and `B` a family of wave data on the deck `D` whose profiles `(B k).y` lie in
`Curve p.next true` and whose temperature profiles `(B k).heat` lie in `InSpace p.next true`.
Assume that eventually the old trial `A k` and old temperature `t k` are smooth and that the
symbols `(B k).flowStar` and `(B k).netStar` at `(A k, t k)` with covector `p.n k` equal
`p.leading k` and `p.stress k`. Then the frames and force coefficients of the new trial
`(B k).path (A k) (p.δ k)` with temperature `(B k).temp (t k) (p.δ k)` satisfy `p.Near`. -/
lemma begin_wave {B : ∀ k, Signal (D.P k) (D.T k)} {A : D.J2} {t : D.Fn}
    (b : Curve p.next true (fun k => (B k).y)) (v : InSpace p.next true (fun k => (B k).heat))
    (g : ∀ᶠ k in m.along, Nice (A k) ∧ Reg (t k) ∧
      (B k).flowStar (D.ι k) (A k) (p.n k) = p.leading k ∧
      (B k).netStar (D.ι k) (t k) (A k) (p.n k) = p.stress k) :
    p.Near (p.framesOf (fun k => (B k).path (A k) (p.δ k)))
      (p.netOf (fun k => (B k).temp (t k) (p.δ k)) (fun k => (B k).path (A k) (p.δ k))) := by
  refine ⟨_,_,b.forget.diff h.slow,(b.net v).forget.diff h.slow,?_⟩
  filter_upwards [h.point,b.order.reg,v.reg,g] with k q i j r
  exact ⟨(Normalize.start_flow q.2.1 q.2.2.1 r.1 i).trans
    (congrArg (· + _) r.2.2.1),(Normalize.start_net q.2.1 q.2.2.1 r.1 r.2.1 i j).trans
    (congrArg (· + _) r.2.2.2)⟩

/-- The normalized defects of the initial trial lie in the energy class. Let `p` be valid and
`B` a family of wave data whose profiles `y`, temperature profiles `heat`, stream triples `flow`
and pressures `press` all lie in the energy class of `p.next` (`Curve`, `InSpace`, `Trio`,
`InSpace` with flag `true`). Then the normalized area defects `p.big ((B k).defect (D.ι k) (p.δ k))`
lie in `Curve p.next true` and the normalized momentum errors
`p.bigV ((B k).error (D.ι k) (p.δ k))` lie in `Part p.next true`. -/
lemma begin_defect {B : ∀ k, Signal (D.P k) (D.T k)}
    (b : Curve p.next true (fun k => (B k).y)) (v : InSpace p.next true (fun k => (B k).heat))
    (w : Trio p.next true (fun k => (B k).flow)) (q : InSpace p.next true (fun k => (B k).press)) :
    Curve p.next true (p.big (fun k => (B k).defect (D.ι k) (p.δ k))) ∧
    Part p.next true (p.bigV (fun k => (B k).error (D.ι k) (p.δ k))) := by
  refine ⟨((w.coil h.slow).sub (b.flux h.slow)).congr ?_,
    (((b.a.forget.diff h.slow).turn.times (b.net v)).sub (q.grad h.slow)).congr ?_⟩
  · exact h.scale_law.mono fun k e => (Normalize.start_defect (B k) (D.ι k) e.2).symm
  exact h.scale_law.mono fun k e => (Normalize.start_error (B k) (D.ι k) e.2).symm

end Valid
end Symbol
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m}
namespace Symbol
variable {p : Symbol D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- One Newton step performed along the family: eventually along `m.along`, the step `Hop` on
the pushed deck takes the trial `X k` with temperature `θ k`, flux `U k` and momentum error `E k`
to the displacement increment `Z k` and the new defects `U' k`, `E' k`. -/
def HopAlong (p : Symbol D) (θ : p.deck.Fn) (X U : p.deck.J2) (E : p.deck.F2)
    (Z U' : p.deck.J2) (E' : p.deck.F2) :=
  ∀ᶠ k in m.along, Hop (p.deck.ι k) (D.ht k) (θ k) (X k) (U k) (E k) (Z k) (U' k) (E' k)

variable {U' : p.deck.J2} {E' : p.deck.F2}

/-- The intermediate objects of a family of Newton steps can be chosen as families. If
`p.HopAlong θ X U E Z U' E'`, then there are families `W`, `V` of vector triples such that `V`
solves the projected Jacobi problem with coefficients `(p.framesOf X, p.netOf θ X)` and right
side `rhs` with finite energy (`Projects`), and eventually `W = U + V`, `Z = F W` (`actOn`),
`U' = newFlux U W Z` and `E' = newError Z`. -/
lemma HopAlong.choose (l : p.HopAlong θ X U E Z U' E') :
    ∃ W V : p.deck.J2, Projects p.deck (p.framesOf X) (p.netOf θ X)
      (fun k => rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)) V ∧
      ∀ᶠ k in m.along, W k=U k+V k ∧ Z k=actOn (p.framesOf X k) (W k) ∧
        U' k=newFlux (p.deck.ι k) (U k) (W k) (Z k) ∧ E' k=newError (p.deck.ι k) (Z k) := by
  let test (k : ℕ) (w : Duo (Body (p.deck.P k) (p.deck.T k))) :=
    (Resolves (p.deck.ι k) (D.ht k) (p.framesOf X k) (p.netOf θ X k)
      (rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)) w.2 ∧ FiniteBody (p.deck.ι k) w.2) ∧
    (w.1=U k+w.2 ∧ Z k=actOn (p.framesOf X k) w.1 ∧
      U' k=newFlux (p.deck.ι k) (U k) w.1 (Z k) ∧ E' k=newError (p.deck.ι k) (Z k))
  have h : ∀ᶠ k in m.along, ∃ w, test k w := by
    filter_upwards [l] with k q
    obtain ⟨w,⟨v,t,i,j⟩,y⟩ := q
    exact ⟨(w,v),⟨i,j⟩,t,y⟩
  obtain ⟨w,t⟩ := select (p:=test) h
  exact ⟨fun k => (w k).1,fun k => (w k).2,t.mono fun _ e => e.1,t.mono fun _ e => e.2⟩

/-- One Newton step preserves the energy class. Let `p` be valid, let the coefficients
`(p.framesOf X, p.netOf θ X)` of the trial satisfy `p.Near` and be `Invertible` (bounds for the
ordinary projected inverse), let `p.HopAlong θ X U E Z U' E'`, let the normalized defects
`p.big U`, `p.bigV E` lie in `Curve p.next true`, `Part p.next true`, and let eventually `U k` and
`Z k` be smooth. Then the normalized increment `p.big Z` and new flux `p.big U'` lie in
`Curve p.next true` and the normalized new momentum error `p.bigV E'` lies in `Part p.next true`.
This is the induction step of Section 13.5 of the companion. -/
lemma Valid.round (h : p.Valid) (n : p.Near (p.framesOf X) (p.netOf θ X))
    (k : Invertible p.deck (p.framesOf X) (p.netOf θ X))
    (s : p.HopAlong θ X U E Z U' E')
    (l : Curve p.next true (p.big U)) (j : Part p.next true (p.bigV E))
    (g : ∀ᶠ k in m.along, Nice (U k) ∧ Nice (Z k)) :
    Curve p.next true (p.big Z) ∧ Curve p.next true (p.big U') ∧ Part p.next true (p.bigV E') := by
  obtain ⟨W,V,q,t⟩ := s.choose
  obtain ⟨a,b⟩ := n.regular h
  have y := (h.preserves n k).carry
    (j.neg.sub (a.linear b l) |>.congr (t:=p.bigV
      (fun k => rhs (p.deck.ι k) (θ k) (X k) (U k) (E k)))
      (Eventually.of_forall fun _ => (Normalize.source ..).symm)) (q.scale p.amp)
  have w : Curve p.next true (p.big W) := by
    apply (l.add y).congr
    filter_upwards [t] with i e
    exact (smul_add (p.amp i) (U i) (V i)).symm.trans (congrArg (p.amp i • ·) e.1.symm)
  have z : Curve p.next true (p.big Z) := by
    apply (a.act w).congr
    filter_upwards [t] with i e
    exact (act_scale (p.framesOf X i) (W i) (p.amp i)).trans
      (congrArg (p.amp i • ·) e.2.1.symm)
  have r := h.derivative l (g.mono fun _ e => e.1)
  have d := h.derivative z (g.mono fun _ e => e.2)
  refine ⟨z,((w.jetBy r.trace).sub (z.mixed d)).congr ?_,(d.a.turn.times z.c).congr ?_⟩
  · filter_upwards [t] with i e
    exact (Normalize.flux (p.deck.ι i) (U i) (W i) (Z i) (p.amp i)).symm.trans
      (congrArg (p.amp i • ·) e.2.2.1.symm)
  filter_upwards [t] with i e
  exact (Normalize.momentum (p.deck.ι i) (Z i) (p.amp i)).symm.trans
    (congrArg (p.amp i • ·) e.2.2.2.symm)

end Symbol
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m}
namespace Symbol
variable {p : Symbol D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- A family of Newton iterations on the pushed deck `p.deck`, one for each index `k`: initial
trials with their defects, together with the parameters of `Dense`, all of which may depend on
`k`. Rate conditions on the parameters (for instance that the radii of the terminal estimates are
broad) are not part of this structure; they are collected in `Process.Controlled`. The two fields
with Greek names are: `θ`, the temperature fields of the trials (the same at every Newton step),
and `ε`, the prescribed contraction rates of the iterations (the argument `δ` of `Dense`, with
`0 < ε k ≤ 1/2`). -/
structure Process (p : Symbol D) where
  /-- The temperature fields of the trials, the same at every Newton step. -/
  θ : p.deck.Fn
  /-- The initial trial displacement triples `(X, X_t, X_tt)`. -/
  X : p.deck.J2
  /-- The area-defect fluxes of the initial trials. -/
  U : p.deck.J2
  /-- The momentum errors of the initial trials. -/
  E : p.deck.F2
  /-- The radii at which the initial bounds hold. -/
  r : ℕ → ℝ
  /-- The constants of the base bounds on time and coefficients. -/
  K : ℕ → ℝ
  /-- Bounds on the norms of the embeddings `p.deck.ι k` of the plane. -/
  M : ℕ → ℝ
  /-- The energy sizes of the initial defects `U k`, `E k`. -/
  e : ℕ → ℝ
  /-- The prescribed contraction rates of the iterations, with `0 < ε k ≤ 1/2`. -/
  ε : ℕ → ℝ
  /-- For every `k` the data satisfy the hypotheses `Dense` of the Newton iteration on the `k`-th
  space of the pushed deck, with periods `p.deck.Γ k` and mesh exponent `p.deck.d k`. -/
  dense : ∀ k, Dense (p.deck.ι k) (p.deck.Γ k) (D.ht k)
    (r k) (K k) (M k) (e k) (ε k) (p.deck.d k) (θ k) (X k) (U k) (E k)

namespace Process
variable (d : Process p)

/-- The radius `limitRadius (d.r k) (d.K k)` at which the limit of the `k`-th Newton iteration and
its distance to the partial corrections are bounded in energy. -/
abbrev finalRadius (k : ℕ) := limitRadius (d.r k) (d.K k)
/-- The family of cumulative corrections after `j` Newton steps: `k ↦ ((d.dense k).rounds j).z`.
It vanishes for `j = 0`. -/
def z (j : ℕ) : p.deck.J2 := fun k => ((d.dense k).rounds j).z
/-- The family of area-defect fluxes after `j` Newton steps, i.e. of the trials
`d.X k + d.z j k`. -/
def flux (j : ℕ) : p.deck.J2 := fun k => ((d.dense k).rounds j).u
/-- The family of momentum errors after `j` Newton steps, i.e. of the trials
`d.X k + d.z j k`. -/
def error (j : ℕ) : p.deck.F2 := fun k => ((d.dense k).rounds j).err

/-- The hypotheses under which the family of Newton iterations `d` stays in the energy class of
the symbol `p`: validity of `p`, the representation (13.7) and class membership of the normalized
defects for the initial trials, and rate conditions on the radii, the constants and the
contraction rates. -/
structure Controlled : Prop where
  /-- The symbol `p` is valid. -/
  good : p.Valid
  /-- The coefficients of the initial trials are the leading symbol plus `μ` times multipliers of
  the class `p.next` (`Near`). -/
  init : p.Near (p.framesOf d.X) (p.netOf d.θ d.X)
  /-- The normalized initial fluxes `p.big d.U` lie in the energy class. -/
  flux : Curve p.next true (p.big d.U)
  /-- The normalized initial momentum errors `p.bigV d.E` lie in the energy class. -/
  error : Part p.next true (p.bigV d.E)
  /-- The radii `d.finalRadius` of the terminal estimates are broad. -/
  radii : Broad m d.finalRadius
  /-- The constants `d.K` have rate at most zero. -/
  cost : Cost m 0 d.K
  /-- The normalized terminal energy bounds `|amp_k| · 2 (zCost (K_k) · e_k)` have some finite
  rate `b`. -/
  bounded : ∃ b, Cost m b (fun k => |p.amp k| * (2*(zCost (d.K k)*d.e k)))
  /-- The contraction rates `d.ε` have a strictly negative rate. -/
  contracts : ∃ a, a<0 ∧ Cost m a d.ε

/-- For every `k`, the initial trial `d.X k` is a smooth triple and the temperature `d.θ k` is a
smooth field; both follow from the energy bounds in `Dense`. -/
lemma reg (k : ℕ) : Nice (d.X k) ∧ Reg (d.θ k) :=
  ⟨(d.dense k).energy.choose_spec.nice,(d.dense k).heat.choose_spec.smooth⟩

/-- For all `j` and `k`, the cumulative correction `d.z j k` is a smooth vector triple. -/
lemma reg_z (j k : ℕ) : Nice (d.z j k) :=
  ((d.dense k).rounds j).gain.energy.nice

/-- For all `j` and `k`, the cumulative correction `d.z j k` is invariant under translation by the
periods `p.deck.Γ k`. -/
lemma cyclic_z (j k : ℕ) : Cyclic (p.deck.Γ k) (d.z j k) := by
  have t := ((d.dense k).rounds j).trial.repeatX.sub (d.dense k).trial.repeatX
  change Cyclic _ (d.X k + d.z j k - d.X k) at t
  rwa [show d.X k + d.z j k - d.X k = d.z j k by abel] at t

/-- If the radii `d.finalRadius` are broad and the constants `d.K` have rate at most zero, then
for every `j` the coefficients `(p.framesOf (d.X + d.z j), p.netOf d.θ (d.X + d.z j))` of the
trial after `j` Newton steps are `Invertible`: they are periodic and satisfy the bounds of the
ordinary projected inverse at radius `d.finalRadius k` with constant `d.K k`. -/
lemma stable (j : ℕ) (w : Broad m d.finalRadius) (l : Cost m 0 d.K) :
    Invertible p.deck (p.framesOf (d.X+d.z j)) (p.netOf d.θ (d.X+d.z j)) := by
  refine ⟨_,_,w,l,Eventually.of_forall fun k => ?_⟩
  let a := d.dense k
  let b := a.rounds j
  have i := a.prepared b
  exact ⟨b.trial.repeatX.frames _,(b.trial.repeatX.net b.trial.repeatT).D _,
    _,i.shrink (limitRadius_pos a.base.rad a.base.one) (a.at_limit j)⟩

/-- For every `j`, the state after `j + 1` Newton steps is obtained from the state after `j`
steps by one Newton step along the family (`HopAlong`): the trial is `d.X + d.z j` with
temperature `d.θ`, the increment is `d.z (j+1) - d.z j`, and the defects go from
`(d.flux j, d.error j)` to `(d.flux (j+1), d.error (j+1))`. No hypothesis beyond `Dense` is
used. -/
lemma hop (j : ℕ) : p.HopAlong d.θ (d.X+d.z j) (d.flux j) (d.error j)
    (d.z (j+1)-d.z j) (d.flux (j+1)) (d.error (j+1)) :=
  Eventually.of_forall fun k => (d.dense k).rounds_hop j

/-- For all `j` and `k`, the flux `d.flux j k` and the increment `d.z (j+1) k - d.z j k` are
smooth vector triples. -/
lemma safe (j k : ℕ) : Nice (d.flux j k) ∧ Nice ((d.z (j+1)-d.z j) k) :=
  ⟨((d.dense k).rounds j).errors.flux.nice,((d.dense k).rounds_step j).nice⟩

/-- Normalization by `p.amp` commutes with subtraction: `p.big (X - Y) = p.big X - p.big Y`. -/
lemma big_sub (p : Symbol D) (X Y : p.deck.J2) : p.big (X-Y) = p.big X - p.big Y :=
  funext fun _ => smul_sub _ _ _

variable {d}

/-- Every finite stage of a controlled family of Newton iterations lies in the energy class: for
each `j`, the normalized cumulative corrections `p.big (d.z j)` and fluxes `p.big (d.flux j)` lie
in `Curve p.next true` and the normalized momentum errors `p.bigV (d.error j)` lie in
`Part p.next true`. Proved by induction on `j` from `Valid.more` and `Valid.round`. -/
lemma Controlled.round (h : d.Controlled) (j : ℕ) :
    Curve p.next true (p.big (d.z j)) ∧ Curve p.next true (p.big (d.flux j)) ∧
      Part p.next true (p.bigV (d.error j)) := by
  induction j with
  | zero =>
    have y : p.big (d.z 0) = 0 := funext fun k => smul_zero (p.amp k)
    exact ⟨y.symm ▸ Curve.zero _ _,h.flux,h.error⟩
  | succ j ih =>
    have q := h.good.more h.init ih.1 (Eventually.of_forall fun k =>
      ⟨(d.reg k).1,(d.reg k).2,d.reg_z j k⟩)
    obtain ⟨a,b,c⟩ := h.good.round q (d.stable j h.radii h.cost) (d.hop j)
      ih.2.1 ih.2.2 (Eventually.of_forall (d.safe j))
    rw [big_sub] at a
    have t := a.add ih.1
    rw [sub_add_cancel] at t
    exact ⟨t,b,c⟩

end Process
end Symbol
end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Phase
open Scales
variable {m : Horizon ℕ} {a b c : ℝ} {r s u v w : ℕ → ℝ}

variable {D : Deck m}
namespace Symbol
variable {p : Symbol D} {θ : p.deck.Fn} {X U V W Y Z : p.deck.J2} {E : p.deck.F2}
  {J L : p.deck.J4} {F G : p.deck.F4}

namespace Process
variable {d : Process p}

/-- The family `Z` is a limit of the Newton iterations of `d`: for every `k`, `Z k` satisfies
`Dense.Output`, so `d.X k + Z k` is an exact solution and `Z k - d.z j k` is bounded in energy by
`2 (zCost (K_k) · e_k) ε_k^j` at radius `d.finalRadius k`. -/
def Produces (d : Process p) (Z : p.deck.J2) := ∀ k, (d.dense k).Output (Z k)

/-- The normalized partial corrections approximate the normalized limit to every order. If `d`
is controlled and `Z` is a limit of the iterations, then for every real `a` there is a number of
steps `j` such that `p.big Z - p.big (d.z j)` has energy order `a` (`OB p.deck true a`). The
prefactor has a finite rate and the contraction rate is strictly negative, so `j` large
suffices. -/
lemma Controlled.tail (h : d.Controlled) (q : d.Produces Z) (a : ℝ) :
    ∃ j : ℕ, OB p.deck true a (p.big Z-p.big (d.z j)) := by
  obtain ⟨b,w⟩ := h.bounded
  obtain ⟨c,y,z⟩ := h.contracts
  obtain ⟨j,l⟩ := exists_nat_gt ((b-a)/(-c))
  rw [div_lt_iff₀ (neg_pos.mpr y)] at l
  have v := (w.times (z.pow j)).weaken (by linarith : b+(j:ℝ)*c ≤ a)
  refine ⟨j,?_⟩
  rw [← big_sub]
  apply OB.energy h.radii v
  apply Eventually.of_forall
  intro k
  have e := (q k).tail j
  have t := (q k).cyclic.sub (d.cyclic_z j k)
  refine ⟨t.scale _,?_⟩
  rw [mul_assoc]
  exact e.scale _

/-- The exact normalized correction lies in the energy class: if `d` is controlled and `Z` is a
limit of the Newton iterations, then `p.big Z` lies in `Curve p.next true`. It follows from
`Controlled.round`, `Controlled.tail` and closure of the class under approximation to every
order. -/
theorem Controlled.limit (h : d.Controlled) (q : d.Produces Z) :
    Curve p.next true (p.big Z) := by
  apply Curve.closed
  intro a
  obtain ⟨j,k⟩ := h.tail q a
  exact ⟨_,(h.round j).1,k⟩

/-- If `d` is controlled and `Z` is a limit of the Newton iterations, then the coefficients
`(p.framesOf (d.X + Z), p.netOf d.θ (d.X + Z))` of the exact solutions `d.X + Z` satisfy `p.Near`:
they are the leading symbol plus `μ` times multipliers of the class `p.next`. -/
theorem Controlled.endpoint (h : d.Controlled) (q : d.Produces Z) :
    p.Near (p.framesOf (d.X+Z)) (p.netOf d.θ (d.X+Z)) :=
  h.good.more h.init (h.limit q) (Eventually.of_forall fun k =>
    ⟨(d.reg k).1,(d.reg k).2,(q k).energy.nice⟩)

/-- `Controlled.endpoint` stated for the solution: if `d` is controlled and `Y - d.X` is a limit of
the Newton iterations, then the coefficients `(p.framesOf Y, p.netOf d.θ Y)` satisfy `p.Near`. -/
theorem Controlled.output (h : d.Controlled) (q : d.Produces (Y-d.X)) :
    p.Near (p.framesOf Y) (p.netOf d.θ Y) := by
  have e := h.endpoint q
  rwa [show d.X+(Y-d.X)=Y by abel] at e

/-- If `d` is controlled and `Y - d.X` is a limit of the Newton iterations, then the increments
divided by the wavelength parameter, `k ↦ (p.δ k)⁻¹ • (Y k - d.X k)`, lie in the energy class
`Curve p.next true` (with two time derivatives). -/
theorem Controlled.increment (h : d.Controlled) (q : d.Produces (Y-d.X)) :
    Curve p.next true (fun k => (p.δ k)⁻¹ • (Y k-d.X k)) := by
  apply ((h.limit q).scale h.good.cost).congr
  filter_upwards [h.good.point] with k t
  have v : p.μ k ≠ 0 := left_ne_zero_of_mul (t.2.2.1.trans_ne t.2.1)
  change p.μ k • (p.amp k • (Y k-d.X k)) = _
  rw [smul_smul,amp,mul_inv,←mul_assoc,mul_right_comm,mul_inv_cancel₀ v,one_mul]

end Process
end Symbol
end Phase

end
end BoussinesqWholePlane.Fiber
