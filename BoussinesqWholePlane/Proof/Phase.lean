/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.SplitJacobi

/-!
# Phase classes and the split projected Jacobi inverse at a new angle

When a new angle is inserted, the coefficients of the projected Jacobi equation acquire a leading
oscillatory part: `F_* = F + z Y ⊗ n` and `C_* = C + z y ⊗ n` (`Symbol.leading`, `Symbol.stress`).
This module shows that the exact projected inverse for all coefficients within a small ratio `μ`
of these leading ones preserves the approximation class `raised C S φ` at the next angle
(`Symbol.Valid.preserves`). A force "old + local" is split into the old projected equation for
the angular mean and a scalar side equation for the oscillation; the resulting displacement is
corrected to be exactly solenoidal, and what remains is `μ` times a member of the new class, so the
step can be iterated (`Splits.regular` in `SplitJacobi`).

## Conventions

All objects are families indexed by the stage `k : ℕ`; "eventually" means along the filter
`m.along` of the horizon `m`. A deck `D : Deck m` supplies parameter spaces `D.P k`, times `D.T k`,
embeddings `D.ι k` of the physical plane and period sets `D.Γ k`. A real sequence `u` has "rate at
most zero" when `Cost m 0 u` holds (growth below every positive rate at level 19). For a class
`C : Space D`, `InSpace C false` is its multiplier version and `InSpace C true` its energy
version, written "version `η`" below. `Part`, `Coef`, `Trio`, `Curve`, `Flow` impose membership
on every component of a vector, a matrix (multiplier version), a scalar triple, a vector triple
and a matrix triple (multiplier version). A triple has slots for a quantity and its first and
second time derivatives, written `(X, X', X'')`. `Local S` is the class of local terms for the
support and time weight `S : Cover D`; `L2`, `LJ`, `LB` are its componentwise versions for
vectors, scalar triples and vector triples.

## Main definitions

* `Modes`: solvability hypothesis for the scalar side equation with a fixed time weight.
* `Accepts`: the old class contains all local terms of a cover.
* `Symbol`, `Symbol.Valid`: the data of one insertion and the hypotheses on them.
* `Symbol.load`, `Symbol.baseForce`, `Symbol.transverse`, `Symbol.pressure`, `Symbol.solution`,
  `Symbol.residual`: the load `l`, the old force `g_o`, the scalar `b₁`, the potential `π₁`, the
  corrected displacement `U` and the normalized residual `E` of the companion.
* `Symbol.Near`: the actual coefficients differ from the leading ones by `μ` times multipliers.

## Main results

* Closure rules for the classes under the algebraic and differential operations of the Jacobi
  operator (`Flow.linear`, `LB.linear`, `InSpace.grad`, ...).
* `Modes.solve`, `Symbol.Valid.solve_side`: the side equation has a local solution.
* `Symbol.Valid.decompose`, `Symbol.Valid.splits`: one exact step of the split.
* `Symbol.Valid.preserves`: the inverse preserves the class at the next angle.

Companion: part "The new angle in the Jacobi equation", sections "The two equations that can be
solved separately", "Correcting the divergence exactly" and "An inverse for the entire
approximation class" (pages 58, 60, 61), and "Closure, time restrictions and nested supports"
(page 56) for `Accepts`.
-/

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

/-- If the real sequence `u` has rate at most zero (`Cost m 0 u`), then the constant fields with
value `u k` belong to the multiplier version of every class `C`. -/
lemma InSpace.lit (C : Space D) (p : Cost m 0 u) :
    InSpace C false (fun k => Fiber.lit (u k)) := by
  apply ((InSpace.one C).scale p).congr
  exact Eventually.of_forall fun k => Algebra.algebraMap_eq_smul_one (u k) |>.symm

/-- If the covectors `n k ∈ ℝ²` have norms of rate at most zero, then the constant vector fields
`face (n k)` with value `n k` belong to the multiplier version of every class `C`. -/
lemma Part.face (C : Space D) (p : Cost m 0 (fun k => ‖n k‖)) :
    Part C false (fun k => Fiber.face (n k)) :=
  ⟨InSpace.lit C (p.upto (Eventually.of_forall fun _ =>
    (abs_fst _).trans (le_abs_self _))),InSpace.lit C (p.upto (Eventually.of_forall fun _ =>
    (abs_snd _).trans (le_abs_self _)))⟩

/-- The quarter turn `perp (x₁, x₂) = (-x₂, x₁)` of a vector family in version `η` of the class `C`
is in the same version. -/
lemma Part.perp (l : Part C η x) : Part C η (fun k => Fiber.perp (x k)) :=
  ⟨l.y.neg,l.x⟩
/-- The dot product `x · t` of a vector family `x` in the multiplier version of `C` with a vector
family `t` in version `η` is a scalar family in version `η`. -/
lemma Part.pair (l : Part C false x) (k : Part C η t) :
    InSpace C η (fun i => Fiber.pair (x i) (t i)) := (l.x.mul k.x).add (l.y.mul k.y)
/-- The product `f x = (f x₁, f x₂)` of a scalar family `f` in the multiplier version of `C` with a
vector family `x` in version `η` is in version `η`. -/
lemma Part.by (l : Part C η x) (k : InSpace C false f) :
    Part C η (fun i => byScalar (f i) (x i)) := ⟨k.mul l.x,k.mul l.y⟩
/-- The product `f x = (f x₁, f x₂)` of a scalar family `f` in version `η` of `C` with a vector
family `x` in the multiplier version is in version `η`. -/
lemma Part.by' (l : Part C false x) (k : InSpace C η f) :
    Part C η (fun i => byScalar (f i) (x i)) := ⟨k.mul' l.x,k.mul' l.y⟩
/-- The transpose of a matrix family in the multiplier version of `C` is in the multiplier
version. -/
lemma Coef.turn (l : Coef C F) : Coef C (fun k => Fiber.turn (F k)) :=
  ⟨⟨l.x.x,l.y.x⟩,⟨l.x.y,l.y.y⟩⟩
/-- A matrix family `F` in the multiplier version of `C` applied to a vector family `x` in version
`η` gives a vector family `F x` in version `η`. -/
lemma Coef.times (l : Coef C F) (h : Part C η x) :
    Part C η (fun i => Fiber.times (F i) (x i)) := ⟨l.x.pair h,l.y.pair h⟩
/-- The sum of two matrix families in the multiplier version of `C` is in the multiplier
version. -/
lemma Coef.add (l : Coef C F) (h : Coef C G) : Coef C (F+G) :=
  ⟨l.x.add h.x,l.y.add h.y⟩
/-- The difference of two matrix families in the multiplier version of `C` is in the multiplier
version. -/
lemma Coef.sub (l : Coef C F) (h : Coef C G) : Coef C (F-G) :=
  ⟨l.x.sub h.x,l.y.sub h.y⟩
/-- Multiplying a matrix family in the multiplier version of `C` by a real sequence `u` of rate at
most zero (`Cost m 0 u`) keeps it in the multiplier version. -/
lemma Coef.scale (l : Coef C F) (k : Cost m 0 u) : Coef C (fun n => u n • F n) :=
  ⟨l.x.scale k,l.y.scale k⟩
/-- Eventually all four entries of a matrix family in the multiplier version of `C` are `C^∞`
functions of the parameter. -/
lemma Coef.reg (l : Coef C F) : ∀ᶠ n in m.along, RegularMat (F n) :=
  (l.x.order.reg.and l.y.order.reg).mono fun _ e => ⟨e.1,e.2⟩
/-- The outer product `x ⊗ t`, with entries `xᵢ tⱼ`, of two vector families in the multiplier
version of `C` is a matrix family in the multiplier version. -/
lemma Part.outer (l : Part C false x) (h : Part C false t) :
    Coef C (fun i => Fiber.outer (x i) (t i)) := ⟨h.by l.x,h.by l.y⟩

/-- The sum of two matrix triples in the multiplier version of `C` is in the multiplier version. -/
lemma Flow.add (l : Flow C J) (k : Flow C K) : Flow C (J+K) :=
  ⟨l.a.add k.a,l.b.add k.b,l.c.add k.c⟩
/-- Multiplying a matrix triple in the multiplier version of `C` by a real sequence `u` of rate at
most zero (`Cost m 0 u`) keeps it in the multiplier version. -/
lemma Flow.scale (l : Flow C J) (k : Cost m 0 u) :
    Flow C (fun n => u n • J n) := ⟨l.a.scale k,l.b.scale k,l.c.scale k⟩
/-- Eventually all entries of the three slots of a matrix triple in the multiplier version of `C`
are `C^∞` functions of the parameter. -/
lemma Flow.reg (l : Flow C J) : ∀ᶠ n in m.along, Three RegularMat (J n) :=
  (l.a.reg.and (l.b.reg.and l.c.reg)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩
/-- A matrix triple `J` in the multiplier version of `C` applied by the Leibniz rule (`actOn`) to
a vector triple `X` in version `η` gives the vector triple `(J X, (J X)', (J X)'')` in version
`η`. -/
lemma Flow.act (p : Flow C J) (l : Curve C η X) :
    Curve C η (fun k => actOn (J k) (X k)) :=
  ⟨p.a.times l.a,(p.b.times l.a).add (p.a.times l.b),
    ((p.c.times l.a).add (p.b.times l.b)).add ((p.b.times l.b).add (p.a.times l.c))⟩
/-- For matrix triples `J`, `K` and a matrix family `M` in the multiplier version of `C` and a
vector triple `X` in version `η`, the vector family
`Split.crossTerm J K M X = J₀ᵀ (K X)'' - Mᵀ (K X)` is in version `η`. Here `J₀` is the first slot
of `J`, and `K X`, `(K X)''` are the first and third slots of `actOn K X`. -/
lemma Flow.cross (p : Flow C J) (q : Flow C K) (h : Coef C M) (l : Curve C η X) :
    Part C η (fun k => Split.crossTerm (J k) (K k) (M k) (X k)) :=
  (p.a.turn.times (q.act l).c).sub (h.turn.times (q.act l).a)
/-- The linearized momentum operator before projection, `linear J M X = J₀ᵀ (J X)'' - Mᵀ (J X)`,
maps a vector triple `X` in version `η` of `C` to a vector family in version `η`, when the matrix
triple `J` and the matrix family `M` are in the multiplier version. -/
lemma Flow.linear (p : Flow C J) (h : Coef C M) (l : Curve C η X) :
    Part C η (fun k => Fiber.linear (J k) (M k) (X k)) := p.cross p h l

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

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}
variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- The slotwise dot products `(x · X, x · X', x · X'')` of a vector family `x` in the multiplier
version of `C` with a vector triple `X` in version `η` form a scalar triple in version `η`. -/
lemma Curve.jdot (l : Curve C η X) (q : Part C false x) :
    Trio C η (fun k => Split.jdot (x k) (X k)) := ⟨q.pair l.a,q.pair l.b,q.pair l.c⟩

/-- The Leibniz product `jetMul i j`, with slots `(i j, i' j + i j', i'' j + 2 i' j' + i j'')`, of
a scalar triple `i` in the multiplier version of `C` and a scalar triple `j` in version `η` is in
version `η`. -/
lemma Trio.mul (p : Trio C false i) (q : Trio C η j) :
    Trio C η (fun k => jetMul (i k) (j k)) :=
  ⟨p.a.mul q.a,(p.b.mul q.a).add (p.a.mul q.b),
    ((p.c.mul q.a).add (p.b.mul q.b)).add ((p.b.mul q.b).add (p.a.mul q.c))⟩
/-- Eventually all three slots of a scalar triple in `C` (either version) are `C^∞` functions of
the parameter. -/
lemma Trio.reg (l : Trio C η i) : ∀ᶠ n in m.along, Three Reg (i n) :=
  (l.a.reg.and (l.b.reg.and l.c.reg)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩
/-- A scalar triple in version `η` of `C` is also in the multiplier version. -/
lemma Trio.forget (l : Trio C η i) : Trio C false i := ⟨l.a.forget,l.b.forget,l.c.forget⟩

/-- The Leibniz product `jetBy i X`, with slots `(i X, (i X)', (i X)'')`, of a scalar triple `i` in
the multiplier version of `C` and a vector triple `X` in version `η` is a vector triple in version
`η`. -/
lemma Curve.jetBy (p : Trio C false i) (l : Curve C η X) :
    Curve C η (fun k => Fiber.jetBy (i k) (X k)) := by
  have q := p.mul (j:=fun k => parallel (X k)) (η:=η) ⟨l.a.x,l.b.x,l.c.x⟩
  have r := p.mul (j:=fun k => acrossRow (X k)) (η:=η) ⟨l.a.y,l.b.y,l.c.y⟩
  exact ⟨⟨q.a,r.a⟩,⟨q.b,r.b⟩,⟨q.c,r.c⟩⟩

/-- The scalar `Split.spill J Y t V = Y₀ · (J V)'' - t · (J V)` is in version `η` of `C` when the
matrix triple `J`, the vector triple `Y` and the vector family `t` are in the multiplier version
and the vector triple `V` is in version `η`. Here `Y₀` is the first slot of `Y`, and `J V`, `(J
V)''` are the first and third slots of `actOn J V`. -/
lemma Curve.spill (p : Flow C J) (l : Curve C false Y) (e : Part C false t)
    (k : Curve C η V) :
    InSpace C η (fun i => Split.spill (J i) (Y i) (t i) (V i)) :=
  (l.a.pair (p.act k).c).sub (e.pair (p.act k).a)

/-- The lift `upV x`, independent of the new angle, of a vector family in version `η` of `C` is
in version `η` of the class `raised C S φ` at the next angle, for every cover `S` and all phases
`φ`. -/
lemma Part.up (l : Part C η x) (S : Cover D) (φ : ℕ → Hom Plane ℝ) :
    Part (raised C S φ) η (fun k => upV (x k)) := ⟨l.x.up S φ,l.y.up S φ⟩
/-- The lift `upB X`, independent of the new angle, of a vector triple in version `η` of `C` is
in version `η` of the class `raised C S φ` at the next angle, for every cover `S` and all phases
`φ`. -/
lemma Curve.up (l : Curve C η X) (S : Cover D) (φ : ℕ → Hom Plane ℝ) :
    Curve (raised C S φ) η (fun k => upB (X k)) := ⟨l.a.up S φ,l.b.up S φ,l.c.up S φ⟩
/-- The lift `upM F`, independent of the new angle, of a matrix family in the multiplier version of
`C` is in the multiplier version of `raised C S φ`, for every cover `S` and all phases `φ`. -/
lemma Coef.up (l : Coef C F) (S : Cover D) (φ : ℕ → Hom Plane ℝ) :
    Coef (raised C S φ) (fun k => upM (F k)) := ⟨l.x.up S φ,l.y.up S φ⟩
/-- The lift `upT J`, independent of the new angle, of a matrix triple in the multiplier version of
`C` is in the multiplier version of `raised C S φ`, for every cover `S` and all phases `φ`. -/
lemma Flow.up (l : Flow C J) (S : Cover D) (φ : ℕ → Hom Plane ℝ) :
    Flow (raised C S φ) (fun k => upT (J k)) := ⟨l.a.up S φ,l.b.up S φ,l.c.up S φ⟩

/-- If the scalar family `f` is in version `η` of `C` and the linear maps `I k : ℝ² → D.P k` have
norms of rate at most zero, then the gradient `grad (I k) (f k)`, whose components are the
derivatives of `f k` in the directions `I k (1,0)` and `I k (0,1)`, is in version `η`. -/
lemma InSpace.grad (l : InSpace C η f) (p : Cost m 0 (fun k => ‖I k‖)) :
    Part C η (fun k => Fiber.grad (I k) (f k)) := by
  have e (v : Plane) : Cost m 0 (fun k => ‖I k v‖) :=
    (p.mul (Growth.num _ _ ‖v‖)).via (Eventually.of_forall fun _ =>
      ⟨norm_nonneg _,le_opNorm _ _⟩)
  exact ⟨l.col (w:=fun k => I k ex) (e ex),l.col (w:=fun k => I k ey) (e ey)⟩

/-- If the scalar triple `i` is in version `η` of `C` and the linear maps `I k : ℝ² → D.P k` have
norms of rate at most zero, then `coil (I k) (i k)`, the quarter turn of the gradient `grad (I k)`
of each of the three slots, is a vector triple in version `η`. -/
lemma Trio.coil (l : Trio C η i) (p : Cost m 0 (fun k => ‖I k‖)) :
    Curve C η (fun k => Fiber.coil (I k) (i k)) :=
  ⟨(l.a.grad p).perp,(l.b.grad p).perp,(l.c.grad p).perp⟩

/-- If the vector family `x` is in the multiplier version of `C` and the linear maps `I k : ℝ² →
D.P k` have norms of rate at most zero, then the derivative matrix `D (I k) (x k)`, whose rows are
the gradients of the two components, is in the multiplier version. -/
lemma Part.diff (l : Part C false x) (p : Cost m 0 (fun k => ‖I k‖)) :
    Coef C (fun k => Fiber.D (I k) (x k)) := ⟨l.x.grad p,l.y.grad p⟩

/-- If the vector triple `X` is in the multiplier version of `C` and the linear maps `I k : ℝ² →
D.P k` have norms of rate at most zero, then the slotwise derivative matrices `jetD (I k) (X k)`
form a matrix triple in the multiplier version. -/
lemma Curve.diff (l : Curve C false X) (p : Cost m 0 (fun k => ‖I k‖)) :
    Flow C (fun k => jetD (I k) (X k)) := ⟨l.a.diff p,l.b.diff p,l.c.diff p⟩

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

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}
variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- Eventually the member `f k` of a local family is a `C^∞` function of the parameter. -/
lemma Local.reg (p : Local S f) : ∀ᶠ k in m.along, Reg (f k) := p.energy.reg
/-- Eventually the member `f k` of a local family has a Gevrey bound `Bound r A` and an energy
bound `Energy (D.ι k) r A`, for some radii `r` and sizes `A` (not necessarily the same in the two
bounds). -/
lemma Local.small (p : Local S f) : ∀ᶠ k in m.along,
    (∃ r A, Bound r A (f k)) ∧ (∃ r A, Energy (D.ι k) r A (f k)) :=
  Gauge.ev p.energy (fun _ _ _ l => ⟨⟨_,_,l.mult.sup⟩,⟨_,_,l.en rfl⟩⟩)

/-- Eventually both components of the member `x k` of a local vector family are `C^∞` functions of
the parameter. -/
lemma L2.reg (p : L2 S x) : ∀ᶠ k in m.along, Good (x k) :=
  (p.x.reg.and p.y.reg).mono fun _ h => ⟨h.1,h.2⟩
/-- Eventually all three slots of the member `i k` of a local scalar triple are `C^∞` functions of
the parameter. -/
lemma LJ.reg (p : LJ S i) : ∀ᶠ k in m.along, Three Reg (i k) :=
  (p.a.reg.and (p.b.reg.and p.c.reg)).mono fun _ h => ⟨h.1,h.2.1,h.2.2⟩
/-- The sum of two vector families that are local for the cover `S` is local for `S`. -/
lemma L2.add (p : L2 S x) (q : L2 S t) : L2 S (x+t) := ⟨p.x.add q.x,p.y.add q.y⟩
/-- The difference of two vector families that are local for the cover `S` is local for `S`. -/
lemma L2.sub (p : L2 S x) (q : L2 S t) : L2 S (x-t) := ⟨p.x.sub q.x,p.y.sub q.y⟩
/-- The dot product `t · x` of a vector family `x` local for the cover `S` with a vector family `t`
in a class `C` (either version) is a scalar family local for `S`. -/
lemma L2.pair (p : L2 S x) (h : Part C η t) :
    Local S (fun k => Fiber.pair (t k) (x k)) :=
  (p.x.mul' h.x.order).add (p.y.mul' h.y.order)
/-- A matrix family `F` in the multiplier version of a class `C` applied to a vector family `x`
local for the cover `S` gives a vector family `F x` local for `S`. -/
lemma L2.times (p : L2 S x) (h : Coef C F) :
    L2 S (fun k => Fiber.times (F k) (x k)) := ⟨p.pair h.x,p.pair h.y⟩

/-- The product `f x = (f x₁, f x₂)` of a scalar family `f` local for the cover `S` with a vector
family `x` in a class `C` (either version) is a vector family local for `S`. -/
lemma Local.by (p : Local S f) (h : Part C η x) :
    L2 S (fun k => byScalar (f k) (x k)) := ⟨p.mul h.x.order,p.mul h.y.order⟩
/-- For a scalar triple `i` local for the cover `S` and a vector family `x` in a class `C` (either
version), the vector triple `Split.line x i = (i x, i' x, i'' x)`, each slot of `i` times the same
`x`, is local for `S`. -/
lemma LJ.line (p : LJ S i) (h : Part C η x) :
    LB S (fun k => Split.line (x k) (i k)) := ⟨p.a.by h,p.b.by h,p.c.by h⟩

/-- The linearized momentum operator `linear J M X = J₀ᵀ (J X)'' - Mᵀ (J X)` maps a vector triple
`X` local for the cover `S` to a vector family local for `S`, when the matrix triple `J` and the
matrix family `M` are in the multiplier version of a class `C`. -/
lemma LB.linear (l : LB S X) (p : Flow C J) (h : Coef C M) :
    L2 S (fun k => Fiber.linear (J k) (M k) (X k)) :=
  ((((l.a.times p.c).add (l.b.times p.b)).add
      ((l.b.times p.b).add (l.c.times p.a))).times p.a.turn).sub ((l.a.times p.a).times h.turn)

/-- The lift `upV x`, independent of the new angle, of a vector family local for the cover `S` is
local for the pushed cover `S.push φ` (supports `S.set k × ℝ`, same time weights). -/
lemma L2.up (p : L2 S x) (φ : ℕ → Hom Plane ℝ) :
    L2 (S.push φ) (fun k => upV (x k)) := ⟨p.x.up φ,p.y.up φ⟩
/-- The lift `upJ i`, independent of the new angle, of a scalar triple local for the cover `S` is
local for the pushed cover `S.push φ` (supports `S.set k × ℝ`, same time weights). -/
lemma LJ.up (p : LJ S i) (φ : ℕ → Hom Plane ℝ) :
    LJ (S.push φ) (fun k => upJ (i k)) := ⟨p.a.up φ,p.b.up φ,p.c.up φ⟩

/-- If `y` is local for the pushed cover `S.push φ` and eventually `y k` is continuous with zero
mean in the new angle (`Split.Flat`), then eventually `Split.Primitive (D.ι k) (φ k) (y k)` holds:
`y k` is flat, has period one in the new angle and a Gevrey bound, and its mean-zero angular
primitive `prim (y k)` has an energy bound for the embedding `(D.ι k, φ k)` of the plane. -/
lemma Local.primitive (p : Local (S.push φ) y)
    (r : ∀ᶠ k in m.along, Split.Flat (y k)) :
    ∀ᶠ k in m.along, Split.Primitive (D.ι k) (φ k) (y k) := by
  filter_upwards [p.small,p.energy.recurring,p.prim.small,r] with k d l h a
  exact ⟨a,l.vertical (D.origin k),d.1,h.2⟩

variable {ξ : (D.push φ).F2} {b : (D.push φ).J1}

/-- A vector family that is local for the pushed cover `S.push φ` belongs to both versions of the
class `raised C S φ` at the next angle, for every old class `C`. -/
lemma L2.raised (p : L2 (S.push φ) ξ) (C : Space D) (η : Bool) :
    Part (Phase.raised C S φ) η ξ := ⟨p.x.raised _ _,p.y.raised _ _⟩
/-- A scalar triple that is local for the pushed cover `S.push φ` belongs to both versions of the
class `raised C S φ` at the next angle, for every old class `C`. -/
lemma LJ.raised (p : LJ (S.push φ) b) (C : Space D) (η : Bool) :
    Trio (Phase.raised C S φ) η b := ⟨p.a.raised _ _,p.b.raised _ _,p.c.raised _ _⟩
/-- The oscillatory part `oscV ξ = ξ - up (mean ξ)` in the new angle of a vector family local for
`S.push φ` is again local for `S.push φ`. -/
lemma L2.osc (p : L2 (S.push φ) ξ) : L2 (S.push φ) (fun k => oscV (ξ k)) :=
  ⟨p.x.osc,p.y.osc⟩
/-- The mean over one period of the new angle of a vector family local for `S.push φ` is local for
the old cover `S`. -/
lemma L2.mean (p : L2 (S.push φ) ξ) : L2 S (fun k => meanV (ξ k)) :=
  ⟨p.x.mean,p.y.mean⟩
/-- The mean-zero angular primitive `primJ b`, taken in each slot, of a scalar triple local for
`S.push φ` is again local for `S.push φ`. -/
lemma LJ.prim (p : LJ (S.push φ) b) : LJ (S.push φ) (fun k => primJ (b k)) :=
  ⟨p.a.prim,p.b.prim,p.c.prim⟩
/-- If the scalar triple `b` is local for `S.push φ` and eventually its three slots are continuous
with zero angular mean (`Split.Flat`), then eventually each slot satisfies `Split.Primitive (D.ι k)
(φ k)` (together: `Split.IntegrableJet`), as in `Local.primitive`. -/
lemma LJ.primitive (p : LJ (S.push φ) b)
    (r : ∀ᶠ k in m.along, Three Split.Flat (b k)) :
    ∀ᶠ k in m.along, Split.IntegrableJet (D.ι k) (φ k) (b k) := by
  filter_upwards [p.a.primitive (r.mono fun _ v => v.a),p.b.primitive (r.mono fun _ v => v.b),
    p.c.primitive (r.mono fun _ v => v.c)] with k d l h
  exact ⟨d,l,h⟩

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

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D} {φ : ℕ → Hom Plane ℝ}
  {y z : (D.push φ).Fn}
variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}
variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- Solvability hypothesis for the scalar side equation with coefficient triple `i` on the cover
`S`: there are radii `r` (`Broad`) and constants `K`, `M` with `modeCost (D.T k) (K k) (M k)` of
rate at most zero such that eventually the three slots of `i k` are `D.Γ k`-periodic and, for some
`B` and some two-endpoint scalar data `U : D.P k → Transverse.Datum (D.T k) (K k) true`, the
hypotheses `ModeBound (S.set k) (S.clock k) (r k) B (M k) (i k) U` of the weighted scalar inverse
hold. -/
def Modes (S : Cover D) (i : D.J1) : Prop :=
  ∃ r K M : ℕ → ℝ, Broad m r ∧ Cost m 0 (fun k => modeCost (D.T k) (K k) (M k)) ∧
    ∀ᶠ k in m.along, Recurs (D.Γ k) (i k) ∧ ∃ B, ∃ U : D.P k → Transverse.Datum (D.T k) (K k) true,
      ModeBound (S.set k) (S.clock k) (r k) B (M k) (i k) U

/-- The scalar side equation is solvable in the local class. Under `Modes S i`, if `y` is local for
`S.push φ` and eventually `y k` is continuous with zero angular mean, then there is a scalar triple
`v` on the pushed deck, local for `S.push φ`, such that eventually: the three slots of `v k` are
continuous with zero angular mean; `v k` satisfies `Ends (D.ht k) true` (each slot is the time
derivative of the previous one, and the first slot vanishes at the times `0` and `D.T k`); and `ode
(upJ (i k)) (v k) = y k`, that is `i₀ v + i₁ v' + i₂ v'' = y` with coefficients independent of the
new angle. This solves the equation `(p a')' - q a = l` of the companion. -/
lemma Modes.solve (q : Modes S i) (l : Local (S.push φ) y)
    (e : ∀ᶠ k in m.along, Split.Flat (y k)) :
    ∃ v : (D.push φ).J1, LJ (S.push φ) v ∧ ∀ᶠ k in m.along,
      Three Split.Flat (v k) ∧ Ends (D.ht k) true (v k) ∧ ode (upJ (i k)) (v k) = y k := by
  obtain ⟨r,K,M,h,p,d⟩ := q
  obtain ⟨s,u,j,t,l⟩ := Gauge.fit l h (WeightedBound.flex _ _)
  let N (k : ℕ) := modeCost (D.T k) (K k) (M k)*u k
  let test (k : ℕ) (v : Jet (D.P k × ℝ) (D.T k)) :=
    (Three Split.Flat v ∧ Ends (D.ht k) true v ∧ ode (upJ (i k)) v = y k) ∧
    Recurs (nextPeriods (D.Γ k)) v ∧ FastJet (tube (S.set k)) (S.clock k) (s k) (N k) v
  have g : ∀ᶠ k in m.along, ∃ v, test k v := by
    filter_upwards [e,d,l,j.pos] with k w a b z
    obtain ⟨v,B,U,A⟩ := a
    have h := A.shrink z b.2
    have m := h.up.solve b.1.fast
    have o := h.center b.1.fast w.mean
    have y₁ := answer_spec (D.ht k) h.up.data (y k)
    have t : Three Split.Flat (answer (up U) (y k)) :=
      ⟨⟨m.a.reg.continuous,congrArg Prod.fst o⟩,
        ⟨m.b.reg.continuous,congrArg (fun i => i.2.1) o⟩,
        ⟨m.c.reg.continuous,congrArg (fun i => i.2.2) o⟩⟩
    exact ⟨_,⟨t,y₁.1,y₁.2.1⟩,answer_repeat h.up.data v.up b.1.per,m⟩
  obtain ⟨v,b⟩ := select (p:=test) g
  exact ⟨v,⟨Local.mk j (p.mul t) (b.mono fun _ a => ⟨a.2.1.a,a.2.2.a⟩),
    Local.mk j (p.mul t) (b.mono fun _ a => ⟨a.2.1.b,a.2.2.b⟩),
    Local.mk j (p.mul t) (b.mono fun _ a => ⟨a.2.1.c,a.2.2.c⟩)⟩,b.mono fun _ a => a.1⟩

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

variable {D : Deck m} {η : Bool} {f g h : D.Fn}
variable {S S' : Cover D}
variable {C : Space D}

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}
variable {n : ℕ → Plane} {I : ∀ k, Hom Plane (D.P k)}

/-- The phase of the new angle at stage `k`: the linear functional `y ↦ (n k · y) / δ k` on the
plane, for covectors `n k ∈ ℝ²` and wavelength parameters `δ k`. -/
def freq (n : ℕ → Plane) (δ : ℕ → ℝ) (k : ℕ) := (δ k)⁻¹ • carrier (n k)

/-- The class `C` contains the local terms of the cover `S`: every scalar family that is local for
`S` belongs to the energy version of `C`. In `Symbol.Valid.baseForce` this puts the angular mean of
a new local term back into the old class. -/
def Accepts (C : Space D) (S : Cover D) := ∀ ⦃f⦄, Local S f → InSpace C true f

/-- If `C` contains the local terms of `S` (`Accepts C S`), every vector family local for `S` is in
the energy version of `C`. -/
lemma L2.accept (q : L2 S x) (l : Accepts C S) : Part C true x := ⟨l q.x,l q.y⟩
/-- If `C` contains the local terms of `S` (`Accepts C S`), every scalar triple local for `S` is in
the energy version of `C`. -/
lemma LJ.accept (q : LJ S i) (l : Accepts C S) : Trio C true i := ⟨l q.a,l q.b,l q.c⟩
/-- If `C` contains the local terms of `S` (`Accepts C S`), every vector triple local for `S` is in
the energy version of `C`. -/
lemma LB.accept (q : LB S X) (l : Accepts C S) : Curve C true X :=
  ⟨q.a.accept l,q.b.accept l,q.c.accept l⟩

/-- The data of one insertion of a new angle that determine the leading coefficients of the Jacobi
equation at the next angle, shared by all Newton rounds. In the notation of the companion the
leading coefficients are `F_* = F + z₁ Y₀ ⊗ n` and `C_* = C + z₁ H₀ ⊗ n`. -/
structure Symbol (D : Deck m) where
  /-- The old class of families on the deck `D`, before the new angle is added. -/
  cls : Space D
  /-- The supports and time weights that define the local terms of this insertion. -/
  cover : Cover D
  /-- The old coefficient triple `(F, F', F'')` of the Jacobi operator: a matrix family with slots
  for its first two time derivatives. -/
  J : D.J4
  /-- The old matrix coefficient `C` of the Jacobi operator `𝓛_{F,C}`. -/
  M : D.F4
  /-- The covectors `n k ∈ ℝ²` of the new angle. -/
  n : ℕ → Plane
  /-- The wavelength parameters: the new phase is `y ↦ (n k · y) / δ k` (`freq`). -/
  δ : ℕ → ℝ
  /-- The normalization of the slow derivative, taken along `d k • D.ι k` (see `Symbol.slow`). -/
  d : ℕ → ℝ
  /-- The small ratio gained in each step of the split, tied to the other scales by
  `μ k * d k = δ k` (`Valid.point`); it is `ε` in the companion. -/
  μ : ℕ → ℝ
  /-- The scalar coefficient triple `(c, c', c'')` with `Y = c F ℓ` slotwise by the Leibniz rule,
  `ℓ = (-n₂, n₁)` (`Split.Leading.curve` in `Valid.point`). -/
  c : D.J1
  /-- The vector triple `Y₀` of the leading frame `F_* = F + z Y₀ ⊗ n`. -/
  Y : D.J2
  /-- The vector `H₀` of the leading matrix `C_* = C + z H₀ ⊗ n`. -/
  y : D.F2
  /-- The coefficient triple `(a₀, a₁, a₂)` of the scalar side equation `a₀ v + a₁ v' + a₂ v'' = l`
  (`ode`). -/
  odeCoeff : D.J1
  /-- The angular slope `z₁`, a scalar family on the deck with the new angle adjoined. -/
  z : (D.push (freq n δ)).Fn

namespace Symbol
variable (p : Symbol D)

/-- The phases of the new angle: `p.φ k` is the functional `y ↦ (p.n k · y) / p.δ k`. -/
abbrev φ := freq p.n p.δ
/-- The deck with the new angle adjoined: parameter spaces `D.P k × ℝ`, embeddings `(D.ι k, p.φ k)`
and period sets `D.Γ k × ℤ`. -/
abbrev deck := D.push p.φ
/-- The class at the next angle, `raised p.cls p.cover p.φ`: the families on `p.deck` that, up to
an error of any prescribed order, are a lifted member of `p.cls` plus a term local for
`p.support`. -/
abbrev next := raised p.cls p.cover p.φ
/-- The cover of `p.deck` obtained from `p.cover`: supports `p.cover.set k × ℝ` with the same time
weights. -/
abbrev support := p.cover.push p.φ
/-- The leading matrix triple `F_* = F + z Y ⊗ n` on `p.deck` (`Split.star`): the lift of `p.J`
plus, in each slot, the outer product of `p.z` times the corresponding slot of the lifted `p.Y`
with the constant covector `p.n`. -/
def leading : p.deck.J4 := fun k => Split.star (p.J k) (p.Y k) (p.n k) (p.z k)
/-- The leading matrix `C_* = C + z y ⊗ n` on `p.deck` (`Split.stress`): the lift of `p.M` plus the
outer product of `p.z` times the lifted `p.y` with the constant covector `p.n`. -/
def stress : p.deck.F4 := fun k => Split.stress (p.M k) (p.y k) (p.n k) (p.z k)
/-- The embedding used for slow derivatives at stage `k`: `y ↦ (p.d k • D.ι k y, 0)` from the plane
to `D.P k × ℝ`. Derivatives along it act in the old variables at fixed angle, normalized by `p.d
k`. -/
def slow (k : ℕ) := Split.slow (D.ι k) (p.d k)
/-- The embedding of the next deck scaled by the wavelength parameter: `p.δ k • (D.ι k, p.φ k)`,
which is `y ↦ (p.δ k • D.ι k y, p.n k · y)` when `p.δ k ≠ 0`. -/
def normal (k : ℕ) := p.δ k • p.deck.ι k

/-- The hypotheses on a `Symbol` under which the projected Jacobi inverse preserves the class
`p.next` at the next angle (`Symbol.Valid.preserves`). For the symbols of the actual construction
they are proved by the theorem `valid` in `Proof/Stack.lean`. -/
structure Valid : Prop where
  /-- Every scalar family local for `p.cover` is in the energy version of the old class. -/
  absorb : Accepts p.cls p.cover
  /-- The old projected Jacobi inverse, with coefficients `p.J` and `p.M`, has the ordinary bounds
  (`Invertible`) and maps forces in the energy version of the old class to solution triples in the
  energy version of the old class. -/
  solve : Preserves p.cls p.J p.M
  /-- The side equation with coefficients `p.odeCoeff` satisfies the solvability hypothesis `Modes`
  on `p.cover`. -/
  mode : Modes p.cover p.odeCoeff
  /-- The old coefficient triple `p.J` is in the multiplier version of the old class. -/
  frame : Flow p.cls p.J
  /-- The old matrix coefficient `p.M` is in the multiplier version of the old class. -/
  force : Coef p.cls p.M
  /-- The covectors `p.n k` have norms of rate at most zero. -/
  size : Cost m 0 (fun k => ‖p.n k‖)
  /-- The reciprocals `1 / (n k · n k)` have rate at most zero. -/
  inv : Cost m 0 (fun k => (pair (p.n k) (p.n k))⁻¹)
  /-- The ratio `p.μ` has a strictly negative rate: `Cost m a p.μ` for some `a < 0`. -/
  ratio : ∃ a, a < 0 ∧ Cost m a p.μ
  /-- The slow embeddings `p.slow k` have norms of rate at most zero. -/
  slow : Cost m 0 (fun k => ‖p.slow k‖)
  /-- The scaled embeddings `p.normal k` of the next deck have norms of rate at most zero. -/
  normal : Cost m 0 (fun k => ‖p.normal k‖)
  /-- The three slots of `p.c` are local for `p.cover`. -/
  coeff : LJ p.cover p.c
  /-- All slots and components of `p.Y` are local for `p.cover`. -/
  motion : LB p.cover p.Y
  /-- Both components of `p.y` are local for `p.cover`. -/
  net : L2 p.cover p.y
  /-- The angular slope `p.z` has multiplier order zero on `p.deck`; it is not assumed local. -/
  slope : Order p.deck false 0 p.z
  /-- Eventually: `n k ≠ 0`; `δ k ≠ 0`; `μ k * d k = δ k`; the algebraic relations `Split.Leading`
  between `J`, `M`, `n`, `c`, `Y`, `y` and `odeCoeff` hold; the slots of `c k` are successive time
  derivatives (`Varies`); `z k` has zero time derivative (`Step (D.ht k) (z k) 0`); and `z k` is
  continuous with zero angular mean (`Split.Flat`). -/
  point : ∀ᶠ k in m.along, p.n k ≠ 0 ∧ p.δ k ≠ 0 ∧ p.μ k * p.d k = p.δ k ∧
    Split.Leading (p.J k) (p.M k) (p.n k) (p.c k) (p.Y k) (p.y k) (p.odeCoeff k) ∧
    Varies (D.ht k) (p.c k) ∧ Step (D.ht k) (p.z k) 0 ∧ Split.Flat (p.z k)

variable {p}

/-- Under `p.Valid`, the ratio `p.μ` has rate at most zero. -/
lemma Valid.cost (h : p.Valid) : Cost m 0 p.μ := by
  obtain ⟨a,i,k⟩ := h.ratio
  exact k.weaken i.le

/-- Under `p.Valid`, the constant vector fields with value `p.n k` are in the multiplier version of
the old class `p.cls`. -/
lemma Valid.face (h : p.Valid) : Part p.cls false (fun k => Fiber.face (p.n k)) :=
  Part.face _ h.size
/-- Under `p.Valid`, the constant vector fields on `p.deck` with value `p.n k` are in the
multiplier version of the next class `p.next`. -/
lemma Valid.axis (h : p.Valid) : Part p.next false (fun k => Fiber.face (p.n k)) :=
  Part.face _ h.size

/-- Under `p.Valid`, the leading matrix triple `p.leading` (`F_*` with its two time-derivative
slots) is in the multiplier version of the next class `p.next`. -/
lemma Valid.leading (h : p.Valid) : Flow p.next p.leading := by
  have t (x : D.F2) (l : L2 p.cover x) :
      Coef p.next (fun k => outer (byScalar (p.z k) (upV (x k))) (Fiber.face (p.n k))) :=
    Part.outer (x:=fun k => byScalar (p.z k) (upV (x k)))
      ⟨((l.x.up p.φ).mul' h.slope).raised _ _,((l.y.up p.φ).mul' h.slope).raised _ _⟩ h.axis
  exact (h.frame.up p.cover p.φ).add (K:=fun k => Split.wave (Fiber.face (p.n k))
      (veil (p.z k) (upB (p.Y k)))) ⟨t _ h.motion.a,t _ h.motion.b,t _ h.motion.c⟩

/-- Under `p.Valid`, the leading matrix `p.stress` (`C_*`) is in the multiplier version of the next
class `p.next`. -/
lemma Valid.stress (h : p.Valid) : Coef p.next p.stress :=
  (h.force.up p.cover p.φ).add (Part.outer (x:=fun k => byScalar (p.z k) (upV (p.y k)))
    ⟨((h.net.x.up p.φ).mul' h.slope).raised _ _,((h.net.y.up p.φ).mul' h.slope).raised _ _⟩ h.axis)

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
variable {p : Symbol D} {x : D.F2} {V : D.J2} {ξ : p.deck.F2} {i : p.deck.J1}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- The scalar load `l = ℓ · ξ°` of the side equation: the dot product of the quarter turn `ℓ =
(-n₂, n₁)` of the covector `n = p.n k` with the oscillatory part in the new angle of the vector
family `ξ` on `p.deck`. -/
def load (p : Symbol D) (ξ : p.deck.F2) : p.deck.Fn :=
  fun k => Split.loadSide (p.n k) (ξ k)
/-- The product `m = z l` of the angular slope `p.z` with the load `l = p.load ξ`. -/
def mix (p : Symbol D) (ξ : p.deck.F2) : p.deck.Fn :=
  fun k => Split.mixing (p.n k) (p.z k) (ξ k)
/-- The force of the old projected equation, `g_o = x + mean ξ - (c · mean m) n`: the old force `x`
plus the angular mean of `ξ`, minus the constant covector `n = p.n k` times the first slot of `p.c`
times the angular mean of `m = p.mix ξ` (`Split.old`). -/
def baseForce (p : Symbol D) (x : D.F2) (ξ : p.deck.F2) : D.F2 :=
  fun k => Split.old (p.n k) (p.c k) (p.z k) (x k) (ξ k)
/-- The scalar triple `b₁ = i - z (c (n · V))` on `p.deck` (`Split.side`): each slot of `i` minus
`p.z` times the lift of the corresponding slot of the Leibniz product of the triple `p.c` with the
triple `n · V` of dot products. -/
def transverse (p : Symbol D) (V : D.J2) (i : p.deck.J1) : p.deck.J1 :=
  fun k => Split.side (p.n k) (p.c k) (p.z k) (V k) (i k)
/-- The potential coefficient `π₁` on `p.deck` (`Split.potential`): `π₁ = (n · E₁) / (n · n) + z
J(V) + c m°`. Here `E₁ = 𝓛(ℓ i) - ξ°`, where `𝓛` is `linear` with the lifted coefficients `p.J`,
`p.M` applied to the triple `(i ℓ, i' ℓ, i'' ℓ)` with `ℓ = (-n₂, n₁)`; `J(V) = Y₀ · (J V)'' - y ·
(J V)` is the lift of `Split.spill` for `p.J`, `p.Y`, `p.y`; `c` is the lifted first slot of `p.c`;
and `ξ°`, `m°` are the oscillatory parts in the new angle of `ξ` and of `m = p.mix ξ`. -/
def pressure (p : Symbol D) (ξ : p.deck.F2) (V : D.J2) (i : p.deck.J1) : p.deck.Fn :=
  fun k => Split.potential (p.J k) (p.M k) (p.n k) (p.c k) (p.Y k) (p.y k)
    (p.z k) (ξ k) (V k) (i k)

namespace Valid
variable (h : p.Valid)
include h

/-- Under `p.Valid`, if the vector family `ξ` is local for `p.support`, then so is the load `p.load
ξ`. -/
lemma load (l : L2 p.support ξ) : Local p.support (p.load ξ) :=
  l.osc.pair h.axis.perp

/-- Under `p.Valid`, if the vector family `ξ` is local for `p.support`, then so is `p.mix ξ`, the
angular slope times the load. -/
lemma mixing (l : L2 p.support ξ) : Local p.support (p.mix ξ) :=
  (h.load l).mul' h.slope

/-- Under `p.Valid`, if `x` is in the energy version of the old class `p.cls` and `ξ` is local for
`p.support`, then the old force `p.baseForce x ξ` is in the energy version of `p.cls`. -/
lemma baseForce (b : Part p.cls true x) (l : L2 p.support ξ) :
    Part p.cls true (p.baseForce x ξ) :=
  (b.add (l.mean.accept h.absorb)).sub
    (h.face.by' (((h.coeff.a.mul (h.mixing l).mean.energy) |> h.absorb)))

/-- Under `p.Valid`, for every vector family `ξ` local for `p.support` the side equation has a
local solution: there is a scalar triple `i` on `p.deck`, local for `p.support`, such that
eventually its three slots are continuous with zero angular mean, it satisfies the two-endpoint
conditions `Ends (D.ht k) true`, and `ode (upJ (p.odeCoeff k)) (i k) = p.load ξ k`. -/
lemma solve_side (l : L2 p.support ξ) :
    ∃ i : p.deck.J1, LJ p.support i ∧ ∀ᶠ k in m.along,
      Three Split.Flat (i k) ∧ Ends (D.ht k) true (i k) ∧
      ode (upJ (p.odeCoeff k)) (i k) = p.load ξ k := by
  apply h.mode.solve (h.load l)
  filter_upwards [l.reg] with k e
  exact (Split.FlatV.osc e).pair (Split.good_face (p.n k)).perp

/-- Under `p.Valid`, if the vector triple `V` is in the energy version of the old class `p.cls`
and the scalar triple `i` is local for `p.support`, then `p.transverse V i` is local for
`p.support`. -/
lemma transverse (l : Curve p.cls true V) (b : LJ p.support i) :
    LJ p.support (p.transverse V i) := by
  have w := l.jdot h.face
  have a := h.coeff.a
  have d := h.coeff.b
  have e := h.coeff.c
  have t : LJ p.cover (fun k => Split.offset (p.c k) (Fiber.face (p.n k)) (V k)) :=
    ⟨a.mul w.a.order,(d.mul w.a.order).add (a.mul w.b.order),
      ((e.mul w.a.order).add (d.mul w.b.order)).add ((d.mul w.b.order).add (a.mul w.c.order))⟩
  have g := t.up p.φ
  exact ⟨b.a.sub (g.a.mul' h.slope),b.b.sub (g.b.mul' h.slope),b.c.sub (g.c.mul' h.slope)⟩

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
variable {p : Symbol D} {x : D.F2} {V : D.J2} {ξ : p.deck.F2} {i : p.deck.J1}
  {J L : p.deck.J4} {F G : p.deck.F4}

namespace Valid
variable (h : p.Valid)
include h

/-- Under `p.Valid`, if the vector triple `V` is in the energy version of the old class `p.cls`,
then so is the scalar triple `Split.offset c n V = jetMul c (n · V)`, the Leibniz product of the
triple `p.c` with the slotwise dot products of `p.n k` and `V`. -/
lemma offset (l : Curve p.cls true V) :
    Trio p.cls true (fun k => Split.offset (p.c k) (Fiber.face (p.n k)) (V k)) :=
  (h.coeff.accept h.absorb).forget.mul (l.jdot h.face)

/-- Under `p.Valid`, if the vector triple `V` is in the energy version of the old class `p.cls`,
then the scalar `J(V) = Y₀ · (J V)'' - y · (J V)` (`Split.spill` for `p.J`, `p.Y`, `p.y`) is local
for `p.cover`. -/
lemma spill (l : Curve p.cls true V) :
    Local p.cover (fun k => Split.spill (p.J k) (p.Y k) (p.y k) (V k)) := by
  have b := h.frame.act l
  exact ((h.motion.a.x.mul b.c.x.order).add (h.motion.a.y.mul b.c.y.order)).sub
    ((h.net.x.mul b.a.x.order).add (h.net.y.mul b.a.y.order))

/-- Under `p.Valid`, if the vector triple `V` is in the energy version of the old class `p.cls` and
the vector family `ξ` and the scalar triple `i` are local for `p.support`, then the potential
coefficient `p.pressure ξ V i` is local for `p.support`. -/
lemma pressure (l : Curve p.cls true V) (e : L2 p.support ξ) (b : LJ p.support i) :
    Local p.support (p.pressure ξ V i) := by
  have t := ((b.line h.axis.perp).linear (h.frame.up p.cover p.φ)
    (h.force.up p.cover p.φ)).sub e.osc
  have k := InSpace.lit p.next h.inv
  exact (((t.pair h.axis).mul' k.order).add
    (((h.spill l).up p.φ).mul' h.slope)).add
      ((h.coeff.a.up p.φ).mul (h.mixing e).osc.energy)

/-- Under `p.Valid`, let `V` be in the energy version of the old class `p.cls`, let `ξ` and `i` be
local for `p.support`, and suppose that eventually the three slots of `i k` are continuous with
zero angular mean. Then eventually each slot of `p.transverse V i k` and the field `p.pressure ξ V
i k` satisfy `Split.Primitive (D.ι k) (p.φ k)`; in particular they have zero angular mean and their
mean-zero angular primitives have energy bounds. -/
lemma primitives (l : Curve p.cls true V) (e : L2 p.support ξ) (b : LJ p.support i)
    (g : ∀ᶠ k in m.along, Three Split.Flat (i k)) :
    ∀ᶠ k in m.along,
      Split.IntegrableJet (D.ι k) (p.φ k) (p.transverse V i k) ∧
      Split.Primitive (D.ι k) (p.φ k) (p.pressure ξ V i k) := by
  have z := h.point.mono fun _ v => v.2.2.2.2.2.2
  apply Eventually.and
  · apply (h.transverse l b).primitive
    filter_upwards [g,z,(h.offset l).reg] with k u v w
    exact Split.side_flat u v w
  apply (h.pressure l e b).primitive
  filter_upwards [g,h.frame.reg,h.force.reg,e.reg,h.coeff.a.reg,z,(h.spill l).reg]
    with k a d f j t v y
  exact Split.potential_flat a d f j _ t v y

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
variable {p : Symbol D} {x : D.F2} {V : D.J2} {ξ : p.deck.F2} {i : p.deck.J1}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- The divergence-corrected displacement triple `U` on `p.deck` (`Split.remedy`): the lift of `V`
plus `p.δ k` times the quarter turn of the gradient, along the embedding `(D.ι k, p.φ k)` of the
next deck, of the mean-zero angular primitive of each slot of `b₁`, where `b₁ = p.transverse V i`
in the definition. In the companion `U = V + μ (∇₊ 𝓘 b₁)^⊥`, with `μ` there in the role of `δ`
here. -/
def solution (p : Symbol D) (V : D.J2) (i : p.deck.J1) : p.deck.J2 :=
  fun k => Split.remedy (D.ι k) (p.n k) (p.δ k) (V k) (p.transverse V i k)
/-- The normalized residual `E` of the split, before multiplication by `p.μ` (`Split.residue`): `E
= ∇ₛ 𝓘π₁ - (L₀ᵀ (J U)'' - Gᵀ (J U) + F_*ᵀ (L U)'' - C_*ᵀ (L U)) - 𝓛_* W₁`. Here `U = p.solution V
i`, `π₁ = p.pressure ξ V i`, `W₁ = (∇ₛ 𝓘 b₁)^⊥` with `b₁ = p.transverse V i`; `∇ₛ` is the gradient
along `p.slow k`, `𝓘` the mean-zero angular primitive, `F_* = p.leading` (first slot in the
formula), `C_* = p.stress`, and `𝓛_*` is `linear` with these two coefficients. The arguments `J`,
`L`, `G` are arbitrary here; in `Valid.decompose` `J` is the actual matrix triple and `L`, `G` are
the normalized deviations of the coefficients from the leading ones, as in `Near`. -/
def residual (p : Symbol D) (J L : p.deck.J4) (G : p.deck.F4)
    (V : D.J2) (ξ : p.deck.F2) (i : p.deck.J1) : p.deck.F2 :=
  fun k => Split.residue (D.ι k) (p.d k) (J k) (L k) (p.leading k)
    (G k) (p.stress k) (p.solution V i k) (p.transverse V i k) (p.pressure ξ V i k)
/-- The coefficients `J`, `F` on `p.deck` are within `p.μ` of the leading ones: there are a matrix
triple `L` and a matrix family `G` in the multiplier version of `p.next` such that eventually `J k
= p.leading k + p.μ k • L k` and `F k = p.stress k + p.μ k • G k`. -/
def Near (p : Symbol D) (J : p.deck.J4) (F : p.deck.F4) :=
  ∃ L G, Flow p.next L ∧ Coef p.next G ∧ ∀ᶠ k in m.along,
    J k = p.leading k + p.μ k • L k ∧ F k = p.stress k + p.μ k • G k

/-- If `J`, `F` are within `p.μ` of the leading coefficients (`p.Near J F`) and `p.Valid` holds,
then the matrix triple `J` and the matrix family `F` are in the multiplier version of `p.next`. -/
lemma Near.regular (l : p.Near J F) (h : p.Valid) : Flow p.next J ∧ Coef p.next F := by
  obtain ⟨L,G,t,v,b⟩ := l
  have r := h.leading.add (t.scale h.cost)
  have j := h.stress.add (v.scale h.cost)
  have e : ∀ᶠ k in m.along, (p.leading k+p.μ k • L k) = J k := b.mono fun _ y => y.1.symm
  have q : ∀ᶠ k in m.along, (p.stress k+p.μ k • G k) = F k := b.mono fun _ y => y.2.symm
  exact ⟨⟨⟨r.a.x.congr (e.mono fun _ v => congrArg (fun i => i.1.1) v),
      r.a.y.congr (e.mono fun _ v => congrArg (fun i => i.1.2) v)⟩,
    ⟨r.b.x.congr (e.mono fun _ v => congrArg (fun i => i.2.1.1) v),
      r.b.y.congr (e.mono fun _ v => congrArg (fun i => i.2.1.2) v)⟩,
    ⟨r.c.x.congr (e.mono fun _ v => congrArg (fun i => i.2.2.1) v),
      r.c.y.congr (e.mono fun _ v => congrArg (fun i => i.2.2.2) v)⟩⟩,
    ⟨j.x.congr (q.mono fun _ v => congrArg Prod.fst v),
      j.y.congr (q.mono fun _ v => congrArg Prod.snd v)⟩⟩

namespace Valid
variable (h : p.Valid)
include h

/-- Under `p.Valid`, if the vector triple `V` is in the energy version of the old class `p.cls` and
the scalar triple `i` is local for `p.support`, then all three slots of the corrected displacement
`p.solution V i` are in the energy version of `p.next`. -/
lemma solution (l : Curve p.cls true V) (b : LJ p.support i) :
    Curve p.next true (p.solution V i) := by
  have k := ((h.transverse l b).prim.raised p.cls true).coil h.normal
  refine ((l.up p.cover p.φ).add k).congr ?_
  exact Eventually.of_forall fun j => congrArg (upB (V j) + ·)
    (Split.coil_scaled (p.δ j) (p.deck.ι j) (primJ (p.transverse V i j)))

/-- Under `p.Valid`, if the matrix triples `J`, `L` and the matrix family `G` are in the multiplier
version of `p.next`, the vector triple `V` is in the energy version of the old class `p.cls`, and
`ξ` and `i` are local for `p.support`, then the normalized residual `p.residual J L G V ξ i` is in
the energy version of `p.next`. -/
lemma residual (q : Flow p.next J) (r : Flow p.next L) (s : Coef p.next G)
    (l : Curve p.cls true V) (e : L2 p.support ξ) (b : LJ p.support i) :
    Part p.next true (p.residual J L G V ξ i) := by
  have t := h.solution l b
  have w := ((h.transverse l b).prim.raised p.cls true).coil h.slow
  have a := ((h.pressure l e b).prim.raised p.cls true).grad h.slow
  exact a.sub (((r.cross q s t).add (h.leading.cross r h.stress t)).add
    (h.leading.linear h.stress w))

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
variable {p : Symbol D} {x : D.F2} {V : D.J2} {ξ : p.deck.F2} {i : p.deck.J1}
  {J L : p.deck.J4} {F G : p.deck.F4}

/-- The lift of a vector family `x` on the old deck to `p.deck`, independent of the new angle. -/
def upOld (p : Symbol D) (x : D.F2) : p.deck.F2 := fun k => upV (x k)

namespace Valid
variable (h : p.Valid)
include h

/-- One exact step of the split. Under `p.Valid`, if `J`, `F` are within `p.μ` of the leading
coefficients (`p.Near J F`), `x` is in the energy version of the old class `p.cls` and `ξ` is
local for `p.support`, then there are a vector family `v` and a vector triple `Z`, both in the
energy version of `p.next`, such that eventually `Z k` is a finite-energy solution of the
projected Jacobi problem on `p.deck` with coefficients `J k`, `F k` and force `up x + ξ - μ v`
(`Projects`). This is the identity `P₊ 𝓛̃ U = P₊ (f_o + ξ - ε E)` of the companion, with `ε` there
in the role of `p.μ`. -/
lemma decompose (q : p.Near J F) (b : Part p.cls true x) (e : L2 p.support ξ) :
    ∃ v Z, Part p.next true v ∧ Curve p.next true Z ∧
      Projects p.deck J F (p.upOld x + ξ - (fun k => p.μ k • v k)) Z := by
  have g := (q.regular h).1
  obtain ⟨L,G,f,r,t⟩ := q
  obtain ⟨V,o,l⟩ := h.solve.solve (h.baseForce b e)
  obtain ⟨i,w,a⟩ := h.solve_side e
  have z := h.solution l w
  refine ⟨_,_,h.residual g f r l e w,z,?_⟩
  have j := h.primitives l e w (a.mono fun _ d => d.1)
  filter_upwards [t,o,a,j,h.point,z.order.finite] with k v m d y q c
  obtain ⟨ne,del,rat,lead,run,steady,_⟩ := q
  have u := Split.side_ends m.1 d.2.1 run steady (p.n k)
  have s := lead.balance ne d.2.2 (p.z k) (V k) (x k)
  exact ⟨Split.repair (Split.FreePath.of_solution m.1) m.1.eq del rat y.1 y.2 u s v.1 v.2,c⟩

/-- Under `p.Valid`, if `J`, `F` are within `p.μ` of the leading coefficients (`p.Near J F`), then
`Splits p.cls p.cover p.φ J F p.μ` holds: every vector family on `p.deck` whose components are
exactly a lifted member of the energy version of `p.cls` plus a term local for `p.support` becomes,
after subtracting `p.μ` times a suitable member of the energy version of `p.next`, the force of a
projected Jacobi problem with coefficients `J`, `F` that has a solution triple in the energy
version of `p.next`. -/
lemma splits (q : p.Near J F) : Splits p.cls p.cover p.φ J F p.μ := by
  intro x l
  obtain ⟨f,b,d⟩ := l.x
  obtain ⟨g,i,e⟩ := l.y
  let y : D.F2 := fun n => (f n,g n)
  let v : p.deck.F2 := fun k => upV (y k)
  have n : Part p.cls true y := ⟨b,i⟩
  have a : L2 p.support (x-v) := ⟨d,e⟩
  have m := h.decompose q n a
  change ∃ t Z, Part p.next true t ∧ Curve p.next true Z ∧
    Projects p.deck J F (v + (x-v) - (fun k => p.μ k • t k)) Z at m
  rwa [show v+(x-v)=x by abel] at m

/-- The projected Jacobi inverse preserves the class at the next angle. Under `p.Valid`, if the
coefficients `J`, `F` on `p.deck` are within `p.μ` of the leading ones (`p.Near J F`) and satisfy
the ordinary inverse bounds `Invertible p.deck J F`, then `Preserves p.next J F`: whenever the
force is in the energy version of `p.next`, all three slots of every solution of the projected
problem (`Projects`) are in the energy version of `p.next`. The proof iterates `Valid.splits`,
gaining the factor `p.μ` of negative rate in each round (`Splits.regular`). -/
theorem preserves (q : p.Near J F) (b : Invertible p.deck J F) :
    Preserves p.next J F := by
  obtain ⟨a,r,j⟩ := h.ratio
  exact (h.splits q).regular b j r

end Valid
end Symbol
end Phase

end
end BoussinesqWholePlane.Fiber
