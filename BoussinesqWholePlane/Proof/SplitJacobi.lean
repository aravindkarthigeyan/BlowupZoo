/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Extent

/-!
# Splitting the Jacobi equation at a new angle

This module formalizes Section 13 of the proof companion, "The new angle in the Jacobi equation"
(pages 58 to 61). When one more fast angle `z` is added to the parameter space, the linearized
momentum operator `𝓛_{F,C} V = Fᵀ (F V)ₜₜ - Cᵀ F V` acquires coefficients `F⋆ = F + z₁ Y₀ ⊗ n`
and `C⋆ = C + z₁ H₀ ⊗ n`. The module shows that the projected equation for `𝓛_{F⋆,C⋆}` splits
exactly into the old projected Jacobi equation and a scalar second order equation in the
transverse direction `ℓ = n^⊥`, up to a multiple of `n` that is a gradient to leading order, and
that the test field can be repaired so that it is exactly divergence-free for the new embedding.
An iteration then shows that the projected inverse preserves the enlarged class of fields.

## Conventions

* Fields are sequences indexed by `ℕ` over a `Deck D` (parameter spaces `D.P n`, times `D.T n`,
  embeddings `D.ι n` of the physical plane, period sets `D.Γ n`); "eventually" refers to the
  filter `m.along` of the horizon `m`. `Cost m a u` says that the real sequence `u` has order `a`
  on the level 19 scale, and `Broad m r` that the radii `r` are eventually positive with `r⁻¹` of
  finite order on the level 18 scale.
* `Order D η a f` says that there are radii `r` (`Broad`) and sizes `u` of order `a` such that
  eventually `f n` is `D.Γ n`-periodic with Gevrey multiplier bound `u n` at radius `r n` and,
  if `η = true`, also with the Gevrey energy bound. The flag `η = false` is the multiplier
  (coefficient) mode and `η = true` the energy mode.
* A `Triple` holds a quantity and its first two time derivatives; `jetMul`, `jetBy` and `actOn`
  are the Leibniz products of such triples, while `line`, `weight`, `shade` and `wave` below act
  slot by slot (their second factor is independent of time).
* In the last part the wavelength of the new angle is `δ` (the companion's `μ`), the slow
  derivative is normalized by `d` (the companion's `R_I⁻¹`), and `μ` with `μ * d = δ` is the
  companion's small ratio `ε`.

## Main definitions

* `Phase.Two`, `Phase.Tri` and the abbreviations `O2`, `O4`, `OB`, `OT`, `Part`, `Coef`, `Trio`,
  `Curve`, `Flow`, `L2`, `L4`, `LJ`, `LB`, `LT`: componentwise versions of `Order`, `InSpace` and
  `Local` for sequences of vectors, matrices and triples.
* `Phase.Projects`, `Phase.Invertible`, `Phase.Preserves`: solutions of the projected Jacobi
  problem along a deck, the hypotheses of the ordinary inverse, and preservation of a class.
* `Phase.Improves`, `Phase.Splits`: approximate right inverses with a small remaining force.
* `Split.star`, `Split.stress`, `Split.loadSide`, `Split.mixing`, `Split.old`, `Split.side`,
  `Split.excess`, `Split.potential`: the objects `F⋆`, `C⋆`, `l`, `m`, `g_o`, `b₁`, `E₁`, `π₁` of
  Sections 13.1 and 13.2.
* `Split.remedy`, `Split.residue`: the corrected test field `U` of (13.6) and the remaining force
  `E` of (13.8).

## Main results

* `Split.factorization`, `Split.Leading.balance`: the exact factorization of Section 13.2,
  ending in equation (13.4).
* `Split.repair`: the repaired field solves the new projected Jacobi problem with force changed
  by `μ` times `residue`, equation (13.8).
* `Phase.Improves.regular`, `Phase.Splits.regular`: an approximate right inverse with a small
  factor of negative order, together with the ordinary inverse bounds, gives a projected inverse
  that preserves the class (Section 13.4).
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

/-- `Two p v` says that the predicate `p` on sequences holds for both component sequences of the
sequence of pairs `v`: for `n ↦ (v n).1` and for `n ↦ (v n).2`. -/
structure Two {α : ℕ → Type} (p : ((i : ℕ) → α i) → Prop)
    (v : ∀ i, Duo (α i)) : Prop where
  /-- `p` holds for the sequence of first components. -/
  x : p (fun i => (v i).1)
  /-- `p` holds for the sequence of second components. -/
  y : p (fun i => (v i).2)

/-- `Tri p v` says that the predicate `p` on sequences holds for each of the three component
sequences of the sequence of triples `v` (a quantity and the slots of its first and second time
derivatives). -/
structure Tri {α : ℕ → Type} (p : ((i : ℕ) → α i) → Prop)
    (v : ∀ i, Triple (α i)) : Prop where
  /-- `p` holds for the sequence of first slots (the quantities themselves). -/
  a : p (fun i => (v i).1)
  /-- `p` holds for the sequence of second slots (the first time derivatives). -/
  b : p (fun i => (v i).2.1)
  /-- `p` holds for the sequence of third slots (the second time derivatives). -/
  c : p (fun i => (v i).2.2)

/-- Both components of the sequence of vector fields `x` have order `a` in mode `η` (`Order D η
a`): eventually periodic with Gevrey multiplier bounds of order `a`, and for `η = true` also energy
bounds of order `a`. -/
abbrev O2 (D : Deck m) (η : Bool) (a : ℝ) (x : D.F2) := Two (Order D η a) x
/-- All four entries of the sequence of matrix fields `x` have order `a` in the multiplier mode
(`Order D false a`). -/
abbrev O4 (D : Deck m) (a : ℝ) (x : D.F4) := Two (O2 D false a) x
/-- All six scalar components of the sequence of vector triples `x` (displacement, velocity,
acceleration) have order `a` in mode `η`. -/
abbrev OB (D : Deck m) (η : Bool) (a : ℝ) (x : D.J2) := Tri (O2 D η a) x
/-- All twelve entries of the sequence of matrix triples `x` have order `a` in the multiplier mode.
-/
abbrev OT (D : Deck m) (a : ℝ) (x : D.J4) := Tri (O4 D a) x
/-- Both components of the sequence of vector fields `x` belong to the class `C` in mode `η`
(`InSpace C η`). -/
abbrev Part (C : Space D) (η : Bool) (x : D.F2) := Two (InSpace C η) x
/-- All four entries of the sequence of matrix fields `x` belong to the class `C` in the multiplier
mode `η = false`. -/
abbrev Coef (C : Space D) (x : D.F4) := Two (Part C false) x
/-- All three slots of the sequence of scalar triples `x` belong to the class `C` in mode `η`. -/
abbrev Trio (C : Space D) (η : Bool) (x : D.J1) := Tri (InSpace C η) x
/-- All six scalar components of the sequence of vector triples `x` belong to the class `C` in mode
`η`. -/
abbrev Curve (C : Space D) (η : Bool) (x : D.J2) := Tri (Part C η) x
/-- All twelve entries of the sequence of matrix triples `x` belong to the class `C` in the
multiplier mode `η = false`. -/
abbrev Flow (C : Space D) (x : D.J4) := Tri (Coef C) x

/-- Both components of the sequence of vector fields `x` are localized for the cover `S` (`Local
S`): eventually periodic, supported in the sets of `S`, with time-weighted Gevrey bounds of order
`0`. -/
abbrev L2 (S : Cover D) (x : D.F2) := Two (Local S) x
/-- All four entries of the sequence of matrix fields `x` are localized for the cover `S`. -/
abbrev L4 (S : Cover D) (x : D.F4) := Two (L2 S) x
/-- All three slots of the sequence of scalar triples `x` are localized for the cover `S`. -/
abbrev LJ (S : Cover D) (x : D.J1) := Tri (Local S) x
/-- All six scalar components of the sequence of vector triples `x` are localized for the cover
`S`. -/
abbrev LB (S : Cover D) (x : D.J2) := Tri (L2 S) x
/-- All twelve entries of the sequence of matrix triples `x` are localized for the cover `S`. -/
abbrev LT (S : Cover D) (x : D.J4) := Tri (L4 S) x

variable {x t : D.F2} {F G L M : D.F4} {i j : D.J1} {X Y Z V : D.J2} {J K : D.J4}

/-- A sequence of vector fields in the class `C` in mode `η` has order `0` in mode `η`. -/
lemma Part.order (l : Part C η x) : O2 D η 0 x := ⟨l.x.order,l.y.order⟩
/-- A sequence of matrix fields in the class `C` has order `0` in the multiplier mode. -/
lemma Coef.order (l : Coef C F) : O4 D 0 F := ⟨l.x.order,l.y.order⟩
/-- A sequence of vector triples in the class `C` in mode `η` has order `0` in mode `η`, in all
three slots. -/
lemma Curve.order (l : Curve C η X) : OB D η 0 X := ⟨l.a.order,l.b.order,l.c.order⟩
/-- A sequence of matrix triples in the class `C` has order `0` in the multiplier mode, in all
three slots. -/
lemma Flow.order (l : Flow C J) : OT D 0 J := ⟨l.a.order,l.b.order,l.c.order⟩

/-- If the sequence of vector fields `x` has some order `a`, then eventually `x n` is invariant
under translation by the periods `D.Γ n`. -/
lemma O2.per (l : O2 D η a x) : ∀ᶠ n in m.along, Periods (D.Γ n) (x n) :=
  (l.x.recurring.and l.y.recurring).mono fun _ e => ⟨e.1,e.2⟩
/-- If the sequence of matrix fields `F` has some order `a`, then eventually all entries of `F n`
are invariant under translation by the periods `D.Γ n`. -/
lemma O4.per (l : O4 D a F) : ∀ᶠ n in m.along, PeriodicMat (D.Γ n) (F n) :=
  (l.x.per.and l.y.per).mono fun _ e => ⟨e.1,e.2⟩
/-- If the sequence of vector triples `X` has some order `a`, then eventually all three slots of `X
n` are invariant under translation by the periods `D.Γ n`. -/
lemma OB.per (l : OB D η a X) : ∀ᶠ n in m.along, Cyclic (D.Γ n) (X n) :=
  (l.a.per.and (l.b.per.and l.c.per)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩
/-- If the sequence of matrix triples `J` has some order `a`, then eventually all three slots of `J
n` are invariant under translation by the periods `D.Γ n`. -/
lemma OT.per (l : OT D a J) : ∀ᶠ n in m.along, CyclicMat (D.Γ n) (J n) :=
  (l.a.per.and (l.b.per.and l.c.per)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩
/-- If the sequence of vector fields `x` has some order `a`, then eventually both components of `x
n` are `C^∞` in the parameter. -/
lemma O2.reg (l : O2 D η a x) : ∀ᶠ n in m.along, Good (x n) :=
  (l.x.reg.and l.y.reg).mono fun _ e => ⟨e.1,e.2⟩
/-- If the sequence of vector triples `X` has some order `a`, then eventually all six scalar
components of `X n` are `C^∞` in the parameter. -/
lemma OB.reg (l : OB D η a X) : ∀ᶠ n in m.along, Nice (X n) :=
  (l.a.reg.and (l.b.reg.and l.c.reg)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩

/-- Energy bounds suffice for order in the energy mode: if `r` is a `Broad` sequence of radii, `u`
has order `a`, and eventually `x n` is `D.Γ n`-periodic with `VectorBound (D.ι n) (r n) (u n)`,
then `x` has order `a` in the mode `η = true`. -/
lemma O2.energy (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ n in m.along, Periods (D.Γ n) (x n) ∧ VectorBound (D.ι n) (r n) (u n) (x n)) :
    O2 D true a x :=
  ⟨Order.energy p k (h.mono fun _ y => ⟨y.1.x,y.2.x⟩),
    Order.energy p k (h.mono fun _ y => ⟨y.1.y,y.2.y⟩)⟩

/-- The version of `O2.energy` for vector triples: if `r` is `Broad`, `u` has order `a`, and
eventually `X n` is `D.Γ n`-periodic in all slots with `BodyEnergy (D.ι n) (r n) (u n)`, then `X`
has order `a` in the mode `η = true`. -/
lemma OB.energy (p : Broad m r) (k : Cost m a u)
    (h : ∀ᶠ n in m.along, Cyclic (D.Γ n) (X n) ∧ BodyEnergy (D.ι n) (r n) (u n) (X n)) :
    OB D true a X :=
  ⟨O2.energy p k (h.mono fun _ y => ⟨y.1.a,y.2.a⟩),
    O2.energy p k (h.mono fun _ y => ⟨y.1.b,y.2.b⟩),
    O2.energy p k (h.mono fun _ y => ⟨y.1.c,y.2.c⟩)⟩

/-- If `x` has order `a` in the energy mode, then one `Broad` sequence of radii `r` and one
sequence of sizes `u` of order `a` serve both components: eventually `VectorBound (D.ι n) (r n) (u
n) (x n)`. -/
lemma O2.both (l : O2 D true a x) :
    Gauge m a (fun n r u => VectorBound (D.ι n) r u (x n)) :=
  (Gauge.pair l.x l.y (Checks.flex _ _ _) (Checks.flex _ _ _)).map
    (Eventually.of_forall fun _ _ _ k => ⟨k.1.en rfl,k.2.en rfl⟩)

/-- If the sequence of vector triples `X` has some order `a` in the energy mode, then eventually `X
n` has a finite energy bound (`FiniteBody`), with one radius and one size for all three slots. -/
lemma OB.finite (l : OB D true a X) :
    ∀ᶠ n in m.along, FiniteBody (D.ι n) (X n) := by
  obtain ⟨r,u,h,_,p⟩ := l.a.both
  obtain ⟨s,v,k,_,q⟩ := l.b.both
  obtain ⟨t,w,j,_,e⟩ := l.c.both
  filter_upwards [p,q,e,(h.inf (k.inf j)).pos] with n i z y b
  refine ⟨min (r n) (min (s n) (t n)),max (u n) (max (v n) (w n)),?_⟩
  exact ⟨(i.shrink b (min_le_left _ _)).mono (le_max_left _ _),
    (z.shrink b ((min_le_right _ _).trans (min_le_left _ _))).mono
      ((le_max_left _ _).trans (le_max_right _ _)),
    (y.shrink b ((min_le_right _ _).trans (min_le_right _ _))).mono
      ((le_max_right _ _).trans (le_max_right _ _))⟩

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

/-- The zero sequence of vector fields has every order `a` in every mode `η`. -/
lemma O2.zero (D : Deck m) (η : Bool) (a : ℝ) : O2 D η a 0 :=
  ⟨Order.zero ..,Order.zero ..⟩
/-- The sum of two sequences of vector fields of order `a` in mode `η` has order `a` in mode `η`.
-/
lemma O2.add (l : O2 D η a x) (k : O2 D η a t) : O2 D η a (x+t) :=
  ⟨l.x.add k.x,l.y.add k.y⟩
/-- The difference of two sequences of vector fields of order `a` in mode `η` has order `a` in mode
`η`. -/
lemma O2.sub (l : O2 D η a x) (k : O2 D η a t) : O2 D η a (x-t) :=
  ⟨l.x.sub k.x,l.y.sub k.y⟩
/-- If `x` has order `a` in mode `η` and the real sequence `u` has order `b`, then `n ↦ u n • x n`
has order `b + a` in mode `η`. -/
lemma O2.smul (l : O2 D η a x) (k : Cost m b u) :
    O2 D η (b+a) (fun n => u n • x n) := ⟨l.x.smul k,l.y.smul k⟩
/-- Order may be increased: order `a` in mode `η` and `a ≤ b` give order `b` in mode `η`. -/
lemma O2.weaken (l : O2 D η a x) (k : a≤b) : O2 D η b x := ⟨l.x.weaken k,l.y.weaken k⟩
/-- Order depends only on eventual values: if `x` has order `a` in mode `η` and `x n = t n`
eventually, then `t` has order `a` in mode `η`. -/
lemma O2.congr (l : O2 D η a x) (k : ∀ᶠ i in m.along, x i = t i) : O2 D η a t :=
  ⟨l.x.congr (k.mono fun _ e => congrArg Prod.fst e),
    l.y.congr (k.mono fun _ e => congrArg Prod.snd e)⟩

/-- The difference of two sequences of vector triples of order `a` in mode `η` has order `a` in
mode `η`. -/
lemma OB.sub (l : OB D η a X) (k : OB D η a Y) : OB D η a (X-Y) :=
  ⟨l.a.sub k.a,l.b.sub k.b,l.c.sub k.c⟩
/-- If the sequence of vector triples `X` has order `a` in mode `η` and the real sequence `u` has
order `b`, then `n ↦ u n • X n` has order `b + a` in mode `η`. -/
lemma OB.smul (l : OB D η a X) (k : Cost m b u) :
    OB D η (b+a) (fun n => u n • X n) := ⟨l.a.smul k,l.b.smul k,l.c.smul k⟩
/-- Order of vector triples may be increased: order `a` in mode `η` and `a ≤ b` give order `b`. -/
lemma OB.weaken (l : OB D η a X) (k : a≤b) : OB D η b X :=
  ⟨l.a.weaken k,l.b.weaken k,l.c.weaken k⟩

/-- The zero sequence of vector fields belongs to every class `C` in every mode `η`. -/
lemma Part.zero (C : Space D) (η : Bool) : Part C η 0 :=
  ⟨InSpace.zero ..,InSpace.zero ..⟩
/-- The class `C` in mode `η` is closed under addition of sequences of vector fields. -/
lemma Part.add (l : Part C η x) (k : Part C η t) : Part C η (x+t) :=
  ⟨l.x.add k.x,l.y.add k.y⟩
/-- The class `C` in mode `η` is closed under negation of sequences of vector fields. -/
lemma Part.neg (l : Part C η x) : Part C η (-x) := ⟨l.x.neg,l.y.neg⟩
/-- The class `C` in mode `η` is closed under subtraction of sequences of vector fields. -/
lemma Part.sub (l : Part C η x) (k : Part C η t) : Part C η (x-t) :=
  ⟨l.x.sub k.x,l.y.sub k.y⟩
/-- The class `C` in mode `η` is closed under multiplication of a sequence of vector fields by a
real sequence `u` of order `0`. -/
lemma Part.scale (l : Part C η x) (k : Cost m 0 u) :
    Part C η (fun n => u n • x n) := ⟨l.x.scale k,l.y.scale k⟩
/-- A sequence of vector fields in the class `C` in any mode `η` belongs to `C` in the multiplier
mode `η = false`. -/
lemma Part.forget (l : Part C η x) : Part C false x := ⟨l.x.forget,l.y.forget⟩
/-- Membership in `C` depends only on eventual values: if `x` is in `C` in mode `η` and `x n = t n`
eventually, then `t` is in `C` in mode `η`. -/
lemma Part.congr (l : Part C η x) (k : ∀ᶠ i in m.along, x i = t i) : Part C η t :=
  ⟨l.x.congr (k.mono fun _ e => congrArg Prod.fst e),
    l.y.congr (k.mono fun _ e => congrArg Prod.snd e)⟩

/-- The zero sequence of vector triples belongs to every class `C` in every mode `η`. -/
lemma Curve.zero (C : Space D) (η : Bool) : Curve C η 0 :=
  ⟨Part.zero ..,Part.zero ..,Part.zero ..⟩
/-- The class `C` in mode `η` is closed under addition of sequences of vector triples. -/
lemma Curve.add (l : Curve C η X) (k : Curve C η Y) : Curve C η (X+Y) :=
  ⟨l.a.add k.a,l.b.add k.b,l.c.add k.c⟩
/-- The class `C` in mode `η` is closed under subtraction of sequences of vector triples. -/
lemma Curve.sub (l : Curve C η X) (k : Curve C η Y) : Curve C η (X-Y) :=
  ⟨l.a.sub k.a,l.b.sub k.b,l.c.sub k.c⟩
/-- The class `C` in mode `η` is closed under multiplication of a sequence of vector triples by a
real sequence `u` of order `0`. -/
lemma Curve.scale (l : Curve C η X) (k : Cost m 0 u) :
    Curve C η (fun n => u n • X n) := ⟨l.a.scale k,l.b.scale k,l.c.scale k⟩
/-- A sequence of vector triples in the class `C` in any mode `η` belongs to `C` in the multiplier
mode `η = false`. -/
lemma Curve.forget (l : Curve C η X) : Curve C false X :=
  ⟨l.a.forget,l.b.forget,l.c.forget⟩
/-- Membership of vector triples in `C` depends only on eventual values: if `X` is in `C` in mode
`η` and `X n = Y n` eventually, then `Y` is in `C` in mode `η`. -/
lemma Curve.congr (l : Curve C η X) (k : ∀ᶠ i in m.along, X i = Y i) : Curve C η Y :=
  ⟨l.a.congr (k.mono fun _ e => congrArg Prod.fst e),
   l.b.congr (k.mono fun _ e => congrArg (fun v => v.2.1) e),
   l.c.congr (k.mono fun _ e => congrArg (fun v => v.2.2) e)⟩

/-- The class is closed under approximation to arbitrary order: if for every real `a` there is a
sequence of vector fields `t` in `C` (mode `η`) such that `x - t` has order `a` in mode `η`, then
`x` is in `C` in mode `η`. -/
lemma Part.closed (l : ∀ a, ∃ t, Part C η t ∧ O2 D η a (x-t)) : Part C η x := by
  constructor <;> apply InSpace.close <;> intro a <;> obtain ⟨t,k,h⟩ := l a
  · exact ⟨_,k.x,h.x⟩
  exact ⟨_,k.y,h.y⟩

/-- The version of `Part.closed` for vector triples: if for every real `a` there is `Y` in `C`
(mode `η`) such that `X - Y` has order `a` in mode `η`, then `X` is in `C` in mode `η`. -/
lemma Curve.closed (l : ∀ a, ∃ Y, Curve C η Y ∧ OB D η a (X-Y)) : Curve C η X := by
  constructor <;> apply Part.closed <;> intro a <;> obtain ⟨Y,k,h⟩ := l a
  · exact ⟨_,k.a,h.a⟩
  · exact ⟨_,k.b,h.b⟩
  exact ⟨_,k.c,h.c⟩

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

/-- A choice principle along the horizon: if for eventually every `n` there is some `y : α n` with
`p n y` (each `α n` nonempty), then there is a sequence `y` with `p n (y n)` eventually. The values
at the exceptional indices are arbitrary and are never used. This is `Filter.skolem` specialized
to the index type `ℕ` and the filter `m.along`. -/
lemma select {α : ℕ → Type} [∀ n, Nonempty (α n)] {p : ∀ n, α n → Prop}
    (i : ∀ᶠ n in m.along, ∃ y, p n y) :
    ∃ y : ∀ n, α n, ∀ᶠ n in m.along, p n (y n) :=
  Filter.skolem.mp i

/-- `Projects D J M x X` says that eventually along the horizon the vector triple `X n` solves the
projected Jacobi two-point problem `Resolves (D.ι n) (D.ht n) (J n) (M n) (x n) (X n)` (coefficient
triple `J n = (F, Fₜ, Fₜₜ)`, matrix `M n` in the role of `C`, force `x n`) and has a finite energy
bound (`FiniteBody`). No uniformity in `n` is asserted. -/
def Projects (D : Deck m) (J : D.J4) (M : D.F4) (x : D.F2) (X : D.J2) :=
  ∀ᶠ n in m.along, Resolves (D.ι n) (D.ht n) (J n) (M n) (x n) (X n) ∧
    FiniteBody (D.ι n) (X n)

/-- Solutions of the projected Jacobi problem with the same coefficients subtract: if `X` solves it
for the force `x` and `Y` for the force `t`, then `X - Y` solves it for `x - t`. -/
lemma Projects.sub (l : Projects D J M x X) (k : Projects D J M t Y) :
    Projects D J M (x-t) (X-Y) :=
  (Eventually.and l k).mono fun _ q => ⟨q.1.1.sub q.2.1,q.1.2.sub q.2.2⟩

/-- Solutions of the projected Jacobi problem scale: if `X` solves it for the force `x`, then `n ↦
u n • X n` solves it for `n ↦ u n • x n`, for any real sequence `u`. -/
lemma Projects.scale (l : Projects D J M x X) (u : ℕ → ℝ) :
    Projects D J M (fun n => u n • x n) (fun n => u n • X n) :=
  Eventually.mono l fun _ q => ⟨q.1.scale _,q.2.scale _⟩

/-- Solutions of the projected Jacobi problem with the same coefficients add: if `X` solves it for
the force `x` and `Y` for the force `t`, then `X + Y` solves it for `x + t`. -/
lemma Projects.add (l : Projects D J M x X) (k : Projects D J M t Y) :
    Projects D J M (x+t) (X+Y) := by
  have h := l.sub (k.scale (fun _ => -1))
  simpa only [neg_smul,one_smul,← Pi.neg_def,sub_neg_eq_add] using h

/-- The hypotheses of the ordinary projected Jacobi inverse along the deck: there are a `Broad`
sequence of radii `r` and constants `K` of order `0` such that eventually `J n` and `M n` are `D.Γ
n`-periodic and `Stable (D.ι n) (r n) (K n) B (J n) (M n)` holds for some smallness parameter `B`.
This gives energy bounds for the inverse but does not yet assert that it preserves a class of
fields (see `Preserves`). -/
def Invertible (D : Deck m) (J : D.J4) (M : D.F4) : Prop :=
  ∃ r K, Broad m r ∧ Cost m 0 K ∧ ∀ᶠ n in m.along,
    CyclicMat (D.Γ n) (J n) ∧ PeriodicMat (D.Γ n) (M n) ∧
      ∃ B, Stable (D.ι n) (r n) (K n) B (J n) (M n)

namespace Invertible

/-- For an invertible pair `(J, M)` and a force `x` of order `a` in the energy mode, the data can
be put on common radii: there are `Broad` radii `r`, constants `K` of order `0` and sizes `u` of
order `a` such that eventually `J n`, `M n`, `x n` are periodic, `x n` has the energy bound
`VectorBound (D.ι n) (r n) (u n)`, and `Stable (D.ι n) (r n) (K n) B (J n) (M n)` holds for some
`B`. -/
lemma apply_to (i : Invertible D J M) (l : O2 D true a x) :
    ∃ r K u, Broad m r ∧ Cost m 0 K ∧ Cost m a u ∧ ∀ᶠ n in m.along,
      CyclicMat (D.Γ n) (J n) ∧ PeriodicMat (D.Γ n) (M n) ∧ Periods (D.Γ n) (x n) ∧
      VectorBound (D.ι n) (r n) (u n) (x n) ∧
      ∃ B, Stable (D.ι n) (r n) (K n) B (J n) (M n) := by
  obtain ⟨r,K,h,j,v⟩ := i
  obtain ⟨s,w,b,q,y⟩ := l.both
  refine ⟨_,K,w,h.inf b,j,q,?_⟩
  filter_upwards [v,l.per,y,(h.inf b).pos] with n t p g z
  obtain ⟨d,e,B,k⟩ := t
  exact ⟨d,e,p,g.shrink z (min_le_right _ _),B,k.shrink z (min_le_left _ _)⟩

/-- Existence for the ordinary inverse: if `(J, M)` is invertible and the force `x` has some order
`a` in the energy mode, then there is a sequence `X` that eventually solves the projected Jacobi
problem with force `x` and has finite energy (`Projects D J M x X`). -/
lemma solve (i : Invertible D J M) (l : O2 D true a x) :
    ∃ X, Projects D J M x X := by
  obtain ⟨r,K,u,_,_,_,v⟩ := i.apply_to l
  refine select (m:=m) (α:=fun n => Body (D.P n) (D.T n)) (p:=fun n Y =>
    Resolves (D.ι n) (D.ht n) (J n) (M n) (x n) Y ∧ FiniteBody (D.ι n) Y) ?_
  filter_upwards [v] with n t
  obtain ⟨_,_,_,k,_,h⟩ := t
  obtain ⟨X,y,b⟩ := Stable.invert h k
  exact ⟨X,y,_,_,b⟩

/-- The ordinary inverse maps energy order `a` to energy order `a`: if `(J, M)` is invertible, the
force `x` has order `a` in the energy mode, and `X` is any solution in the sense of `Projects D J M
x X`, then all three slots of `X` have order `a` in the energy mode. -/
lemma bound (i : Invertible D J M) (l : O2 D true a x)
    (k : Projects D J M x X) : OB D true a X := by
  obtain ⟨r,K,u,h,j,v,p⟩ := i.apply_to l
  have t : Cost m 0 (fun n => factor (K n)) := by unfold factor;gpoly
  refine OB.energy h (t.mul_left v) ?_
  filter_upwards [p,k] with n c e
  obtain ⟨d,f,g,q,_,w⟩ := c
  exact ⟨Stable.cyclic w q e.1 e.2 d f g,Stable.bound w q e.1 e.2⟩

end Invertible

/-- `Preserves C J M` says that the projected Jacobi inverse with coefficients `(J, M)` preserves
the class `C`: the ordinary inverse bounds hold, and every solution with force in `C` lies in `C`
together with its first two time derivatives. -/
structure Preserves (C : Space D) (J : D.J4) (M : D.F4) : Prop where
  /-- The hypotheses `Invertible D J M` of the ordinary inverse hold. -/
  invert : Invertible D J M
  /-- If the force `x` is in `C` in the energy mode and `X` solves the projected Jacobi problem for
  `x` (`Projects D J M x X`), then all three slots of `X` are in `C` in the energy mode. -/
  carry : ∀ {x X}, Part C true x → Projects D J M x X → Curve C true X

/-- For the largest class `whole D` (all sequences of order `0`), the ordinary inverse bounds alone
give preservation: `Invertible D J M` implies `Preserves (whole D) J M`. -/
lemma Preserves.whole (i : Invertible D J M) : Preserves (Phase.whole D) J M :=
  ⟨i,fun h k => i.bound (a:=0) h k⟩

/-- If the inverse preserves `C` and the force `x` is in `C` in the energy mode, then there is a
solution `X` of the projected Jacobi problem for `x` all of whose three slots are in `C` in the
energy mode. -/
lemma Preserves.solve (i : Preserves C J M) (l : Part C true x) :
    ∃ X, Projects D J M x X ∧ Curve C true X := by
  obtain ⟨X,y⟩ := i.invert.solve l.order
  exact ⟨X,y,i.carry l y⟩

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

/-- `Improves C J M u` is an approximate right inverse on a dense subclass, with a remaining force
that is the scalar sequence `u` times a member of the class: for every force `x` in `C` (energy
mode) and every real order `a` there are sequences `v`, `t`, `Y` such that `x - v` has order `a` in
the energy mode, `t` and all three slots of the vector triple `Y` are in `C` in the energy mode,
and `Y` solves the projected Jacobi problem (`Projects`) with coefficients `(J, M)` and force
`n ↦ v n - u n • t n`. -/
def Improves (C : Space D) (J : D.J4) (M : D.F4) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃x⦄, Part C true x → ∀ a : ℝ, ∃ v t Y,
    O2 D true a (x-v) ∧ Part C true t ∧ Curve C true Y ∧
      Projects D J M (v-(fun n => u n • t n)) Y

namespace Improves
variable (p : Improves C J M u) (q : Invertible D J M) (small : Cost m a u)
include p q small

/-- Iteration of the approximate inverse. Assume `Improves C J M u`, `Invertible D J M` and that
`u` has order `a < 0`. Then for every `k : ℕ` and every force `x` in `C` (energy mode) there are
`t` and `Y` with `x - t` of order `k * a` in the energy mode, `Y` in `C`, and `Y` an exact solution
of the projected Jacobi problem with force `t`. -/
lemma iterate (h : a<0) (k : ℕ) :
    ∀ ⦃x⦄, Part C true x → ∃ t Y, O2 D true (k*a) (x-t) ∧
      Curve C true Y ∧ Projects D J M t Y := by
  induction k with
  | zero =>
    intro x l
    obtain ⟨X,k⟩ := q.solve l.order
    exact ⟨x-x,X-X,by simpa only [sub_self,sub_zero,Nat.cast_zero,zero_mul] using l.order,
      by rw [sub_self];exact Curve.zero ..,k.sub k⟩
  | succ k ih =>
    intro x l
    obtain ⟨v,t,Y,d,e,r,s⟩ := p l (((k:ℝ)+1)*a)
    obtain ⟨w,Z,f,g,j⟩ := ih e
    have y := s.add (j.scale u)
    refine ⟨_,_,?_,r.add (g.scale (small.weaken h.le)),y⟩
    have z := (f.smul small).weaken (by linarith : a+k*a ≤ ((k:ℝ)+1)*a)
    rw [Nat.cast_succ]
    apply (d.add z).congr
    apply Eventually.of_forall
    intro n
    simp only [Pi.add_apply,Pi.sub_apply,smul_sub]
    abel

/-- An approximate right inverse with a small factor gives preservation of the class: if `Improves
C J M u`, `Invertible D J M` and `u` has order `a < 0`, then `Preserves C J M`. The proof applies
`iterate` with `k * a` below a requested order, bounds the difference of the exact solutions by
`Invertible.bound`, and uses closure of `C` under approximation (companion Section 13.4). -/
theorem regular (h : a<0) : Preserves C J M := by
  refine ⟨q,?_⟩
  intro x X l r
  apply Curve.closed
  intro b
  obtain ⟨k,y⟩ := exists_nat_gt ((-b)/(-a))
  have z : (k:ℝ)*a ≤ b := by
    rw [div_lt_iff₀ (neg_pos.mpr h)] at y
    linarith
  obtain ⟨v,Y,d,e,s⟩ := p.iterate q small h k l
  exact ⟨Y,e,q.bound (d.weaken z) (r.sub s)⟩

end Improves

/-- `Splits C S φ J M u` is the approximate right inverse on exact sums of old and fast fields,
with no approximation error: for every sequence of vector fields `x` on the extended deck
`D.push φ` whose
components are each the lift of a member of `C` plus a field localized for the cover `S.push φ`
(`Clean C S φ true`), there are `t` and `Y` in the extended class `raised C S φ` (energy mode) such
that `Y` solves the projected Jacobi problem on `D.push φ` with coefficients `(J, M)` and force
`x - u • t`. -/
def Splits (C : Space D) (S : Cover D) (φ : ℕ → Hom Plane ℝ)
    (J : (D.push φ).J4) (M : (D.push φ).F4) (u : ℕ → ℝ) : Prop :=
  ∀ ⦃x⦄, Two (Clean C S φ true) x → ∃ t Y,
    Part (raised C S φ) true t ∧ Curve (raised C S φ) true Y ∧
      Projects (D.push φ) J M (x-(fun n => u n • t n)) Y

/-- Splitting exact sums suffices: `Splits C S φ J M u` implies `Improves (raised C S φ) J M u`,
because every member of `raised C S φ` is approximated to arbitrary order by fields satisfying
`Clean C S φ true`. -/
lemma Splits.improves {J : (D.push φ).J4} {M : (D.push φ).F4}
    (l : Splits C S φ J M u) : Improves (raised C S φ) J M u := by
  intro x p a
  obtain ⟨v,t⟩ := p
  change Approx _ _ (Clean C S φ true) _ at v t
  obtain ⟨v',i,e⟩ := v a
  obtain ⟨t',j,f⟩ := t a
  let w : (D.push φ).F2 := fun n => (v' n,t' n)
  obtain ⟨z,Y,h,k,y⟩ := l (x:=w) ⟨i,j⟩
  exact ⟨w,z,Y,⟨e,f⟩,h,k,y⟩

/-- Preservation of the extended class: if `Splits C S φ J M u` holds, `(J, M)` satisfies the
ordinary inverse hypotheses on the extended deck `D.push φ`, and `u` has order `a < 0`, then the
projected Jacobi inverse with coefficients `(J, M)` preserves `raised C S φ`. -/
theorem Splits.regular {J : (D.push φ).J4} {M : (D.push φ).F4}
    (l : Splits C S φ J M u) (q : Invertible (D.push φ) J M)
    (k : Cost m a u) (h : a<0) : Preserves (raised C S φ) J M :=
  l.improves.regular q k h

end Phase

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Split
variable {R : Type*} [CommRing R]
  {J : Triple (Quad R)} {C : Quad R} {Y V X Z : Triple (Duo R)}
  {n l v f : Duo R} {a c w : Triple R} {z h α b : R}

/-- The triple of dot products `(n · V, n · V', n · V'')` of the fixed vector `n` with the three
slots of the vector triple `V`. -/
def jdot (n : Duo R) (V : Triple (Duo R)) := on3 (pair n) V
/-- The vector triple `(a l, a' l, a'' l)`: each slot of the scalar triple `a` times the fixed
vector `l`. -/
def line (l : Duo R) (a : Triple R) := on3 (fun d => byScalar d l) a
/-- The scalar triple `(z a, z a', z a'')`: each slot of `a` multiplied by `z` (no Leibniz terms,
`z` is treated as independent of time). -/
def weight (z : R) (a : Triple R) := on3 (z * ·) a
/-- The vector triple `(z Y, z Y', z Y'')`: each slot of `Y` multiplied by the scalar `z` (no
Leibniz terms, `z` is treated as independent of time). -/
def shade (z : R) (Y : Triple (Duo R)) := on3 (byScalar z) Y
/-- The matrix triple `(Y ⊗ n, Y' ⊗ n, Y'' ⊗ n)` of outer products of the slots of `Y` with the
fixed vector `n`. -/
def wave (n : Duo R) (Y : Triple (Duo R)) := on3 (fun x => outer x n) Y
/-- The Jacobi expression `Fᵀ (F V)ₜₜ - Cᵀ F V` over a commutative ring, where `J = (F, Fₜ, Fₜₜ)`
and `V = (V, Vₜ, Vₜₜ)` are triples and `(F V)ₜₜ` is expanded by the Leibniz rule (`jac`). For
fields it is the operator `linear J C V`. -/
def jacobian (J : Triple (Quad R)) (C : Quad R) (V : Triple (Duo R)) :=
  jac J.1 J.2.1 J.2.2 C V.1 V.2.1 V.2.2

/-- Adding a multiple of `n^⊥` does not change the component along `n`: `jdot n (V + line (perp n)
w) = jdot n V`, in all three slots. -/
lemma jdot_shift (n : Duo R) (V : Triple (Duo R)) (w : Triple R) :
    jdot n (V + line (perp n) w) = jdot n V := by
  simp only [jdot,on3,line,Prod.fst_add,Prod.snd_add,pair_plus,pair_byScalar,
    pair_perp,mul_zero,add_zero]

/-- The Leibniz action `actOn J` of a matrix triple is additive in the vector triple: `actOn J (V +
X) = actOn J V + actOn J X`. -/
lemma act_sum (J : Triple (Quad R)) (V X : Triple (Duo R)) :
    actOn J (V+X) = actOn J V + actOn J X := by
  apply Prod.ext
  · exact times_add _ _ _
  apply Prod.ext <;> simp only [actOn,acc,Prod.fst_add,Prod.snd_add,times_add] <;> abel

/-- The Leibniz action is additive in the matrix triple: `actOn (J + K) V = actOn J V + actOn K V`.
-/
lemma act_join (J K : Triple (Quad R)) (V : Triple (Duo R)) :
    actOn (J+K) V = actOn J V + actOn K V := by
  apply Prod.ext
  · exact add_times _ _ _
  apply Prod.ext <;> simp only [actOn,acc,Prod.fst_add,Prod.snd_add,add_times] <;> abel

/-- For a fixed vector `l` and a scalar triple `a`, the triple of `F (a l)` is the Leibniz product
of `a` with the triple `arm J l = (F l, Fₜ l, Fₜₜ l)`: `actOn J (line l a) = jetBy a (arm J l)`. -/
lemma act_line (J : Triple (Quad R)) (l : Duo R) (a : Triple R) :
    actOn J (line l a) = jetBy a (arm J l) := by
  apply Prod.ext
  · exact times_byScalar _ _ _
  apply Prod.ext
  · rw [jetBy_d]
    simp only [line,actOn,arm,on3,times_byScalar,add_comm]
  rw [jetBy_dd]
  simp only [line,actOn,arm,on3,acc,times_byScalar,two_mul,add_byScalar]
  abel

/-- The triple of `(Y ⊗ n) V = (n · V) Y`, with all Leibniz terms: `actOn (wave n Y) V = jetBy
(jdot n V) Y`. -/
lemma act_wave (V Y : Triple (Duo R)) (n : Duo R) :
    actOn (wave n Y) V = jetBy (jdot n V) Y := by
  apply Prod.ext
  · exact times_outer _ _ _
  apply Prod.ext
  · rw [jetBy_d]
    simp only [actOn,wave,jdot,on3,times_outer,add_comm]
  rw [jetBy_dd]
  simp only [actOn,wave,jdot,on3,acc,times_outer,two_mul,add_byScalar]
  abel

end Split

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Split
variable {R : Type*} [CommRing R]
  {J : Triple (Quad R)} {C : Quad R} {Y V X Z : Triple (Duo R)}
  {n l v f : Duo R} {a c w : Triple R} {z h α b : R}

/-- Associativity of the scalar products of triples with a time-independent factor `z`: `jetBy a
(shade z (jetBy c Y)) = jetBy (weight z (jetMul c a)) Y`, i.e. the triples of `a (z (c Y))` and of
`(z c a) Y` agree. -/
lemma by_assoc (a c : Triple R) (z : R) (Y : Triple (Duo R)) :
    jetBy a (shade z (jetBy c Y)) = jetBy (weight z (jetMul c a)) Y := by
  apply Prod.ext
  · apply Prod.ext <;>
      simp only [jetBy,rows,parallel,acrossRow,shade,weight,on3,jetMul,byScalar] <;> ring
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [jetBy,rows,parallel,acrossRow,shade,weight,on3,jetMul,byScalar] <;> ring

/-- The Leibniz product `jetBy` is subtractive in the scalar triple: `jetBy (a - c) Y = jetBy a Y -
jetBy c Y`. -/
lemma by_sub (a c : Triple R) (Y : Triple (Duo R)) :
    jetBy (a-c) Y = jetBy a Y - jetBy c Y := by
  apply Prod.ext
  · exact sub_byScalar _ _ _
  apply Prod.ext
  · simp only [jetBy_d,Prod.fst_sub,Prod.snd_sub,sub_byScalar];abel
  simp only [jetBy_dd,Prod.fst_sub,Prod.snd_sub,mul_sub,sub_byScalar]
  abel

/-- The Leibniz triple of the scalar `c (n · V)`: `offset c n V = jetMul c (jdot n V)`. -/
def offset (c : Triple R) (n : Duo R) (V : Triple (Duo R)) := jetMul c (jdot n V)
/-- The vector triple `V` shifted along `n^⊥` by the scalar triple `w`: `V + line (perp n) w`, with
slots `V + w n^⊥`, `V' + w' n^⊥`, `V'' + w'' n^⊥`. -/
def shifted (n : Duo R) (V : Triple (Duo R)) (w : Triple R) :=
  V + line (perp n) w

/-- The identity (13.3) of the companion with all time derivatives. For `F⋆ = F + z Y₀ ⊗ n` with
`Y₀ = c F n^⊥` (as triples `J + wave n (shade z (jetBy c (arm J (perp n))))`) and
`U₀ = V + n^⊥ (a - z c (n · V))`, one has `F⋆ U₀ = F V + (F n^⊥) a` in all three slots. -/
lemma act_shift (J : Triple (Quad R)) (V : Triple (Duo R)) (n : Duo R)
    (z : R) (c a : Triple R) :
    actOn (J + wave n (shade z (jetBy c (arm J (perp n)))))
      (shifted n V (a - weight z (offset c n V))) =
      actOn J V + jetBy a (arm J (perp n)) := by
  rw [shifted,act_join,act_wave,jdot_shift,act_sum,act_line,by_assoc,by_sub,offset]
  abel

/-- The Jacobi expression in terms of the Leibniz action: `jacobian J C V` is `Fᵀ` applied to the
third slot of `actOn J V` minus `Cᵀ` applied to its first slot (definitional). -/
lemma jac_as (J : Triple (Quad R)) (C : Quad R) (V : Triple (Duo R)) :
    jacobian J C V = times (turn J.1) (actOn J V).2.2 - times (turn C) (actOn J V).1 := rfl

/-- The scalar `Y₀ · (F V)ₜₜ - v · (F V)`, where `Y₀ = Y.1` and `(F V)`, `(F V)ₜₜ` are the first
and third slots of `actOn J V`. With `v = H₀` this is `J(V)` of companion Section 13.2. -/
def spill (J : Triple (Quad R)) (Y : Triple (Duo R)) (v : Duo R)
    (V : Triple (Duo R)) :=
  pair Y.1 (actOn J V).2.2 - pair v (actOn J V).1

/-- Effect of rank one changes of the two matrices: for matrices `F`, `C`, vectors `n`, `y`, `v`,
`x`, `t` and a scalar `z`, `(F + z y ⊗ n)ᵀ t - (C + z v ⊗ n)ᵀ x = Fᵀ t - Cᵀ x + z (y · t - v · x)
n`. -/
lemma addition (F C : Quad R) (n y v x t : Duo R) (z : R) :
    times (turn (F+outer (byScalar z y) n)) t -
    times (turn (C+outer (byScalar z v) n)) x =
    times (turn F) t - times (turn C) x +
      byScalar (z*(pair y t-pair v x)) n := by
  rw [turn_add,turn_add,outer_turn,outer_turn,add_times,add_times,times_outer,times_outer,
    byScalar_pair,byScalar_pair,mul_sub,sub_byScalar]
  abel

end Split

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Split
variable {R : Type*} [CommRing R]
  {J : Triple (Quad R)} {C : Quad R} {Y V X Z : Triple (Duo R)}
  {n l v f : Duo R} {a c w : Triple R} {z h α b : R}

/-- The pairing against `(Y₀, v)` sees only the `l`-component of the traction. If `Y.1 = c.1 (F l)`
and `l · (Fᵀ v - Cᵀ Y.1) = 0`, then for every scalar triple `w` and vector triple `W` with `W.1 = F
l`, the Leibniz product `A = jetBy w W` satisfies `Y.1 · A'' - v · A = c.1 * (l · (Fᵀ A'' - Cᵀ
A))`, where `A` and `A''` are its first and third slots. -/
lemma spill_side {F : Quad R} {Y : Triple (Duo R)}
    (e : Y.1 = byScalar c.1 (times F l))
    (p : pair l (times (turn F) v - times (turn C) Y.1) = 0)
    (w : Triple R) (W : Triple (Duo R)) (q : W.1 = times F l) :
    pair Y.1 (jetBy w W).2.2 - pair v (jetBy w W).1 =
      c.1 * pair l (times (turn F) (jetBy w W).2.2 -
        times (turn C) (jetBy w W).1) := by
  rw [pair_minus,←times_pair,←times_pair,e,pair_byScalar] at p
  change pair _ _ - pair v (byScalar w.1 W.1) =
    _ * pair l (times _ _ - times _ (byScalar w.1 W.1))
  rw [e,pair_minus,←times_pair,←times_pair,byScalar_pair,pair_byScalar,
    pair_byScalar,q,pair_comm v]
  linear_combination -w.1 * p

/-- The transverse scalar equation. If `Fₜₜ l - C l = (0, -b)`, then for every scalar triple `w =
(w, w', w'')` the `l`-component of the Jacobi expression of `w l` is a second order expression in
`w`: `l · jacobian J C (line l w) = p₀ w + p₁ w' + p₂ w''` with `(p₀, p₁, p₂) = polar (arm J l) b`.
-/
lemma side_ode (e : times J.2.2 l - times C l = (0,-b)) (w : Triple R) :
    pair l (jacobian J C (line l w)) =
      (polar (arm J l) b).1*w.1+(polar (arm J l) b).2.1*w.2.1+
        (polar (arm J l) b).2.2*w.2.2 := by
  rw [jac_as,act_line]
  have j := axial_force (W:=arm J l) (F:=J.1) rfl e w 0
  rw [mul_zero,sub_zero,traction,show ((0,0):Duo R)=0 from rfl,sub_zero] at j
  exact j

/-- The exact factorization over a commutative ring (companion Section 13.2). Let `Y = jetBy c (arm
J (perp n))` and assume `n^⊥ · (Fᵀ v - Cᵀ Y.1) = 0`. Then for all `V`, `a`, `z`, with `F⋆ = J +
wave n (shade z Y)`, `C⋆ = C + z v ⊗ n` and `U₀ = V + n^⊥ (a - z c (n · V))`: `jacobian F⋆ C⋆ U₀ =
jacobian J C V + jacobian J C (line (perp n) a) + z (spill J Y v V + c.1 * (n^⊥ · jacobian J C
(line (perp n) a))) n`. -/
lemma factorization
    (e : Y = jetBy c (arm J (perp n)))
    (p : pair (perp n) (times (turn J.1) v - times (turn C) Y.1) = 0)
    (V : Triple (Duo R)) (a : Triple R) (z : R) :
    jacobian (J + wave n (shade z Y)) (C+outer (byScalar z v) n)
      (shifted n V (a - weight z (offset c n V))) =
    jacobian J C V + jacobian J C (line (perp n) a) +
      byScalar (z*(spill J Y v V + c.1*pair (perp n) (jacobian J C (line (perp n) a)))) n := by
  have k := spill_side (c:=c) (congrArg Prod.fst e) p a (arm J (perp n)) rfl
  have u := act_shift J V n z c a
  rw [←e] at u
  rw [jac_as,u]
  rw [jac_as,jac_as,act_line]
  simp only [Prod.fst_add,Prod.snd_add,wave,shade,on3]
  rw [addition,pair_plus,pair_plus,add_sub_add_comm,k,times_add,times_add,add_sub_add_comm]
  rfl

end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

/-- The new coefficient triple `F⋆ = F + u Y ⊗ n` on `P × ℝ`: the lift of `J` plus, slot by slot,
the outer product of `u` times the lifted slot of `Y` with the constant vector `n`. Here `u` is a
field on `P × ℝ` (the companion's `z₁`) multiplying each slot without Leibniz terms. -/
def star (J : Tensor P T) (Y : Body P T) (n : Plane) (u : Field (P × ℝ) T) :=
  flowHat (upT J) (veil u (upB Y)) n
/-- The new matrix `C⋆ = C + u x ⊗ n` on `P × ℝ`: the lift of `C` plus the outer product of `u`
times the lifted vector field `x` with the constant vector `n`. -/
def stress (C : Mat P T) (x : Vec P T) (n : Plane) (u : Field (P × ℝ) T) :=
  netHat (upM C) (byScalar u (upV x)) n
/-- The transverse load `l = n^⊥ · ξ°`: the component along `n^⊥` of the oscillatory part (in the
new angle) of the vector field `ξ` on `P × ℝ`. -/
def loadSide (n : Plane) (ξ : Vec (P × ℝ) T) :=
  pair (perp (face n)) (oscV ξ)
/-- The product `m = u l` of the field `u` with the transverse load `loadSide n ξ`. -/
def mixing (n : Plane) (u : Field (P × ℝ) T) (ξ : Vec (P × ℝ) T) :=
  u * loadSide n ξ
/-- The force of the old projected equation (13.2): `g_o = x + mean ξ - (c.1 * mean (u l)) n`, a
vector field on `P`, where `mean` is the average over one period of the new angle and `l = loadSide
n ξ`. -/
def old (n : Plane) (c : Jet P T) (u : Field (P × ℝ) T) (x : Vec P T) (ξ : Vec (P × ℝ) T) :=
  x + meanV ξ - byScalar (c.1 * mean (mixing n u ξ)) (face n)
/-- The corrected transverse amplitude `b₁ = i - u c (n · V)` as a triple on `P × ℝ`: each slot of
`i` minus `u` times the lift of the corresponding slot of `offset c (face n) V`, the Leibniz triple
of `c (n · V)`. -/
def side (n : Plane) (c : Jet P T) (u : Field (P × ℝ) T) (V : Body P T) (i : Jet (P × ℝ) T) :=
  i - mark u (upJ (offset c (face n) V))
/-- The vector `E₁ = 𝓛 (i n^⊥) - ξ°` on `P × ℝ`: the lifted operator `linear (upT J) (upM C)`
applied to `line (perp (face n)) i`, minus the oscillatory part of `ξ`. -/
def excess (J : Tensor P T) (C : Mat P T) (n : Plane) (ξ : Vec (P × ℝ) T) (i : Jet (P × ℝ) T) :=
  linear (upT J) (upM C) (line (perp (face n)) i) - oscV ξ
/-- The coefficient of `ξ` along `n`: `(n · ξ) / |n|²`, with `|n|² = n₁² + n₂²`. -/
def normalPart (n : Plane) (ξ : Vec (P × ℝ) T) :=
  lit ((pair n n)⁻¹) * pair (face n) ξ
/-- The potential coefficient `π₁` of (13.4): `normalPart n E₁ + u * up (spill J Y y V) + up c.1 *
osc (u l)`, with `E₁ = excess J C n ξ i` and `u l = mixing n u ξ`. -/
def potential (J : Tensor P T) (C : Mat P T) (n : Plane) (c : Jet P T)
    (Y : Body P T) (y : Vec P T) (u : Field (P × ℝ) T) (ξ : Vec (P × ℝ) T)
    (V : Body P T) (i : Jet (P × ℝ) T) :=
  normalPart n (excess J C n ξ i) + u * up (spill J Y y V) + up c.1 * osc (mixing n u ξ)

/-- `Leading J C n c Y y a` collects the algebraic relations between the old coefficients `(J, C)`,
the covector `n`, the amplitude triple `c`, the vector triple `Y` (the companion's `Y₀`), the
vector `y` (its `H₀`) and the coefficient triple `a` of the transverse scalar equation that make
the factorization work. -/
structure Leading (J : Tensor P T) (C : Mat P T) (n : Plane) (c : Jet P T)
    (Y : Body P T) (y : Vec P T) (a : Jet P T) : Prop where
  /-- `Y` is the Leibniz product of the scalar triple `c` with `branch J n = (F n^⊥, Fₜ n^⊥, Fₜₜ
  n^⊥)`. -/
  curve : Y = jetBy c (branch J n)
  /-- The traction `Fᵀ y - Cᵀ Y.1` has no component along `n^⊥`. -/
  normal : pair (perp (face n)) (times (turn J.1) y - times (turn C) Y.1) = 0
  /-- For every scalar triple `i` on `P × ℝ`, the `n^⊥`-component of the lifted operator applied to
  `i n^⊥` is the scalar second order expression `ode (upJ a) i = a₀ i + a₁ i' + a₂ i''`. -/
  side_eq : ∀ i : Jet (P × ℝ) T,
    pair (perp (face n)) (linear (upT J) (upM C) (line (perp (face n)) i)) = ode (upJ a) i

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A tone built on the branch `F n^⊥` gives the leading relations. If `tangent J C x` holds
(`Fₜₜ - C` has rows `0` and `x`), `m.y = jetBy m.c (branch J n)` and
`Fᵀ (net m.heat m.y) - Cᵀ m.y.1` equals the scalar field `m.force` times the constant vector `n`,
then `Leading J C n m.c m.y (net m.heat m.y) (pitchJet J x n)`; here `net m.heat m.y` is
`m.y'' - (0, m.heat)` and `pitchJet J x n = polar (branch J n) (-(x · n^⊥))`. -/
lemma of_chord (d : tangent J C x) (m : Tone P T)
    (h : m.y = jetBy m.c (branch J n))
    (k : times (turn J.1) (net m.heat m.y) - times (turn C) m.y.1 =
      byScalar m.force (face n)) :
    Leading J C n m.c m.y (net m.heat m.y) (pitchJet J x n) := by
  refine ⟨h,?_,?_⟩
  · rw [k,pair_byScalar,perp_pair,mul_zero]
  intro i
  have q : times J.2.2 (perp (face n)) - times C (perp (face n)) = (0,-pitch x n) := by
    rw [pitch,neg_neg]
    exact d.axis _
  exact side_ode (J:=upT J) (C:=upM C) (l:=perp (face n)) (b:=up (pitch x n))
    (congrArg upV q) i

end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Under `Leading`, if `n ≠ 0` and the scalar triple `i` solves the transverse equation `ode (upJ
a) i = loadSide n ξ`, then `E₁ = excess J C n ξ i` is parallel to `n`: it equals `normalPart n E₁`
times `n`. -/
lemma Leading.axial (d : Leading J C n c Y y a) (k : n ≠ 0)
    (s : ode (upJ a) i = loadSide n ξ) :
    excess J C n ξ i = byScalar (normalPart n (excess J C n ξ i)) (face n) := by
  apply Fiber.axial (inv_face k)
  rw [excess,pair_minus,d.side_eq]
  exact sub_eq_zero.mpr s

/-- The factorization for fields on `P × ℝ`. Under `Leading`, if `ode (upJ a) i = loadSide n ξ`,
then for every field `u` and vector triple `V` on `P`, with `F⋆ = star J Y n u`,
`C⋆ = stress C y n u` and `U₀ = upB V + line (perp (face n)) (side n c u V i)`, the vector
`linear F⋆ C⋆ U₀` equals `upV (linear J C V) + linear (upT J) (upM C) (line (perp (face n)) i)`
plus `u * (up (spill J Y y V) + up c.1 * loadSide n ξ)` times `n`. -/
lemma Leading.factor (d : Leading J C n c Y y a) (s : ode (upJ a) i = loadSide n ξ)
    (u : Field (P × ℝ) T) (V : Body P T) :
    linear (star J Y n u) (stress C y n u)
      (upB V + line (perp (face n)) (side n c u V i)) =
    upV (linear J C V) + linear (upT J) (upM C) (line (perp (face n)) i) +
      byScalar (u*(up (spill J Y y V) + up c.1 * loadSide n ξ)) (face n) := by
  rw [←s,←d.side_eq]
  have j : pair (perp (face n)) (times (turn (upM J.1)) (upV y) -
    times (turn (upM C)) (upV Y.1)) = 0 := congrArg up d.normal
  exact factorization (J:=upT J) (C:=upM C) (n:=face n) (c:=upJ c)
    (Y:=upB Y) (congrArg upB d.curve) j (upB V) i u

/-- Equation (13.4) of the companion. Under `Leading`, if `n ≠ 0` and `ode (upJ a) i = loadSide n
ξ`, then for every field `u`, vector triple `V` and vector field `x` on `P`: `linear F⋆ C⋆ U₀ -
(upV x + ξ) = upV (linear J C V - old n c u x ξ) + (potential J C n c Y y u ξ V i) n`, with `F⋆`,
`C⋆`, `U₀` as in `Leading.factor`. The new residual is the lift of the old residual plus a multiple
of `n`. -/
lemma Leading.balance (d : Leading J C n c Y y a) (k : n ≠ 0)
    (s : ode (upJ a) i = loadSide n ξ) (u : Field (P × ℝ) T) (V : Body P T) (x : Vec P T) :
    linear (star J Y n u) (stress C y n u)
      (upB V + line (perp (face n)) (side n c u V i)) - (upV x + ξ) =
    upV (linear J C V - old n c u x ξ) +
      byScalar (potential J C n c Y y u ξ V i) (face n) := by
  rw [d.factor s,potential,add_byScalar,add_byScalar,←d.axial k s]
  let p := up (spill J Y y V)
  let Z := up (mean (mixing n u ξ))
  let A := linear (upT J) (upM C) (line (perp (face n)) i)
  have w : u*(p+up c.1*loadSide n ξ) = u*p + up c.1*(mixing n u ξ-Z) + up c.1*Z := by
    unfold mixing
    ring
  rw [w,add_byScalar,add_byScalar]
  change upV (linear J C V) + A + _ - (upV x + ξ) =
    (upV (linear J C V) - (upV x + upV (meanV ξ) - byScalar (up c.1*Z) (face n))) +
    ((A - (ξ-upV (meanV ξ)) + byScalar (u*p) (face n)) +
      byScalar (up c.1*(mixing n u ξ-Z)) (face n))
  abel

end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

/-- `Flat u` says that the field `u` on `P × ℝ` is continuous and has zero mean over one period of
the new angle. -/
structure Flat (u : Field (P × ℝ) T) : Prop where
  /-- `u` is continuous as a map from `P × ℝ` to continuous functions of time. -/
  cont : Continuous u
  /-- The average `∫₀¹ u (p, s) ds` over the new angle vanishes for every `p`. -/
  mean : Fiber.mean u = 0

/-- Both components of the vector field `x` on `P × ℝ` are continuous with zero mean in the new
angle. -/
abbrev FlatV (x : Vec (P × ℝ) T) := Both Flat x
/-- All six scalar components of the vector triple `X` on `P × ℝ` are continuous with zero mean in
the new angle. -/
abbrev FlatB (X : Body (P × ℝ) T) := Three FlatV X

namespace Flat
section
omit [NormedSpace ℝ P]
/-- The oscillatory part `osc u = u - up (mean u)` of a continuous field `u` is `Flat`. -/
lemma osc (h : Continuous u) : Flat (Fiber.osc u) := by
  refine ⟨cont_osc h,?_⟩
  rw [Fiber.osc,
    mean_sub h (show Continuous (up (Fiber.mean u)) from (cont_mean h).comp continuous_fst),
    mean_up,sub_self]

/-- The sum of two `Flat` fields is `Flat`. -/
lemma add (r : Flat u) (s : Flat v) : Flat (u+v) :=
  ⟨r.cont.add s.cont,by rw [mean_add r.cont s.cont,r.mean,s.mean,zero_add]⟩

/-- The difference of two `Flat` fields is `Flat`. -/
lemma sub (r : Flat u) (s : Flat v) : Flat (u-v) :=
  ⟨r.cont.sub s.cont,by rw [mean_sub r.cont s.cont,r.mean,s.mean,sub_self]⟩

end
/-- The product of the lift `up f` of a smooth field `f` on `P` with a `Flat` field `u` is `Flat`.
-/
lemma mul (r : Flat u) (s : Reg f) : Flat (up f * u) :=
  ⟨s.up.continuous.mul r.cont,by rw [mean_mul_left _ r.cont,r.mean,mul_zero]⟩

/-- The product of a `Flat` field `u` with the lift `up f` of a smooth field `f` on `P` is `Flat`.
-/
lemma mul' (r : Flat u) (s : Reg f) : Flat (u * up f) := by
  rw [mul_comm];exact r.mul s

/-- For a `Flat` field `u` and a smooth vector field `x` on `P`, both components of `u` times the
lift of `x` are `Flat`. -/
lemma times (r : Flat u) (s : Good x) : FlatV (byScalar u (upV x)) :=
  ⟨r.mul' s.x,r.mul' s.y⟩

end Flat

omit [NormedSpace ℝ P] in
/-- The sum of two vector fields with `Flat` components has `Flat` components. -/
lemma FlatV.add (r : FlatV ξ) (s : FlatV η) : FlatV (ξ+η) := ⟨r.x.add s.x,r.y.add s.y⟩
omit [NormedSpace ℝ P] in
/-- The difference of two vector fields with `Flat` components has `Flat` components. -/
lemma FlatV.sub (r : FlatV ξ) (s : FlatV η) : FlatV (ξ-η) := ⟨r.x.sub s.x,r.y.sub s.y⟩
/-- For a smooth vector field `x` on `P` and a vector field `ξ` on `P × ℝ` with `Flat` components,
the dot product `up x · ξ` is `Flat`. -/
lemma FlatV.pair (r : FlatV ξ) (s : Good x) : Flat (Fiber.pair (upV x) ξ) :=
  (r.x.mul s.x).add (r.y.mul s.y)
/-- For a smooth matrix field `F` on `P` and a vector field `ξ` on `P × ℝ` with `Flat` components,
the product `(up F) ξ` has `Flat` components. -/
lemma FlatV.times (r : FlatV ξ) (s : RegularMat F) : FlatV (times (upM F) ξ) :=
  ⟨r.pair s.x,r.pair s.y⟩
/-- The oscillatory part of a smooth vector field `ξ` on `P × ℝ` has `Flat` components. -/
lemma FlatV.osc (r : Good ξ) : FlatV (oscV ξ) :=
  ⟨Flat.osc r.x.continuous,Flat.osc r.y.continuous⟩

/-- The lifted Jacobi operator preserves zero mean: if all components of the vector triple `U₁` on
`P × ℝ` are `Flat` and the entries of `J` and `C` are smooth on `P`, then `linear (upT J) (upM C)
U₁` has `Flat` components. -/
lemma FlatB.linear (r : FlatB U₁) (s : Three RegularMat J) (k : RegularMat C) :
    FlatV (Fiber.linear (upT J) (upM C) U₁) :=
  (((r.a.times s.c).add (r.b.times s.b)).add
    ((r.b.times s.b).add (r.c.times s.a)) |>.times s.a.turn).sub
    ((r.a.times s.a).times k.turn)

/-- The constant vector field `face n` with value `n` is smooth. -/
lemma good_face (n : Plane) : Good (face (P:=P) (T:=T) n) :=
  ⟨contDiff_const,contDiff_const⟩

/-- If the three slots of `i` are `Flat`, the entries of `J` and `C` are smooth and `ξ` is smooth,
then `excess J C n ξ i` has `Flat` components. -/
lemma excess_flat (r : Three Flat i) (s : Three RegularMat J) (k : RegularMat C)
    (p : Good ξ) (n : Plane) : FlatV (excess J C n ξ i) := by
  have q := (good_face (P:=P) (T:=T) n).perp
  have l : FlatB (line (perp (face n)) i) :=
    ⟨r.a.times q,r.b.times q,r.c.times q⟩
  exact (l.linear s k).sub (FlatV.osc p)

/-- The potential coefficient has zero angular mean: if the three slots of `i` are `Flat`, the
entries of `J` and `C` are smooth, `ξ` is smooth, `c.1` is smooth, `u` is `Flat` and `spill J Y y
V` is smooth, then `potential J C n c Y y u ξ V i` is `Flat`. -/
lemma potential_flat (r : Three Flat i) (s : Three RegularMat J) (k : RegularMat C)
    (p : Good ξ) (n : Plane) (d : Reg c.1) (l : Flat u) (e : Reg (spill J Y y V)) :
    Flat (potential J C n c Y y u ξ V i) := by
  have t := (excess_flat r s k p n).pair (good_face n)
  have h := (FlatV.osc p).pair (good_face (P:=P) (T:=T) n).perp
  have f : Reg (lit (P:=P) (T:=T) (pair n n)⁻¹) := contDiff_const
  exact ((t.mul f).add (l.mul' e)).add ((Flat.osc (l.cont.mul h.cont)).mul d)

/-- If the three slots of `i` are `Flat`, `u` is `Flat` and the three slots of `offset c (face n)
V` are smooth, then the three slots of `side n c u V i` are `Flat`. -/
lemma side_flat (r : Three Flat i) (l : Flat u) (d : Three Reg (offset c (face n) V)) :
    Three Flat (side n c u V i) :=
  ⟨r.a.sub (l.mul' d.a),r.b.sub (l.mul' d.b),r.c.sub (l.mul' d.c)⟩

end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If the vector field `y` is the time derivative of `x` (in the integral sense `Moves`), then `n
· y` is the time derivative of `n · x` for every constant vector `n`. -/
lemma face_step (l : Moves ht x y) (n : Plane) :
    Step ht (pair (face n) x) (pair (face n) y) := by
  have z := (Moves.face ht n).pair l
  rwa [show pair (0:Vec P T) x = 0 by simp [pair],zero_add] at z

/-- The corrected amplitude keeps its time structure and endpoint values. If `V` solves a projected
Jacobi problem `Resolves ι ht J C x V`, `i` satisfies `Ends ht true i` (consecutive slots are time
derivatives and the first slot vanishes at times `0` and `T`), the slots of `c` are consecutive
time derivatives and `u` is independent of time (`Step ht u 0`), then `Ends ht true (side n c u V
i)`. -/
lemma side_ends (d : Resolves ι ht J C x V) (e : Ends ht true i)
    (q : Varies ht c) (h : Step ht u 0) (n : Plane) :
    Ends ht true (side n c u V i) := by
  have a : Varies ht (jdot (face n) V) := ⟨face_step d.first n,face_step d.second n⟩
  refine ⟨e.run.sub ((q.mul a).up.mark h),e.init.sub (((d.initial.pair _).mul c.1).up.mul u),?_⟩
  exact Gone.sub (f:=i.1) (t:=finish ht) e.other (((d.terminal.pair _).mul c.1).up.mul u)

omit [NormedSpace ℝ P] in
/-- The mean-zero primitive in the new angle, taken slot by slot, preserves `Ends ht true` for a
triple `i` with continuous slots. -/
lemma primitive_ends (e : Ends ht true i) (h : Three Continuous i) :
    Ends ht true (primJ i) := by
  have z : Gone i.1 (finish ht) := e.other
  exact ⟨⟨e.run.pos.prim h.a h.b,e.run.vel.prim h.b h.c⟩,e.init.prim h.a,z.prim h.a⟩

/-- `FreePath ι ht X` collects every condition of the projected Jacobi problem `Resolves` except
the equation: the slots of the vector triple `X` are consecutive time derivatives, `X.1` vanishes
at times `0` and `T`, and all three slots are divergence-free on every physical plane `p + ι ℝ²`.
-/
structure FreePath (ι : Hom Plane P) (ht : 0<T) (X : Body P T) : Prop where
  /-- The second slot is the time derivative of the first and the third that of the second. -/
  motion : Motion ht X
  /-- The first slot vanishes at time `0`, for every parameter. -/
  left : Vanishes X.1 (start ht)
  /-- The first slot vanishes at time `T`, for every parameter. -/
  right : Vanishes X.1 (finish ht)
  /-- The first slot restricts to an element of `free` on every plane `p + ι ℝ²`. -/
  one : Located ι free X.1
  /-- The second slot restricts to an element of `free` on every plane `p + ι ℝ²`. -/
  two : Located ι free X.2.1
  /-- The third slot restricts to an element of `free` on every plane `p + ι ℝ²`. -/
  three : Located ι free X.2.2

/-- A solution of the projected Jacobi problem satisfies `FreePath`. -/
lemma FreePath.of_solution (d : Resolves ι ht J C x V) : FreePath ι ht V :=
  ⟨d.motion,d.initial,d.terminal,d.one,d.two,d.three⟩

/-- `FreePath` lifts to a new angle: if `V` satisfies `FreePath ι ht`, then its lift `upB V` to `P
× ℝ` satisfies `FreePath (ι.prod φ) ht` for every linear phase `φ`. -/
lemma FreePath.up (d : FreePath ι ht V) (φ : Hom Plane ℝ) :
    FreePath (ι.prod φ) ht (upB V) :=
  ⟨d.motion.up,d.left.up,d.right.up,d.one.up _,d.two.up _,d.three.up _⟩

/-- `FreePath` is closed under addition of vector triples. -/
lemma FreePath.add (d : FreePath ι ht V) (e : FreePath ι ht X) :
    FreePath ι ht (V+X) :=
  ⟨d.motion.add e.motion,d.left.add e.left,d.right.add e.right,d.one.add e.one,
    d.two.add e.two,d.three.add e.three⟩

/-- `FreePath` is closed under multiplication by a real constant. -/
lemma FreePath.scale (d : FreePath ι ht V) (r : ℝ) : FreePath ι ht (r • V) :=
  ⟨d.motion.scale _,d.left.scale _,d.right.scale _,d.one.smul _,d.two.smul _,d.three.smul _⟩

/-- Rotated gradients are admissible test fields: if the scalar triple `a` satisfies `Ends ht true
a`, its slots are smooth and each has some energy bound `Energy ι r A`, then `coil ι a`, the triple
of rotated gradients `∇^⊥` along `ι` of the slots of `a`, satisfies `FreePath ι ht`. -/
lemma FreePath.coil (e : Ends ht true a) (b : Three Reg a)
    (k : Three (fun f => ∃ r A, Energy ι r A f) a) :
    FreePath ι ht (Fiber.coil ι a) := by
  have z : Gone a.1 (finish ht) := e.other
  obtain ⟨_,_,p⟩ := k.a
  obtain ⟨_,_,q⟩ := k.b
  obtain ⟨_,_,r⟩ := k.c
  exact ⟨e.run.coil b ι,e.init.stream b.a ι,z.stream b.a ι,p.stream,q.stream,r.stream⟩

/-- A `FreePath` whose residual `linear J C V - x` restricts to an element of `freeᗮ` on every
physical plane solves the projected Jacobi problem `Resolves ι ht J C x V`. -/
lemma FreePath.project (d : FreePath ι ht V)
    (e : Located ι freeᗮ (linear J C V - x)) : Resolves ι ht J C x V :=
  ⟨d.motion.pos,d.motion.vel,d.left,d.right,d.one,d.two,d.three,e⟩

end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

/-- The mixed Jacobi expression `Fᵀ (L V)ₜₜ - Cᵀ (L V)`, with `F = J.1` taken from the triple `J`
and the triple of `L V` given by `actOn L V`. For `L = J` it is `linear J C V`. -/
def crossTerm (J L : Tensor P T) (C : Mat P T) (V : Body P T) :=
  times (turn J.1) (actOn L V).2.2 - times (turn C) (actOn L V).1

/-- The first order change of the Jacobi operator, the companion's `𝒟U` before (13.8): `change J L
C F K V = Lᵀ (J V)ₜₜ - Fᵀ (J V) + Kᵀ (L V)ₜₜ - Cᵀ (L V)`, where transposes are of first slots. In
`difference` the perturbed coefficients are `J = K + s L` and `C + s F`. -/
def change (J L : Tensor P T) (C F : Mat P T) (K : Tensor P T) (V : Body P T) :=
  crossTerm L J F V + crossTerm K L C V

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A real multiple of a matrix field acts as the multiple: `(s F) x = s (F x)`. -/
lemma left_scale (F : Mat P T) (x : Vec P T) (s : ℝ) :
    times (s • F) x = s • times F x := by
  apply Prod.ext <;> simp only [times,pair,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,smul_add]

/-- The Leibniz action is homogeneous in the matrix triple: `actOn (s • J) V = s • actOn J V`. -/
lemma act_left_scale (J : Tensor P T) (V : Body P T) (s : ℝ) :
    actOn (s • J) V = s • actOn J V := by
  apply Prod.ext
  · exact left_scale _ _ _
  apply Prod.ext <;> simp only [actOn,acc,Prod.smul_fst,Prod.smul_snd,left_scale,smul_add]

/-- `crossTerm` is affine in its outer matrices: `crossTerm (J + s K) L (C + s F) V = crossTerm J L
C V + s crossTerm K L F V`. -/
lemma left_cross (J K L : Tensor P T) (C F : Mat P T) (V : Body P T) (s : ℝ) :
    crossTerm (J+s • K) L (C+s • F) V =
      crossTerm J L C V + s • crossTerm K L F V := by
  simp only [crossTerm,Prod.fst_add,Prod.smul_fst,turn_add,
    show ∀ L : Mat P T, turn (s • L) = s • turn L from fun _ => rfl,
    add_times,left_scale,smul_sub]
  abel

/-- `crossTerm` is affine in its acting triple: `crossTerm J (K + s L) C V = crossTerm J K C V + s
crossTerm J L C V`. -/
lemma right_cross (J K L : Tensor P T) (C : Mat P T) (V : Body P T) (s : ℝ) :
    crossTerm J (K+s • L) C V =
      crossTerm J K C V + s • crossTerm J L C V := by
  simp only [crossTerm,act_join,act_left_scale,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,times_add,times_scale,smul_sub]
  abel

/-- Exact first order expansion of the Jacobi operator. If `J = K + s L`, `F = C + s G` and
`U = V + s W`, then `linear J F U = linear K C V + s (change J L C G K U + linear K C W)`. -/
lemma difference {K L : Tensor P T} {s : ℝ} (j : J=K+s • L) (k : F=C+s • G)
    (e : U=V+s • W) :
    linear J F U = linear K C V + s • (change J L C G K U + linear K C W) := by
  have q : linear J F U = crossTerm J J F U := rfl
  rw [q,show crossTerm J J F U = crossTerm (K+s • L) J (C+s • G) U by rw [←j,←k],
    left_cross]
  have h : crossTerm K J C U = linear K C U + s • crossTerm K L C U := by
    rw [j,right_cross];rfl
  rw [h,show linear K C U = linear K C V + s • linear K C W by
    rw [e,linear_add,linear_scale],change,smul_add,smul_add]
  abel

end
end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}

/-- The slow embedding `y ↦ (d ι y, 0)` of the physical plane into `P × ℝ`: `slow ι d = d • still
ι`. Derivatives along it are `d` times the derivatives in the old variables at fixed new angle.
The normalization `d` is a free parameter, not tied to the wavelength of the latest angle; with
`d = R_I⁻¹` this is the companion's derivative `D_s` of (13.5). -/
def slow (ι : Hom Plane P) (d : ℝ) := d • still ι

/-- The gradient along a rescaled embedding scales: `grad (d • ι) f = d • grad ι f`. -/
lemma grad_scaled (d : ℝ) (ι : Hom Plane P) (f : Field P T) :
    grad (d • ι) f = d • grad ι f :=
  Prod.ext (col_dir_smul _ _ _) (col_dir_smul _ _ _)

/-- The derivative matrix along a rescaled embedding scales: `D (d • ι) x = d • D ι x`. -/
lemma D_scaled (d : ℝ) (ι : Hom Plane P) (x : Vec P T) :
    D (d • ι) x = d • D ι x := Prod.ext (grad_scaled _ _ _) (grad_scaled _ _ _)

/-- The rotated gradient along a rescaled embedding scales: `stream (d • ι) f = d • stream ι f`. -/
lemma stream_scaled (d : ℝ) (ι : Hom Plane P) (f : Field P T) :
    stream (d • ι) f = d • stream ι f := by rw [stream,grad_scaled,perp_scale];rfl

/-- The triple of rotated gradients along a rescaled embedding scales: `coil (d • ι) a = d • coil ι
a`. -/
lemma coil_scaled (d : ℝ) (ι : Hom Plane P) (a : Jet P T) :
    coil (d • ι) a = d • coil ι a :=
  Prod.ext (stream_scaled ..) (Prod.ext (stream_scaled ..) (stream_scaled ..))

/-- `Primitive ι φ u` says that the field `u` on `P × ℝ` has a usable mean-zero primitive `prim u`
in the new angle, for the embedding `ι.prod φ` of the physical plane. -/
structure Primitive (ι : Hom Plane P) (φ : Hom Plane ℝ) (u : Field (P × ℝ) T) : Prop where
  /-- `u` is continuous with zero mean over one period of the new angle. -/
  flat : Flat u
  /-- `u` has period `1` in the new angle. -/
  periodic : vertical u
  /-- `u` has a Gevrey bound `Bound r A` for some radius `r` and size `A`. -/
  bounded : ∃ r A, Bound r A u
  /-- The primitive `prim u` has an energy bound `Energy (ι.prod φ) r A` for some radius `r` and
  size `A`. -/
  energy : ∃ r A, Energy (ι.prod φ) r A (prim u)

namespace Primitive

/-- The primitive `prim u` of a `Primitive` field is smooth. -/
lemma reg (h : Primitive ι φ u) : Reg (prim u) := by
  obtain ⟨_,_,a⟩ := h.energy
  exact a.smooth

/-- For a `Primitive` field `u`, differentiating the primitive in the new angle returns `u`: `dz
(prim u) = u`. -/
lemma dz (h : Primitive ι φ u) : Fiber.dz (prim u) = u := by
  obtain ⟨_,_,b⟩ := h.bounded
  exact dz_inverse b h.periodic h.flat.mean

/-- The rotated gradient of the primitive along the new embedding. For a `Primitive` field `u`, `δ
≠ 0` and `μ * d = δ`: `δ • stream (tower ι n δ) (prim u) = u n^⊥ + μ • stream (slow ι d) (prim u)`,
the leading oscillation plus a slow correction (the scalar form of (13.6)). -/
lemma recover (h : Primitive ι φ u) {μ d : ℝ} (k : δ≠0) (p : μ*d=δ) (n : Plane) :
    δ • stream (tower ι n δ) (prim u) =
      byScalar u (perp (face n)) + μ • stream (slow ι d) (prim u) := by
  rw [tower_stream k,h.dz,slow,stream_scaled,smul_smul,p]

/-- The multiple `u n` is a gradient up to a slow term. If `u` is `Primitive` for the phase `δ⁻¹ •
carrier n` (so that the embedding is `tower ι n δ`), `δ ≠ 0` and `μ * d = δ`, then `u n + μ • grad
(slow ι d) (prim u)` restricts to an element of `freeᗮ` on every physical plane of `tower ι n δ`;
indeed it equals `δ` times the gradient of `prim u` along `tower ι n δ`. -/
lemma grad {μ d : ℝ} (h : Primitive ι (δ⁻¹ • carrier n) u) (k : δ≠0) (p : μ*d=δ) :
    Located (tower ι n δ) freeᗮ (byScalar u (face n) + μ • Fiber.grad (slow ι d) (prim u)) := by
  obtain ⟨_,_,w⟩ := h.energy
  have j : Located (tower ι n δ) freeᗮ
      (δ • Fiber.grad (tower ι n δ) (prim u)) := w.grad.smul _
  rw [tower_grad k,h.dz] at j
  rw [slow,grad_scaled,smul_smul,p]
  exact j

end Primitive
end Split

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

namespace Split
variable {c : Jet P T} {m : Tone P T}
variable {μ d : ℝ} {J₀ J₁ J₂ : Tensor (P × ℝ) T} {C₀ C₁ C₂ : Mat (P × ℝ) T}

/-- All three slots of a scalar triple on `P × ℝ` satisfy `Primitive ι φ`. -/
abbrev IntegrableJet (ι : Hom Plane P) (φ : Hom Plane ℝ) := Three (Primitive (T:=T) ι φ)

/-- The repaired test field `U = V + δ (∇₊ prim i)^⊥` of (13.6): the lift of the vector triple `V`
plus `δ` times the triple of rotated gradients along the new embedding `tower ι n δ` of the
primitives of the slots of `i`. The same primitive generates both the leading oscillation `i n^⊥`
and its slow correction (`remedy_eq`). -/
def remedy (ι : Hom Plane P) (n : Plane) (δ : ℝ) (V : Body P T) (i : Jet (P × ℝ) T) :=
  upB V + δ • coil (tower ι n δ) (primJ i)

/-- The repaired field is an admissible test field for the new embedding: if `V` satisfies
`FreePath ι ht`, `i` satisfies `Ends ht true i` and the slots of `i` are `Primitive` for the phase
`δ⁻¹ • carrier n`, then `remedy ι n δ V i` satisfies `FreePath (tower ι n δ) ht`; in particular it
is exactly divergence-free on the new physical planes. -/
lemma remedy_free (p : FreePath ι ht V) (q : Ends ht true i)
    (l : IntegrableJet ι (δ⁻¹ • carrier n) i) :
    FreePath (tower ι n δ) ht (remedy ι n δ V i) := by
  have w := primitive_ends q ⟨l.a.flat.cont,l.b.flat.cont,l.c.flat.cont⟩
  have g : FreePath (tower ι n δ) ht (coil (tower ι n δ) (primJ i)) :=
    FreePath.coil w ⟨l.a.reg,l.b.reg,l.c.reg⟩ ⟨l.a.energy,l.b.energy,l.c.energy⟩
  exact (p.up _).add (g.scale δ)

/-- Equation (13.6) of the companion: if the slots of `i` are `Primitive`, `δ ≠ 0` and `μ * d = δ`,
then `remedy ι n δ V i = (upB V + line (perp (face n)) i) + μ • coil (slow ι d) (primJ i)`, the
leading field `U₀` plus `μ` times a slow rotated gradient. -/
lemma remedy_eq (l : IntegrableJet ι φ i) (k : δ≠0) (p : μ*d=δ)
    (V : Body P T) (n : Plane) :
    remedy ι n δ V i = (upB V + line (perp (face n)) i) +
      μ • coil (slow ι d) (primJ i) := by
  rw [remedy,add_assoc]
  exact congrArg (upB V + ·) (Prod.ext (l.a.recover k p n) (Prod.ext (l.b.recover k p n)
    (l.c.recover k p n)))

/-- The normalized remaining force `E` of (13.8), before multiplication by the small ratio `μ`:
`grad (slow ι d) (prim u) - (change J₁ J₂ C₀ C₂ J₀ U + linear J₀ C₀ (coil (slow ι d) (primJ i)))`.
Here `(J₀, C₀)` are the leading coefficients, `(J₂, C₂)` their first order corrections, `J₁` the
actual coefficient triple, `U` the test field and `u` the potential coefficient. -/
def residue (ι : Hom Plane P) (d : ℝ) (J₁ J₂ J₀ : Tensor (P × ℝ) T)
    (C₂ C₀ : Mat (P × ℝ) T) (U : Body (P × ℝ) T) (i : Jet (P × ℝ) T) (u : Field (P × ℝ) T) :=
  grad (slow ι d) (prim u) -
    (change J₁ J₂ C₀ C₂ J₀ U + linear J₀ C₀ (coil (slow ι d) (primJ i)))

/-- Equation (13.8) of the companion: the repaired field solves the new projected problem up to a
small force. Assume `V` satisfies `FreePath ι ht` with `linear J C V - x` in `freeᗮ` on every old
physical plane; `δ ≠ 0` and `μ * d = δ`; the slots of `i` and the field `u` are `Primitive` for the
phase `δ⁻¹ • carrier n`; `Ends ht true i`; the leading identity `linear J₀ C₀ (upB V + line (perp
(face n)) i) - ξ = upV (linear J C V - x) + u n` holds; and `J₁ = J₀ + μ • J₂`, `C₁ = C₀ + μ • C₂`.
Then `U = remedy ι n δ V i` satisfies `Resolves (tower ι n δ) ht J₁ C₁ (ξ - μ • residue ι d J₁ J₂
J₀ C₂ C₀ U i u) U`. -/
lemma repair (p : FreePath ι ht V)
    (q : Located ι freeᗮ (linear J C V - x))
    (k : δ≠0) (t : μ*d=δ)
    (l : IntegrableJet ι (δ⁻¹ • carrier n) i)
    (w : Primitive ι (δ⁻¹ • carrier n) u)
    (e : Ends ht true i)
    (a : linear J₀ C₀ (upB V + line (perp (face n)) i) - ξ =
      upV (linear J C V - x) + byScalar u (face n))
    (j : J₁=J₀+μ • J₂) (r : C₁=C₀+μ • C₂) :
    Resolves (tower ι n δ) ht J₁ C₁
      (ξ - μ • residue ι d J₁ J₂ J₀ C₂ C₀ (remedy ι n δ V i) i u) (remedy ι n δ V i) := by
  apply (remedy_free p e l).project
  rw [difference j r (remedy_eq l k t V n)]
  let R := change J₁ J₂ C₀ C₂ J₀ (remedy ι n δ V i) +
    linear J₀ C₀ (coil (slow ι d) (primJ i))
  let B := grad (slow ι d) (prim u)
  let A := linear J₀ C₀ (upB V + line (perp (face n)) i)
  have h : A + μ • R - (ξ - μ • (B-R)) = A-ξ + μ • B := by rw [smul_sub];abel
  rw [residue,h]
  change Located _ _ (A-ξ+_)
  change A-ξ=_ at a
  rw [a,add_assoc]
  exact (q.up _).add (w.grad k t)

end Split

end
end BoussinesqWholePlane.Fiber
