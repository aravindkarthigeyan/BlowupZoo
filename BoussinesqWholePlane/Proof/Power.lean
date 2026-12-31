/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Pairing

/-!
# Energy inequalities for the difference system: pressure removed by time integration

This module proves uniqueness for an abstract linear "difference system" on a time interval
`[0,T]`, of the kind satisfied by the (weighted) difference of two classical Boussinesq solutions.
The unknown is a time-dependent triple `d(t) = (d₁,d₂,d₃)` of scalar fields on the plane `ℝ²`
(two velocity components and one unprojected scalar), which satisfies pointwise
`∂ₜ d + (∇q, 0) = R` with a `C¹` pressure-like scalar `q`, a forcing `R` bounded in `L²`, and the
dissipativity condition `⟨d(t), R(t)⟩ ≤ 0`; the horizontal part `(d₁,d₂)` is divergence free.

No square integrability of `∇q` or of `∂ₜ d` is assumed, so the instantaneous pairing of the
equation with `d` is not available. Instead the equation is integrated in time first: the
integrated pressure `∫ₐᵇ q(t,·) dt` is `C¹` in space, its gradient paired with a fixed
divergence-free `L²` field is integrable and integrates to zero (`Free.orthogonal`), and Fubini
gives `⟨Z, d(b) - d(a)⟩ = ∫ₐᵇ ⟨Z, R(t)⟩ dt`. Testing with `Z = d(b) - d(a)` and `Z = d(b)` gives
`E(b) - E(a) ≤ 2K(b-a)²` for `E(t) = ‖d(t)‖²`, and dyadic subdivision shows `E` is nonincreasing.

## Main definitions

* `Panel`, `History`: triples of scalar fields on the plane, and time-dependent triples.
* `square`, `pair`, `energy`, `test`: pointwise square and dot product of triples, and their
  integrals over the plane (squared `L²` norm and `L²` inner product).
* `regular`: each component is continuous and square integrable.
* `slice`, `smoothOn`, `spaceD`, `primitive`: time slices, `C¹` regularity on the slab
  `[0,T] × ℝ²`, spatial derivative, and time integral of a space-time scalar.
* `ContinuousSource`: joint continuity in `(t,x)` of a time-dependent triple on the slab.
* `Laws`: the hypotheses of the difference system.

## Main results

* `smoothOn.pressure_d`: differentiation in space under the time integral of the pressure.
* `Laws.work`: `⟨X, d(b) - d(a)⟩ = ∫ₐᵇ ⟨X, R(t)⟩ dt` for a fixed divergence-free test triple `X`.
* `Laws.lipschitz`: `‖d(b) - d(a)‖² ≤ (b-a)² K`.
* `Laws.quadratic`: `‖d(b)‖² - ‖d(a)‖² ≤ 2K(b-a)²`.
* `decay`: a function with such quadratic increments is nonincreasing.
* `Laws.vanish`: if `d(0) = 0` then `d(t) = 0` on `[0,T]`.

This formalizes Section 17.3 of the proof companion ("Time integration removes pressure from the
comparison", page 82). The result is applied to two classical solutions in
`BoussinesqWholePlane.Proof.CompareFlow`.
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
/-- A real-valued scalar field on the plane `ℝ² = ℝ × ℝ`. -/
abbrev PField := Plane → ℝ
/-- A triple `X = (X₁,X₂,X₃)` of scalar fields on the plane. In this module the first two
components play the role of a planar velocity and the third of an unprojected scalar. -/
abbrev Panel := Triple PField
/-- A time-dependent triple of scalar fields on the plane, `t ↦ X(t)`, defined for all real
times. -/
abbrev History := ℝ → Panel
/-- Pointwise squared Euclidean length of the triple `X` at the point `x`:
`X₁(x)² + X₂(x)² + X₃(x)²`. -/
def square (X : Panel) (x : Plane) := (X.1 x)^2+(X.2.1 x)^2+(X.2.2 x)^2
/-- Pointwise dot product of the triples `X` and `Y` at the point `x`:
`X₁(x)Y₁(x) + X₂(x)Y₂(x) + X₃(x)Y₃(x)`. -/
def pair (X Y : Panel) (x : Plane) := X.1 x*Y.1 x+X.2.1 x*Y.2.1 x+X.2.2 x*Y.2.2 x
/-- The energy `∫ |X(x)|² dx` of the triple `X` over the plane (Lebesgue measure), that is the
squared `L²` norm without a factor `1/2`. It is the Bochner integral, hence `0` if `square X` is
not integrable. -/
def energy (X : Panel) := ∫ x, square X x
/-- The `L²` pairing `⟨X,Y⟩ = ∫ X(x)·Y(x) dx` of two triples over the plane (Bochner integral,
`0` if `pair X Y` is not integrable). -/
def test (X Y : Panel) := ∫ x, pair X Y x
/-- The triple `X` is regular: each of its three components is continuous and square
integrable on the plane (`Sq`). -/
def regular (X : Panel) := Sq X.1 ∧ Sq X.2.1 ∧ Sq X.2.2

variable {X Y Z : Panel} {a b c T M K ε t : ℝ}

/-- The difference of two divergence-free planar fields is divergence free: if `(a,b)` and
`(u,v)` both satisfy `Free` (components continuous, square integrable and `C¹`, with
`∂ₓ a + ∂_y b = 0`, respectively `∂ₓ u + ∂_y v = 0`, everywhere), then so does `(a-u, b-v)`. -/
lemma Free.sub {a b u v : PField} (i : Free a b) (j : Free u v) :
    Free (a-u) (b-v) := by
  refine ⟨i.sqU.sub j.sqU,i.sqV.sub j.sqV,i.regU.sub j.regU,i.regV.sub j.regV,fun x => ?_⟩
  have p := i.div x
  have q := j.div x
  unfold dx dy at *
  rw [fderiv_sub (i.regU.differentiable one_ne_zero x) (j.regU.differentiable one_ne_zero x),
    fderiv_sub (i.regV.differentiable one_ne_zero x) (j.regV.differentiable one_ne_zero x),
    sub_apply,sub_apply]
  linarith only [p,q]

/-- The difference of two regular triples is regular. -/
lemma reg_sub (h : regular X) (k : regular Y) : regular (X-Y) :=
  ⟨h.1.sub k.1,h.2.1.sub k.2.1,h.2.2.sub k.2.2⟩

/-- For a regular triple `X`, the pointwise square `|X|²` is integrable over the plane. -/
lemma sq_int (h : regular X) : Integrable (square X) volume :=
  (h.1.int.add h.2.1.int).add h.2.2.int

/-- The pointwise square `|X(x)|²` of a triple is nonnegative. -/
lemma sq_nn (X : Panel) (x : Plane) : 0 ≤ square X x :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- The energy `∫ |X|²` of any triple is nonnegative (no regularity is needed). -/
lemma energy_nn (X : Panel) : 0 ≤ energy X := integral_nonneg (sq_nn X)

/-- For regular triples `X` and `Y`, the pointwise dot product `X·Y` is integrable over the
plane. -/
lemma pair_int (h : regular X) (k : regular Y) : Integrable (pair X Y) volume :=
  ((h.1.product k.1).add (h.2.1.product k.2.1)).add (h.2.2.product k.2.2)

/-- The pairing of a triple with itself is its energy: `⟨X,X⟩ = ∫ |X|²`. -/
lemma self (X : Panel) : test X X = energy X := by
  simp only [test,pair,energy,square,pow_two]

/-- The pairing respects subtraction in its first argument: for regular triples `X`, `Y`, `Z`,
`⟨X - Y, Z⟩ = ⟨X,Z⟩ - ⟨Y,Z⟩`. -/
lemma sub_first (h : regular X) (k : regular Y) (l : regular Z) :
    test (X-Y) Z = test X Z-test Y Z := by
  rw [test,test,test,←integral_sub (pair_int h l) (pair_int k l)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pair,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
  ring

/-- Polarization inequality: for regular triples `X` and `Y`,
`‖X‖² - ‖Y‖² ≤ 2⟨X, X - Y⟩`, because the difference of the two sides is `‖X - Y‖² ≥ 0`. -/
lemma polarization (h : regular X) (k : regular Y) :
    energy X - energy Y ≤ 2*test X (X-Y) := by
  have q : 2*test X (X-Y) - (energy X-energy Y) = energy (X-Y) := by
    rw [test,energy,energy,energy,← integral_sub (sq_int h) (sq_int k),
      ←integral_const_mul]
    apply (integral_sub ((pair_int h (reg_sub h k)).const_mul 2)
      ((sq_int h).sub (sq_int k))).symm.trans
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pair,square,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
    ring
  exact sub_nonneg.mp (q.symm ▸ energy_nn (X-Y))

/-- Pointwise Young inequality for triples: for `ε > 0` and every point `x`,
`2|X(x)·Y(x)| ≤ |X(x)|²/ε + ε|Y(x)|²`. -/
lemma young_pair (X Y : Panel) (x : Plane) (e : 0<ε) :
    2*|pair X Y x| ≤ square X x/ε+ε*square Y x := by
  have i := abs_add_le (X.1 x*Y.1 x+X.2.1 x*Y.2.1 x) (X.2.2 x*Y.2.2 x)
  have j := abs_add_le (X.1 x*Y.1 x) (X.2.1 x*Y.2.1 x)
  simp only [pair,square,add_div]
  linarith only [i,j,young_scaled e (X.1 x) (Y.1 x),young_scaled e (X.2.1 x) (Y.2.1 x),
    young_scaled e (X.2.2 x) (Y.2.2 x)]

/-- Integrated Young inequality: for regular triples `X`, `Y` and `ε > 0`,
`2 ∫ |X·Y| ≤ ‖X‖²/ε + ε‖Y‖²`, where `‖·‖²` is `energy`. -/
lemma young_L1 (h : regular X) (k : regular Y) (e : 0<ε) :
    2*(∫ x, |pair X Y x|) ≤ energy X/ε+ε*energy Y := by
  rw [←integral_const_mul,energy,energy,←integral_div,←integral_const_mul,
    ←integral_add ((sq_int h).div_const ε) ((sq_int k).const_mul ε)]
  exact integral_mono ((pair_int h k).abs.const_mul _) (((sq_int h).div_const _).add
    ((sq_int k).const_mul _)) (fun x => young_pair X Y x e)

/-- Young inequality for the pairing: for regular triples `X`, `Y` and `ε > 0`,
`2⟨X,Y⟩ ≤ ‖X‖²/ε + ε‖Y‖²`. -/
lemma test_le (h : regular X) (k : regular Y) (e : 0<ε) :
    2*test X Y ≤ energy X/ε+ε*energy Y := by
  apply le_trans _ (young_L1 h k e)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans abs_integral_le_integral_abs) (by norm_num)

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
variable {X Y Z : Panel} {d R : History} {q : ST → ℝ} {a b T M K ε t : ℝ}

/-- The time slice `x ↦ q(t,x)` of a scalar function `q` on space-time `ℝ × ℝ²` (time is the
first coordinate). -/
def slice (q : ST → ℝ) (t : ℝ) (x : Plane) := q (t,x)
/-- The space-time scalar `q` is `C¹` on the closed slab `[0,T] × ℝ²`, in the sense that it is
`C¹` at every point `(t,x)` with `t ∈ [0,T]` (so `C¹` in a space-time neighbourhood of each such
point, including the end times). -/
def smoothOn (T : ℝ) (q : ST → ℝ) := ∀ z : ST, z.1 ∈ Icc 0 T → ContDiffAt ℝ 1 q z
/-- The spatial derivative of a space-time scalar `q` at `z = (t,x)`: the restriction of the
full Fréchet derivative `Dq(z)` to the space directions `{0} × ℝ²`, as a continuous linear form
on the plane. -/
def spaceD (q : ST → ℝ) (z : ST) := (fderiv ℝ q z).comp (ContinuousLinearMap.inr ℝ ℝ Plane)

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `t ∈ [0,T]`, then the time slice `q(t,·)` has
Fréchet derivative `spaceD q (t,x)` at every point `x` of the plane. -/
lemma smoothOn.slice_d (h : smoothOn T q) (i : t ∈ Icc 0 T) (x : Plane) :
    HasFDerivAt (slice q t) (spaceD q (t,x)) x :=
  ((h (t,x) i).differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `t ∈ [0,T]`, then the time slice `q(t,·)` is a
`C¹` function on the plane. -/
lemma smoothOn.slice_c (h : smoothOn T q) (i : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (slice q t) := contDiff_iff_contDiffAt.mpr fun x =>
  (h (t,x) i).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²`, then its spatial derivative `spaceD q` is
continuous (as a map on space-time) at every point `z` whose time coordinate lies in `[0,T]`. -/
lemma smoothOn.c (h : smoothOn T q) {z : ST} (i : z.1 ∈ Icc 0 T) :
    ContinuousAt (spaceD q) z :=
  ((h z i).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const

/-- Continuity along time lines: if `f` on space-time is continuous at every point with time
in `[0,T]` and `[a,b] ⊆ [0,T]`, then for each fixed `x` the map `t ↦ f(t,x)` is continuous on
`[a,b]`. -/
lemma section_c {E : Type} [TopologicalSpace E] {f : ST → E}
    (h : ∀ z, z.1 ∈ Icc 0 T → ContinuousAt f z) (k : Icc a b ⊆ Icc 0 T)
    (x : Plane) : ContinuousOn (fun t => f (t,x)) (Icc a b) :=
  fun t i => ((h (t,x) (k i)).comp (f:=fun r => (r,x))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

/-- The time integral `x ↦ ∫_{[a,b]} q(t,x) dt` of a space-time scalar `q` over the closed
interval `[a,b]` (the integrated pressure `p_ac` of the companion). -/
def primitive (q : ST → ℝ) (a b : ℝ) (x : Plane) := ∫ t in Icc a b, q (t,x)

/-- Differentiation under the time integral. If `q` is `C¹` on the slab `[0,T] × ℝ²` and
`[a,b] ⊆ [0,T]`, then at every point `x` the integrated scalar `primitive q a b` has Fréchet
derivative `∫_{[a,b]} spaceD q (t,x) dt`, and this derivative depends continuously on the point
at `x`. -/
lemma smoothOn.primitive_pair (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) (x : Plane) :
    HasFDerivAt (primitive q a b) (∫ t in Icc a b, spaceD q (t,x)) x ∧
    ContinuousAt (fun y : Plane => ∫ t in Icc a b, spaceD q (t,y)) x := by
  have i (y : Plane) := section_c (fun z b => (h z b).continuousAt) k y
  have j (y : Plane) := section_c (fun z b => h.c (z:=z) b) k y
  have l : ContinuousOn (spaceD q) (Icc a b ×ˢ closedBall x 1) :=
    fun z r => (h.c (k r.1)).continuousWithinAt
  obtain ⟨B,e⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn l
  have u : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ y ∈ closedBall x 1, ‖spaceD q (t,y)‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t b
    exact fun y r => e _ ⟨b,r⟩
  have w : IntegrableOn (fun _ : ℝ => B) (Icc a b) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  constructor
  · apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun y t => q (t,y)) (F':=fun y t => spaceD q (t,y)) (bound:=fun _ => B)
      (closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (i y).aestronglyMeasurable measurableSet_Icc)
      ((i x).integrableOn_Icc) ((j x).aestronglyMeasurable measurableSet_Icc) u w
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t b
    exact fun y _ => h.slice_d (k b) y
  apply continuousAt_of_dominated (F:=fun y t => spaceD q (t,y)) (bound:=fun _ => B)
    (Eventually.of_forall fun y => (j y).aestronglyMeasurable measurableSet_Icc) _ w
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t b
    exact (h.c (z:=(t,x)) (k b)).comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with y d
  exact u.mono fun _ l => l _ d

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `[a,b] ⊆ [0,T]`, then the integrated scalar
`x ↦ ∫_{[a,b]} q(t,x) dt` is a `C¹` function on the plane. -/
lemma smoothOn.primitive_c (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) :
    ContDiff ℝ 1 (primitive q a b) := by
  have e : fderiv ℝ (primitive q a b) = fun x => ∫ t in Icc a b, spaceD q (t,x) :=
    funext fun x => (h.primitive_pair k x).1.fderiv
  rw [contDiff_one_iff_fderiv,e]
  exact ⟨fun x => (h.primitive_pair k x).1.differentiableAt,
    continuous_iff_continuousAt.mpr fun x => (h.primitive_pair k x).2⟩

/-- Directional form of differentiation under the time integral: if `q` is `C¹` on the slab
`[0,T] × ℝ²` and `[a,b] ⊆ [0,T]`, then for every point `x` and direction `v`, the derivative of
`∫_{[a,b]} q(t,·) dt` at `x` along `v` equals `∫_{[a,b]} D(q(t,·))(x) v dt`. -/
lemma smoothOn.pressure_d (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) (x v : Plane) :
    fderiv ℝ (primitive q a b) x v =
      ∫ t in Icc a b, fderiv ℝ (slice q t) x v := by
  have j := section_c (fun z b => h.c (z:=z) b) k x
  rw [(h.primitive_pair k x).1.fderiv,ContinuousLinearMap.integral_apply j.integrableOn_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t b
  exact DFunLike.congr_fun (h.slice_d (k b) x).fderiv.symm v

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
variable {X Y Z : Panel} {d R : History} {q : ST → ℝ} {a b c T M K ε t : ℝ}

/-- Each of the three components of the time-dependent triple `R`, viewed as a function
`(t,x) ↦ Rᵢ(t)(x)` on space-time, is continuous at every point whose time coordinate lies in
`[0,T]`. -/
def ContinuousSource (T : ℝ) (R : History) :=
  ∀ z : ST, z.1 ∈ Icc 0 T →
    ContinuousAt (fun y : ST => (R y.1).1 y.2) z ∧
    ContinuousAt (fun y : ST => (R y.1).2.1 y.2) z ∧
    ContinuousAt (fun y : ST => (R y.1).2.2 y.2) z

/-- Hypotheses of the linear difference system on `[0,T]`: the time-dependent triple `d`
satisfies pointwise `∂ₜ d + (∇q, 0) = R`, with pressure-like scalar `q`, forcing `R` and energy
bound `K` for the forcing. The gradient of `q` enters only the first two rows; the third row
has no pressure term. In the application (`laws` in `Proof/CompareFlow.lean`) `d` is the damped
difference `e^{-(1+3M)t} (w - y)` of the velocity and temperature of two classical solutions, `q`
is the damped pressure difference, and `M` bounds the first spatial derivatives of `w`. -/
structure Laws (T : ℝ) (d R : History) (q : ST → ℝ) (K : ℝ) : Prop where
  /-- At each time `t ∈ [0,T]` the three components of `d(t)` are continuous and square
  integrable. -/
  field : ∀ t ∈ Icc 0 T, regular (d t)
  /-- At each time `t ∈ [0,T]` the horizontal part `(d₁(t), d₂(t))` is `C¹`, square integrable
  and divergence free. -/
  free : ∀ t ∈ Icc 0 T, Free (d t).1 (d t).2.1
  /-- The scalar `q` is `C¹` at every space-time point with time in `[0,T]`. -/
  smooth : smoothOn T q
  /-- The components of the forcing `R` are continuous in `(t,x)` at every space-time point
  with time in `[0,T]`. -/
  source : ContinuousSource T R
  /-- At each time `t ∈ [0,T]` the three components of `R(t)` are continuous and square
  integrable. -/
  force : ∀ t ∈ Icc 0 T, regular (R t)
  /-- Uniform energy bound for the forcing: `∫ |R(t)|² ≤ K` for `t ∈ [0,T]`. -/
  size : ∀ t ∈ Icc 0 T, energy (R t) ≤ K
  /-- Dissipativity: `⟨d(t), R(t)⟩ ≤ 0` for `t ∈ [0,T]`. -/
  drive : ∀ t ∈ Icc 0 T, test (d t) (R t) ≤ 0
  /-- Pointwise evolution law: for `t ∈ [0,T]` and every point `x`, the functions
  `s ↦ dᵢ(s)(x)` are differentiable at `t` with derivatives `R₁(t)(x) - ∂ₓ q(t,·)(x)`,
  `R₂(t)(x) - ∂_y q(t,·)(x)` and `R₃(t)(x)` for `i = 1, 2, 3`. -/
  rate : ∀ t ∈ Icc 0 T, ∀ x : Plane,
    HasDerivAt (fun s => (d s).1 x) ((R t).1 x - dx (slice q t) x) t ∧
    HasDerivAt (fun s => (d s).2.1 x) ((R t).2.1 x - dy (slice q t) x) t ∧
    HasDerivAt (fun s => (d s).2.2 x) ((R t).2.2 x) t

namespace Laws
variable (l : Laws T d R q K)
include l

/-- Under `Laws T d R q K`, for a regular triple `X` the space-time function
`(t,x) ↦ X(x)·R(t)(x)` is continuous at every point `z` with time coordinate in `[0,T]`. -/
lemma cont_pair (k : regular X) (z : ST) (a : z.1 ∈ Icc 0 T) :
    ContinuousAt (fun y : ST => pair X (R y.1) y.2) z := by
  obtain ⟨u,v,h⟩ := l.source z a
  exact (((k.1.cont.comp continuous_snd).continuousAt.mul u).add
    ((k.2.1.cont.comp continuous_snd).continuousAt.mul v)).add
      ((k.2.2.cont.comp continuous_snd).continuousAt.mul h)

/-- Under `Laws T d R q K`, for a regular triple `X` and `[a,b] ⊆ [0,T]`, the function
`(t,x) ↦ X(x)·R(t)(x)` is integrable on `[a,b] × ℝ²` for the product Lebesgue measure. The bound
used is `∫ |X·R(t)| ≤ ‖X‖² + K` for each `t`. -/
lemma double (k : regular X) (g : Icc a b ⊆ Icc 0 T) :
    Integrable (fun z : ST => pair X (R z.1) z.2)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure Plane)) := by
  have m : AEStronglyMeasurable (fun z : ST => pair X (R z.1) z.2)
      (((volume : Measure ℝ).restrict (Icc a b)).prod (volume : Measure Plane)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Icc.prod MeasurableSet.univ)
    exact fun z i => (l.cont_pair k z (g i.1)).continuousWithinAt
  rw [integrable_prod_iff m]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    exact pair_int k (l.force _ (g h))
  apply (integrableOn_const (C:=energy X+K) measure_Icc_lt_top.ne).mono'
    m.norm.integral_prod_right'
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
  simp only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))]
  have v := young_L1 k (l.force t (g h)) zero_lt_one
  rw [div_one,one_mul] at v
  have y : 0 ≤ ∫ x, |pair X (R t) x| := integral_nonneg (fun _ => abs_nonneg _)
  linarith only [y,v,l.size t (g h)]

/-- Under `Laws T d R q K`, for a regular triple `X` and `[a,b] ⊆ [0,T]`, the function
`t ↦ ⟨X, R(t)⟩` is integrable on `[a,b]`. -/
lemma test_time (k : regular X) (g : Icc a b ⊆ Icc 0 T) :
    IntegrableOn (fun t => test X (R t)) (Icc a b) volume :=
  (l.double k g).integral_prod_left

/-- Under `Laws T d R q K`, for `t ∈ [0,T]`, any triple `X` and any point `x`, the function
`s ↦ X(x)·d(s)(x)` is differentiable at `t` with derivative
`X(x)·R(t)(x) - (X₁ ∂ₓ q(t,·) + X₂ ∂_y q(t,·))(x)`: the pointwise evolution law tested against
`X`. -/
lemma rate_test (t : ℝ) (h : t ∈ Icc 0 T) (X : Panel) (x : Plane) :
    HasDerivAt (fun s => pair X (d s) x)
      (pair X (R t) x - transport X.1 X.2.1 (slice q t) x) t := by
  obtain ⟨u,v,w⟩ := l.rate t h x
  have e : pair X (R t) x - transport X.1 X.2.1 (slice q t) x =
      X.1 x*((R t).1 x - dx (slice q t) x) +
      X.2.1 x*((R t).2.1 x - dy (slice q t) x) + X.2.2 x*(R t).2.2 x := by
    unfold pair transport
    ring
  rw [e]
  exact ((u.const_mul _).add (v.const_mul _)).add (w.const_mul _)

end Laws

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
variable {X Y Z : Panel} {d R : History} {q : ST → ℝ} {a b c T M K ε t : ℝ}

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `[a,b] ⊆ [0,T]`, then for every point `x` and
direction `v` the directional derivative `t ↦ D(q(t,·))(x) v` of the time slices is continuous
on `[a,b]`. -/
lemma smoothOn.pressure_cont (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) (x v : Plane) :
    ContinuousOn (fun t => fderiv ℝ (slice q t) x v) (Icc a b) := by
  apply ((section_c (fun z b => h.c (z:=z) b) k x).clm_apply
    (continuousOn_const (c:=v))).congr
  intro t g
  exact DFunLike.congr_fun (h.slice_d (k g) x).fderiv v

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `[a,b] ⊆ [0,T]`, then for every triple `X` and
point `x` the pressure pairing `t ↦ (X₁ ∂ₓ q(t,·) + X₂ ∂_y q(t,·))(x)` is continuous on
`[a,b]`. -/
lemma smoothOn.adv_cont (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) (X : Panel) (x : Plane) :
    ContinuousOn (fun t => transport X.1 X.2.1 (slice q t) x) (Icc a b) :=
  (continuousOn_const.mul (h.pressure_cont k x ex)).add
    (continuousOn_const.mul (h.pressure_cont k x ey))

/-- If `q` is `C¹` on the slab `[0,T] × ℝ²` and `[a,b] ⊆ [0,T]`, then for every triple `X` and
point `x`, pairing `(X₁,X₂)` with the gradient of the integrated scalar `∫_{[a,b]} q(t,·) dt`
equals the time integral over `[a,b]` of the pairings with the gradients of the slices:
`(X₁ ∂ₓ + X₂ ∂_y)(primitive q a b)(x) = ∫_{[a,b]} (X₁ ∂ₓ + X₂ ∂_y) q(t,·)(x) dt`. -/
lemma smoothOn.adv (h : smoothOn T q) (k : Icc a b ⊆ Icc 0 T) (X : Panel) (x : Plane) :
    transport X.1 X.2.1 (primitive q a b) x =
      ∫ t in Icc a b, transport X.1 X.2.1 (slice q t) x := by
  simp only [transport,dx,dy,h.pressure_d k]
  rw [integral_add ((h.pressure_cont k x ex).integrableOn_Icc.const_mul _)
    ((h.pressure_cont k x ey).integrableOn_Icc.const_mul _),
    integral_const_mul,integral_const_mul]

namespace Laws
variable (l : Laws T d R q K)
include l

/-- Pointwise time-integrated equation. Under `Laws T d R q K`, for a regular triple `X`,
`[a,b] ⊆ [0,T]`, `a ≤ b` and every point `x`,
`(X₁ ∂ₓ + X₂ ∂_y)(∫_{[a,b]} q(t,·) dt)(x) = ∫_{[a,b]} X(x)·R(t)(x) dt - X(x)·(d(b) - d(a))(x)`,
by the fundamental theorem of calculus applied to `t ↦ X(x)·d(t)(x)`. -/
lemma at_point (k : regular X) (g : Icc a b ⊆ Icc 0 T) (j : a ≤ b) (x : Plane) :
    transport X.1 X.2.1 (primitive q a b) x =
      (∫ t in Icc a b, pair X (R t) x) - pair X (d b-d a) x := by
  have u := section_c (l.cont_pair k) g x
  have v := l.smooth.adv_cont g X x
  have y : ∫ t in a..b, (pair X (R t) x - transport X.1 X.2.1 (slice q t) x) =
      pair X (d b) x - pair X (d a) x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => pair X (d t) x)
    · rw [uIcc_of_le j]
      exact fun t h => l.rate_test t (g h) X x
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le j]
    exact u.sub v
  have z : pair X (d b-d a) x = pair X (d b) x-pair X (d a) x := by
    simp only [pair,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply]
    ring
  rw [intervalIntegral.integral_of_le j,← integral_Icc_eq_integral_Ioc,
    integral_sub (f:=fun t => pair X (R t) x) u.integrableOn_Icc v.integrableOn_Icc] at y
  rw [l.smooth.adv g X x,z,←y,sub_sub_cancel]

/-- Testing the equations with a fixed solenoidal velocity. Under `Laws T d R q K`, let `X` be
a regular triple with `(X₁,X₂)` divergence free (`Free`) and let `a ≤ b` in `[0,T]`. Then
`⟨X, d(b) - d(a)⟩ = ∫_{[a,b]} ⟨X, R(t)⟩ dt`. The time integral is taken first, so the pressure
enters only through the `C¹` integrated scalar `∫_{[a,b]} q(t,·) dt`, whose gradient is
`L²`-orthogonal to `(X₁,X₂)`; no global bound on `∇q` or on `∂ₜ d` is needed. -/
lemma work (k : regular X) (h : Free X.1 X.2.1) (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T)
    (p : a≤b) :
    test X (d b-d a) = ∫ t in Icc a b, test X (R t) := by
  have g := Icc_subset_Icc i.1 j.2
  have e : transport X.1 X.2.1 (primitive q a b) =
      fun x => (∫ t in Icc a b, pair X (R t) x) - pair X (d b-d a) x :=
    funext (l.at_point k g p)
  have y : Integrable (fun x => ∫ t in Icc a b, pair X (R t) x) volume :=
    (l.double k g).integral_prod_right
  have z := pair_int k (reg_sub (l.field _ j) (l.field _ i))
  have w := h.orthogonal (l.smooth.primitive_c g) (e.symm ▸ y.sub z)
  rw [e,integral_sub y z,sub_eq_zero] at w
  exact w.symm.trans (integral_integral_swap
    (f:=fun t => pair X (R t)) (l.double k g)).symm

end Laws

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
variable {X Y Z : Panel} {d R : History} {q : ST → ℝ} {a b c T M K ε t : ℝ}

namespace Laws
variable (l : Laws T d R q K)
include l

/-- Under `Laws T d R q K`, let `X` be a regular triple with `(X₁,X₂)` divergence free (`Free`)
and let `a ≤ b` in `[0,T]`. If `2⟨X, R(t)⟩ ≤ M` for all `t ∈ [a,b]`, then
`2⟨X, d(b) - d(a)⟩ ≤ (b-a) M`. -/
lemma work_le (k : regular X) (h : Free X.1 X.2.1) (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T)
    (p : a≤b) (y : ∀ t ∈ Icc a b, 2*test X (R t) ≤ M) :
    2*test X (d b-d a) ≤ (b-a)*M := by
  rw [l.work k h i j p,←integral_const_mul]
  apply le_trans (setIntegral_mono_on
    ((l.test_time k (Icc_subset_Icc i.1 j.2)).const_mul 2)
    (integrableOn_const (C:=M) measure_Icc_lt_top.ne) measurableSet_Icc y)
  rw [setIntegral_const,Real.volume_real_Icc_of_le p,smul_eq_mul]

/-- `L²` Lipschitz bound in time. Under `Laws T d R q K`, for `a ≤ b` in `[0,T]`,
`‖d(b) - d(a)‖² ≤ (b-a)² K`. It is obtained by testing `Laws.work` with `X = d(b) - d(a)`. -/
lemma lipschitz (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T) (p : a≤b) :
    energy (d b-d a) ≤ (b-a)^2*K := by
  rcases p.eq_or_lt with rfl|p
  · simp [energy,square]
  let X := d b-d a
  have v := reg_sub (l.field b j) (l.field a i)
  have u := (l.free b j).sub (l.free a i)
  have y (t : ℝ) (h : t ∈ Icc a b) :
      2*test X (R t) ≤ energy X/(b-a)+(b-a)*K := by
    have m : t ∈ Icc 0 T := Icc_subset_Icc i.1 j.2 h
    exact (test_le v (l.force t m) (sub_pos.mpr p)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (l.size t m) (sub_nonneg.mpr p.le)) _)
  have w := l.work_le v u i j p.le y
  rw [self,mul_add,mul_div_cancel₀ _ (sub_ne_zero.mpr p.ne')] at w
  linarith only [w]

/-- Under `Laws T d R q K`, for `a < b` in `[0,T]` and `t ∈ [a,b]`,
`2⟨d(b), R(t)⟩ ≤ 2(b-a)K`. This combines the sign condition `⟨d(t), R(t)⟩ ≤ 0`, Young's
inequality for `⟨d(b) - d(t), R(t)⟩` and the Lipschitz bound `Laws.lipschitz`. -/
lemma cost (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T) (p : a<b)
    (t : ℝ) (v : t ∈ Icc a b) : 2*test (d b) (R t) ≤ 2*(b-a)*K := by
  have m : t ∈ Icc 0 T := Icc_subset_Icc i.1 j.2 v
  have r := reg_sub (l.field b j) (l.field t m)
  have y := l.lipschitz m j v.2
  have u : 0 ≤ K := (energy_nn _).trans (l.size _ m)
  have h : energy (d b-d t)/(b-a) ≤ (b-a)*K := by
    rw [div_le_iff₀ (sub_pos.mpr p)]
    apply y.trans
    rw [show (b-a)*K*(b-a) = (b-a)^2*K by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr v.2)
      (sub_le_sub_left v.1 b) 2) u
  have q := test_le r (l.force t m) (sub_pos.mpr p)
  rw [sub_first (l.field b j) (l.field t m) (l.force t m)] at q
  linarith only [q,l.drive t m,h,mul_le_mul_of_nonneg_left (l.size _ m) (sub_nonneg.mpr p.le)]

/-- Quadratic energy increment. Under `Laws T d R q K`, for `a ≤ b` in `[0,T]`,
`‖d(b)‖² - ‖d(a)‖² ≤ 2K(b-a)²`. It follows from polarization and `Laws.work_le` tested with
`X = d(b)`. -/
lemma quadratic (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T) (p : a≤b) :
    energy (d b)-energy (d a) ≤ 2*K*(b-a)^2 := by
  rcases p.eq_or_lt with rfl|p
  · simp
  apply (polarization (l.field b j) (l.field a i)).trans
  exact (l.work_le (l.field _ j) (l.free _ j) i j p.le (l.cost i j p)).trans_eq (by ring)

end Laws

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal
variable {X Y Z : Panel} {d R : History} {q : ST → ℝ} {a b c T M K ε t : ℝ}

/-- A real function with quadratically small increments is nonincreasing: if
`E(b) - E(a) ≤ K(b-a)²` for all `a ≤ b` in `[0,T]` (any real constant `K`), then `E(b) ≤ E(a)`
for all `a ≤ b` in `[0,T]`. The proof bisects `[a,b]` repeatedly, which gives
`E(b) - E(a) ≤ 2⁻ⁿ K(b-a)²` for every `n`. -/
lemma decay {E : ℝ → ℝ}
    (h : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → E b-E a ≤ K*(b-a)^2)
    (i : a ∈ Icc 0 T) (j : b ∈ Icc 0 T) (p : a≤b) : E b ≤ E a := by
  have m (n : ℕ) : E b-E a ≤ (1/2:ℝ)^n * (K*(b-a)^2) := by
    induction n generalizing a b with
    | zero => simpa using h a i b j p
    | succ n ih =>
      let c := (a+b)/2
      have s : a≤c := by unfold c;linarith
      have u : c≤b := by unfold c;linarith
      have w : c ∈ Icc 0 T := ⟨i.1.trans s,u.trans j.2⟩
      have y := add_le_add (ih i w s) (ih w j u)
      unfold c at y
      rw [pow_succ]
      linarith only [y]
  have v := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)).mul_const (K*(b-a)^2)
  rw [zero_mul] at v
  exact sub_nonpos.mp (ge_of_tendsto v (Eventually.of_forall m))

/-- A regular triple `X` (continuous, square-integrable components) with energy `∫ |X|² ≤ 0`
vanishes identically, as a triple of functions. -/
lemma zero_energy (h : regular X) (k : energy X ≤ 0) : X = 0 := by
  have y := k.antisymm (energy_nn _)
  have u := (integral_eq_zero_iff_of_nonneg (sq_nn X) (sq_int h)).mp y
  have a : Continuous (square X) :=
    ((h.1.cont.pow 2).add (h.2.1.cont.pow 2)).add (h.2.2.cont.pow 2)
  have e : square X = 0 := Measure.eq_of_ae_eq u a continuous_zero
  have g (x : Plane) : X.1 x = 0 ∧ X.2.1 x = 0 ∧ X.2.2 x = 0 := by
    have r : (X.1 x)^2+(X.2.1 x)^2+(X.2.2 x)^2=0 := congrFun e x
    refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (X.1 x),sq_nonneg (X.2.1 x),sq_nonneg (X.2.2 x)]
  exact Prod.ext (funext fun x => (g x).1)
    (Prod.ext (funext fun x => (g x).2.1) (funext fun x => (g x).2.2))

/-- Uniqueness for the linear difference system, with pressure eliminated by integration in
time: under `Laws T d R q K`, if `d(0) = 0` then `d(t) = 0` (as a triple of functions on the
plane) for every `t ∈ [0,T]`. It is applied in `unique` (`Proof/CompareFlow.lean`) to the
exponentially damped difference of two classical solutions. -/
theorem Laws.vanish (l : Laws T d R q K) (k : d 0=0) (h : t ∈ Icc 0 T) : d t=0 := by
  have y := decay (E:=fun r => energy (d r)) (K:=2*K) (fun _ i _ j p => l.quadratic i j p)
    (left_mem_Icc.mpr (h.1.trans h.2)) h h.1
  apply zero_energy (l.field _ h)
  apply y.trans
  simp [k,energy,square]

end
end BoussinesqWholePlane.Fiber.Uniqueness
