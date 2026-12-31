/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.EndpointPlane
import BoussinesqWholePlane.Proof.ScalarTransfer
import BoussinesqWholePlane.Proof.TrajectoryBound

/-!
# Localized fields, time weights and the incident amplitude

Fields here are maps `f : P → C([0,T], ℝ)` (`Field P T`) on a normed space `P` of labels, and
`ι : ℝ² → P` is the continuous linear map whose translates `p + ι(ℝ²)` are the physical fibers.
The module supplies three tools for the scalar part of the construction.

* Local energy on fibers. If the restriction of `f` to every fiber near `p` is supported in one
  compact set of area at most `B²` (`Window`, `Tile`), a Gevrey bound `A` for `f` gives an energy
  bound `B * A` at the same radius (`Window.energy`): locally the `L²` representative is the
  multiplier times the indicator of the compact set, and the indicator is never differentiated.
* Time weights. `Fast S ρ r A f` says that `f` vanishes outside `S` and that `f / ρ` has Gevrey
  bound `A` at radius `r`, for a positive continuous weight `ρ` on `[0,T]` (a `Clock`).
  `Weighted w r A f` is the variant for a weight `w p` depending on the label, in which the
  derivatives at `p` are divided by the weight at `p`, held fixed during differentiation.
* The incident amplitude. Along a covector path `k = (x, y)` (`Ray`) the pair `A' = x B`,
  `B' = β A / |k|²`, `A 0 = 0`, `B 0 = 1` is solved by `coupled_initial` (`Ray.Pulse`); `B` is a
  positive homogeneous solution of `(p y')' - q y = 0` with `p = |k|²`, `q = β x`. A family of
  rays (`Beam`) then yields the data `Beam.first` (initial conditions, weight `e * B`) and
  `Beam.last` (two endpoint conditions, weight `N + e * B`) of the transverse scalar problem, and
  `ModeBound.solve` bounds its solution operator `answer` on `Fast` fields.

## Main definitions

* `Window`, `Tile`, `Inside`: compact support conditions along fibers.
* `Clock`, `domin`, `unweight`, `Fast`, `Weighted`: time weights and weighted Gevrey bounds.
* `encode`, `ode`, `Ends`, `answer`: the scalar second-order problem for label-dependent jets.
* `ModeBound`, `modeCost`: hypotheses and constant of the weighted solution estimate.
* `Ray`, `Ray.Pulse`, `Ray.Size`, `Beam`, `Beam.Control`, `Beam.Control.Local`.

## Main results

* `Window.energy`, `Tile.box`, `Tile.more`: the localized energy estimate and its tiles.
* `scalar_response_bound`, `ModeBound.solve`: weighted Gevrey bounds for the scalar solution.
* `coupled_initial`: existence of the pair `(A, B)` by a weighted contraction.
* `Weighted.logarithm`, `Beam.Control.response`, `Beam.Control.localize`, `Beam.Control.head`,
  `Beam.Control.tail`: the amplitude `B` changes by at most a factor two near the base label,
  so the estimates transfer to weights frozen at the label `0`.

These formalize the companion subsections "Localized coefficients and averaging in an angle"
(p. 16), "A covector on the entire time interval" (p. 25), "An inverse that retains small early
values" (p. 27) and "Derivatives with a weight frozen at one label" (p. 29).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}

/-- Compact support along fibers, locally uniformly in the label: `Window ι B f` says that every
`p : P` has a compact set `S ⊂ ℝ²` with `√(area S) ≤ B` such that for all `q` in a neighborhood of
`p` the fiber restriction `x ↦ f (q + ι x)` vanishes (as a function of time) for `x ∉ S`. Only the
square root of the area is charged; this is the support condition of the companion's localized
energy estimate (p. 16). -/
def Window (ι : Hom Plane P) (B : ℝ) (f : Field P T) :=
  ∀ p : P, ∃ S : Set Plane, IsCompact S ∧ √(volume.real S) ≤ B ∧
    ∀ᶠ q in 𝓝 p, ∀ x ∉ S, f (q+ι x) = 0

/-- The fiber restriction of `f` at the label `p` and time `t` as a bounded continuous function on
the plane: `coeffAt ι a p t` is `x ↦ f (p + ι x) t`. The Gevrey bound `a : Bound r A f` supplies
continuity and the sup bound `A`. -/
def coeffAt (ι : Hom Plane P) (a : Bound r A f) (p : P) (t : Time T) : Coeff :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (p+ι x) t)
    ((a.smooth.continuous.comp (continuous_const.add ι.continuous)).eval continuous_const)
    A (fun _ => ((f _).norm_coe_le_norm t).trans (a.value _))

/-- If `f` satisfies `Window ι B f` and `Bound r A f`, then for every label `p` the map
`t ↦ coeffAt ι a p t` is continuous from `[0,T]` into the bounded continuous functions on the
plane with the sup norm (uniform continuity on the compact support set is used). -/
lemma Window.coeff (w : Window ι B f) (a : Bound r A f) (p : P) :
    Continuous (coeffAt ι a p) := by
  obtain ⟨S,c,_,e⟩ := w p
  have h := e.self_of_nhds
  let _ := isCompact_iff_compactSpace.mp c
  let y : C(Time T × S,ℝ) :=
    ⟨fun z => f (p+ι z.2.val) z.1,
      (a.smooth.continuous.comp (continuous_const.add
        (ι.continuous.comp (continuous_subtypeVal.comp continuous_snd)))).eval continuous_fst⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp (y.curry.continuous.continuousAt (x:=t)) ε hε
  refine ⟨δ,hδ,fun {u} hu => lt_of_le_of_lt ?_ (q hu)⟩
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro x
  by_cases e : x ∈ S
  · exact ContinuousMap.dist_apply_le_dist (f:=y.curry u) (g:=y.curry t) ⟨x,e⟩
  change dist (f (p+ι x) u) (f (p+ι x) t) ≤ _
  rw [h x e,_root_.zero_apply,_root_.zero_apply,dist_self]
  exact dist_nonneg

/-- A windowed field with a Gevrey bound is a multiplier: `Window ι B f` and `Bound r A f` give
`Mult ι r A f`, i.e. the bound together with a family `w : P → C([0,T], C_b(ℝ²))` recording the
fiber values `w p t x = f (p + ι x) t`. -/
lemma Window.mult (w : Window ι B f) (a : Bound r A f) : Mult ι r A f :=
  ⟨a,fun p => ⟨_,w.coeff a p⟩,fun _ _ _ => rfl⟩

/-- The indicator function of a compact set `S ⊂ ℝ²` as an element of `L²(ℝ²)`. -/
def windowH {S : Set Plane} (c : IsCompact S) : H :=
  indicatorConstLp 2 c.measurableSet c.measure_lt_top.ne 1

/-- The `L²` class `windowH c` is almost everywhere equal to the indicator function of `S` (value
`1` on `S`, `0` elsewhere). This is `MeasureTheory.indicatorConstLp_coeFn` for `windowH c`. -/
lemma windowH_ae {S : Set Plane} (c : IsCompact S) :
    ⇑(windowH c) =ᵐ[volume] S.indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

/-- The `L²` norm of the indicator of a compact set `S ⊂ ℝ²` is `√(area S)`. This is
`MeasureTheory.norm_indicatorConstLp` with `p = 2` and constant `1`. -/
lemma windowH_norm {S : Set Plane} (c : IsCompact S) :
    ‖windowH c‖ = √(volume.real S) := by
  unfold windowH
  rw [norm_indicatorConstLp (by norm_num) (by simp),norm_one,one_mul]
  norm_num [← Real.sqrt_eq_rpow]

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

/-- Gevrey bounds pass through locally constant linear maps: if `Bound r A v` and every `p` has a
continuous linear map `L` with `‖L‖ ≤ B` such that `u = L ∘ v` on a neighborhood of `p` (`L` may
depend on `p`), then `Bound r (B * A) u`. -/
lemma Bound.local_map {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v : P → U} {u : P → V}
    (h : Bound r A v)
    (k : ∀ p, ∃ L : Hom U V, ‖L‖ ≤ B ∧ u =ᶠ[𝓝 p] ⇑L ∘ v) :
    Bound r (B*A) u := by
  obtain ⟨a,q,m⟩ := h.jets
  have n := (norm_nonneg _).trans (k 0).choose_spec.1
  refine ⟨h.rad,contDiff_iff_contDiffAt.mpr ?_,fun i => B*a i,?_,?_⟩
  · intro p
    obtain ⟨L,_,e⟩ := k p
    exact (L.contDiff.comp h.smooth).contDiffAt.congr_of_eventuallyEq e
  · intro p i
    obtain ⟨L,b,e⟩ := k p
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds,
        L.iteratedFDeriv_comp_left h.smooth.contDiffAt (nat_infty i)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul b (q p i) (norm_nonneg _) n)
  · intro i
    rw [Gevrey.size_factor]
    exact mul_le_mul_of_nonneg_left (m i) n

/-- Restriction of a multiplier path to a compact set `S ⊂ ℝ²`: the continuous linear map from
`C([0,T], C_b(ℝ²))` to `C([0,T], L²(ℝ²))` sending `b` to `t ↦ b t · 1_S`. -/
def windowOp (T : ℝ) {S : Set Plane} (c : IsCompact S) :
    Hom (Path T Coeff) (Path T H) :=
  onPath (Time T) (multiply.flip (windowH c))

/-- The restriction operator `windowOp T c` has norm at most `√(area S)`. -/
lemma windowOp_norm {S : Set Plane} (c : IsCompact S) :
    ‖windowOp T c‖ ≤ √(volume.real S) := by
  apply onPath_bound
  refine (multiply.flip.le_opNorm _).trans ?_
  rw [opNorm_flip,windowH_norm]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) multiply_norm

/-- If `v` records the fiber values of `f` (`Layer ι v f`) and the fiber restriction
`x ↦ f (p + ι x)` vanishes for `x ∉ S`, `S` compact, then at each time `t` the class
`windowOp T c (v p) t` is almost everywhere equal to `x ↦ f (p + ι x) t`. -/
lemma Layer.window {v : P → Path T Coeff} (e : Layer ι v f) {S : Set Plane}
    (c : IsCompact S) {p : P} (k : ∀ x ∉ S, f (p+ι x) = 0) (t : Time T) :
    ⇑(windowOp T c (v p) t) =ᵐ[volume] fun x => f (p+ι x) t := by
  apply (act_ae (v p t) (windowH c)).trans
  filter_upwards [windowH_ae c] with x hx
  rw [e,hx]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h,mul_one]
  rw [k x h,_root_.zero_apply,zero_mul]

/-- Localized energy estimate: if `f` satisfies `Window ι B f` and the Gevrey bound `Bound r A f`,
then `Energy ι r (B * A) f`, i.e. `f` is continuous and is represented on fibers by a family
`u : P → C([0,T], L²(ℝ²))` with `Bound r (B * A) u`. Near each label the representative is the
multiplier restricted to the compact window, an operator of norm at most `B`. -/
theorem Window.energy (w : Window ι B f) (a : Bound r A f) : Energy ι r (B*A) f := by
  obtain ⟨v,l⟩ := (w.mult a).path
  choose S c n e using w
  let u (p : P) := windowOp T (c p) (v p)
  have g : Graph ι u f := fun t p => l.window (c p) (e p).self_of_nhds t
  refine ⟨a.smooth.continuous,u,(l.transfer a).local_map ?_,g⟩
  intro p
  refine ⟨windowOp T (c p),(windowOp_norm _).trans (n p),?_⟩
  filter_upwards [e p] with q hq
  exact ContinuousMap.ext fun t => Lp.ext ((g t q).trans (l.window (c p) hq t).symm)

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

/-- `Tile ι S B` says that fibers meet the set `S ⊂ P` only over a compact set, locally uniformly:
every `p` has a compact `W ⊂ ℝ²` with `√(area W) ≤ B` such that for all `q` near `p` and all
`x ∉ W`, `q + ι x ∉ S`. -/
def Tile (ι : Hom Plane P) (S : Set P) (B : ℝ) :=
  ∀ p : P, ∃ W : Set Plane, IsCompact W ∧ √(volume.real W) ≤ B ∧
    ∀ᶠ q in 𝓝 p, ∀ x ∉ W, q+ι x ∉ S

/-- `Inside S f` says that `f` vanishes outside the set `S`: `f p = 0` for every `p ∉ S`. -/
def Inside {P E : Type*} [Zero E] (S : Set P) (f : P → E) :=
  ∀ p ∉ S, f p = 0

variable {S D : Set P}

/-- A field vanishing outside a tiled set is windowed: `Tile ι S B` and `Inside S f` give
`Window ι B f`. -/
lemma Tile.window (t : Tile ι S B) (a : Inside S f) : Window ι B f := by
  intro p
  obtain ⟨W,c,m,q⟩ := t p
  refine ⟨W,c,m,?_⟩
  filter_upwards [q] with y h
  exact fun x hx => a _ (h x hx)

/-- A tile for `S` is a tile for every subset `D ⊆ S`, with the same constant. -/
lemma Tile.sub (t : Tile ι S B) (k : D ⊆ S) : Tile ι D B := by
  intro p
  obtain ⟨W,c,m,q⟩ := t p
  refine ⟨W,c,m,?_⟩
  filter_upwards [q] with y h
  exact fun x hx e => h x hx (k e)

/-- Adding an unrestricted coordinate keeps a tile: if `Tile ι S B` and `M : ℝ² → ℝ` is any
continuous linear map, then `S × ℝ ⊂ P × ℝ` is tiled by `x ↦ (ι x, M x)` with the same constant
`B`. -/
lemma Tile.more (t : Tile ι S B) (M : Hom Plane ℝ) :
    Tile (ι.prod M) (S ×ˢ (univ : Set ℝ)) B := by
  intro p
  obtain ⟨W,c,m,q⟩ := t p.1
  refine ⟨W,c,m,?_⟩
  filter_upwards [(continuous_fst.tendsto p).eventually q] with y h
  exact fun x hx e => h x hx e.1

/-- Tiles from a bounded projection: if `L : P → ℝ²` is a continuous linear left inverse of `ι`,
`A ≥ 0` and `‖L p‖ ≤ A` (sup norm on `ℝ × ℝ`) for all `p ∈ S`, then `Tile ι S (2 * (A + 1))`. The
window at `p` is the closed square of half-side `A + 1` about `-L p`. -/
lemma Tile.box (L : Hom P Plane) (k : ∀ x, L (ι x) = x) (u : ∀ p ∈ S, ‖L p‖ ≤ A)
    (a : 0≤A) : Tile ι S (2*(A+1)) := by
  intro p
  refine ⟨closedBall (-L p) (A+1),isCompact_closedBall _ _,?_,?_⟩
  · rw [box_size _ (by positivity),Real.sqrt_sq (by positivity)]
  have m : ∀ᶠ y in 𝓝 (L p), ‖y-L p‖<1 := by
      filter_upwards [ball_mem_nhds (L p) (by norm_num : (0:ℝ)<1)] with y hy
      rw [← dist_eq_norm]
      exact hy
  filter_upwards [(L.continuous.tendsto p).eventually m] with q h
  intro x hx i
  apply hx
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  have j := u _ i
  rw [map_add,k] at j
  rw [show x+L p = (L q+x)-(L q-L p) by abel]
  exact (norm_sub_le _ _).trans (add_le_add j h.le)

/-- A field vanishing outside a tiled set, with a Gevrey bound, has an energy bound: `Inside S f`,
`Tile ι S B` and `Bound r A f` give `Energy ι r (B * A) f`. -/
lemma Inside.energy (h : Inside S f) (w : Tile ι S B) (a : Bound r A f) :
    Energy ι r (B*A) f := (w.window h).energy a
/-- A field vanishing outside a tiled set, with `Bound r A f`, satisfies `Mult ι r A f`. -/
lemma Inside.mult (h : Inside S f) (w : Tile ι S B) (a : Bound r A f) :
    Mult ι r A f := (w.window h).mult a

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

/-- A time weight on `[0,T]`: a continuous, strictly positive function `ρ.w : [0,T] → ℝ` (this is
`Transverse.Gauge T`). -/
abbrev Clock (T : ℝ) := Transverse.Gauge T

variable {S : Set P} {ρ ν : Clock T}

/-- `domin ρ ν K` says that the weight `ρ` is at most `K` times the weight `ν` at every time:
`ρ.w t ≤ K * ν.w t` for all `t ∈ [0,T]`. -/
def domin (ρ ν : Clock T) (K : ℝ) := ∀ t, ρ.w t ≤ K*ν.w t

/-- Division by a time weight: `unweight ρ f` is the field `p ↦ f p / ρ.w` (pointwise quotient of
functions of time). -/
def unweight (ρ : Clock T) (f : Field P T) : Field P T := ⇑ρ.input ∘ f

/-- Localized, time-weighted Gevrey bound: `Fast S ρ r A f` says that the field
`f : P → C([0,T], ℝ)` vanishes outside `S ⊂ P` and that `f / ρ.w` satisfies the Gevrey bound
`Bound r A`. In particular `|f p t| ≤ A * ρ.w t` (`Fast.point`). -/
structure Fast (S : Set P) (ρ : Clock T) (r A : ℝ) (f : Field P T) : Prop where
  /-- The field vanishes outside `S`. -/
  support : Inside S f
  /-- The quotient `f / ρ.w` has Gevrey bound `A` at radius `r`. -/
  bound : Bound r A (unweight ρ f)

/-- `Fast S ρ r A` for both components of a vector field `x`. -/
abbrev FastVec (S : Set P) (ρ : Clock T) (r A : ℝ) (x : Vec P T) := Both (Fast S ρ r A) x
/-- `Fast S ρ r A` for each of the three fields of a jet `a` (value, velocity, acceleration). -/
abbrev FastJet (S : Set P) (ρ : Clock T) (r A : ℝ) (a : Jet P T) := Three (Fast S ρ r A) a
/-- `FastVec S ρ r A` for each of the three vector fields of `X`, i.e. `Fast S ρ r A` for all six
scalar components. -/
abbrev FastBody (S : Set P) (ρ : Clock T) (r A : ℝ) (X : Body P T) :=
  Three (FastVec S ρ r A) X

omit [NormedSpace ℝ P] in
/-- A function vanishing outside a closed set `S` vanishes on a neighborhood of every point
`p ∉ S`. -/
lemma Inside.near {Y : Type*} [Zero Y] {u : P → Y} (h : Inside S u) (s : IsClosed S)
    {p : P} (i : p ∉ S) : u =ᶠ[𝓝 p] 0 :=
  Filter.eventuallyEq_of_mem (s.isOpen_compl.mem_nhds i) fun q hq => h q hq

/-- If the field `f` vanishes outside a closed set `S`, so does its directional derivative
`column v f = Df · v` in any fixed direction `v : P`. -/
lemma Inside.col (h : Inside S f) (s : IsClosed S) (v : P) : Inside S (column v f) := by
  intro p i
  unfold column
  rw [(h.near s i).fderiv_eq]
  simp

/-- Multiplication by `a ∈ C([0,T], ℝ)` is an operator of norm at most `B` on `C([0,T], ℝ)`
whenever `‖a‖ ≤ B`. This is `ContinuousLinearMap.opNorm_mul_apply_le` followed by `h`. -/
lemma mul_norm_line {a : Line T} (h : ‖a‖ ≤ B) :
    ‖ContinuousLinearMap.mul ℝ (Line T) a‖ ≤ B :=
  (ContinuousLinearMap.opNorm_mul_apply_le ℝ (Line T) a).trans h

/-- Change of weight: multiplication by `ρ.w / ν.w` on `C([0,T], ℝ)`. -/
def ratioOp (ρ ν : Clock T) : Hom (Line T) (Line T) :=
  ContinuousLinearMap.mul ℝ (Line T) (ν.inv*ρ.w)

/-- The operator `ratioOp ρ ν` converts division by `ρ` into division by `ν`: it sends `z / ρ.w`
to `z / ν.w`. -/
lemma ratio_apply (ρ ν : Clock T) (z : Line T) :
    ratioOp ρ ν (ρ.input z) = ν.input z := by
  change (ν.inv*ρ.w)*ρ.input z = _
  rw [mul_assoc,ρ.undo_input]
  rfl

/-- If `ρ.w ≤ K * ν.w` on `[0,T]` and `K ≥ 0`, then `‖ratioOp ρ ν‖ ≤ K`. -/
lemma ratio_norm (h : domin ρ ν K) (k : 0≤K) : ‖ratioOp ρ ν‖ ≤ K := by
  apply mul_norm_line
  apply (ContinuousMap.norm_le _ k).mpr
  intro t
  have a := ρ.pos t
  have b := ν.pos t
  change ‖(ν.w t)⁻¹ * ρ.w t‖ ≤ K
  rw [Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ b,mul_comm]
  exact h t

/-- The size `A` in `Fast S ρ r A f` is nonnegative. -/
lemma Fast.nn (h : Fast S ρ r A f) : 0≤A := h.bound.nn
/-- The radius `r` in `Fast S ρ r A f` is positive. -/
lemma Fast.rad (h : Fast S ρ r A f) : 0<r := h.bound.rad

/-- Removing the weight: if `Fast S ρ r A f` and `‖ρ.w‖ ≤ B` (sup norm on `[0,T]`), then `f`
itself satisfies `Bound r (B * A)`. -/
lemma Fast.plain (h : Fast S ρ r A f) (b : ‖ρ.w‖ ≤ B) : Bound r (B*A) f := by
  have m := h.bound.map _ (mul_norm_line b)
  have e : (fun p => ContinuousLinearMap.mul ℝ (Line T) ρ.w (unweight ρ f p)) = f :=
    funext fun p => ρ.undo_input (f p)
  rwa [e] at m

/-- A field satisfying `Fast S ρ r A f` is `C^∞` in the label. -/
lemma Fast.reg (h : Fast S ρ r A f) : Reg f := (h.plain le_rfl).smooth

/-- Energy bound for a weighted localized field: `Fast S ρ r A f`, `Tile ι S B` and `‖ρ.w‖ ≤ K`
give `Energy ι r (B * (K * A)) f`. -/
lemma Fast.energy (h : Fast S ρ r A f) (w : Tile ι S B) (b : ‖ρ.w‖ ≤ K) :
    Energy ι r (B*(K*A)) f := h.support.energy w (h.plain b)

/-- Multiplier bound for a weighted localized field: `Fast S ρ r A f`, `Tile ι S B` and
`‖ρ.w‖ ≤ K` give `Mult ι r (K * A) f`. -/
lemma Fast.mult (h : Fast S ρ r A f) (w : Tile ι S B) (b : ‖ρ.w‖ ≤ K) :
    Mult ι r (K*A) f := h.support.mult w (h.plain b)

/-- Change of weight: if `Fast S ρ r A f`, `ρ.w ≤ K * ν.w` on `[0,T]` and `K ≥ 0`, then
`Fast S ν r (K * A) f`. -/
lemma Fast.change (h : Fast S ρ r A f) (b : domin ρ ν K) (k : 0≤K) : Fast S ν r (K*A) f := by
  refine ⟨h.support,?_⟩
  have e : unweight ν f = fun p => ratioOp ρ ν (unweight ρ f p) :=
    funext fun p => (ratio_apply _ _ _).symm
  rw [e]
  exact h.bound.map _ (ratio_norm b k)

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

/-- `Fast` is monotone in the size: `Fast S ρ r A f` and `A ≤ B` give `Fast S ρ r B f`. -/
lemma Fast.mono (h : Fast S ρ r A f) (q : A≤B) : Fast S ρ r B f := ⟨h.support,h.bound.mono q⟩
/-- `Fast` is monotone in the radius: `Fast S ρ r A f` and `0 < s ≤ r` give `Fast S ρ s A f`. -/
lemma Fast.shrink (h : Fast S ρ r A f) (i : 0<s) (q : s≤r) : Fast S ρ s A f :=
  ⟨h.support,h.bound.shrink i q⟩
/-- `Fast` is monotone in the support set: `Fast S ρ r A f` and `S ⊆ D` give `Fast D ρ r A f`. -/
lemma Fast.subset (h : Fast S ρ r A f) {D : Set P} (q : S⊆D) : Fast D ρ r A f :=
  ⟨fun p e => h.support p (fun i => e (q i)),h.bound⟩

/-- The zero field satisfies `Fast S ρ r 0` for every set `S`, weight `ρ` and radius `r > 0`. -/
lemma Fast.zero (hr : 0<r) : Fast S ρ r 0 (0 : Field P T) := by
  refine ⟨fun _ _ => rfl,?_⟩
  have m : unweight ρ (0 : Field P T) = 0 := funext fun _ => map_zero _
  rw [m]
  exact (Bound.const hr (0 : Line T)).mono norm_zero.le

/-- Sums: `Fast S ρ r A f` and `Fast S ρ r B g` give `Fast S ρ r (A + B) (f + g)`. -/
lemma Fast.add (h : Fast S ρ r A f) (k : Fast S ρ r B g) : Fast S ρ r (A+B) (f+g) := by
  refine ⟨fun p i => by rw [Pi.add_apply,h.support p i,k.support p i,zero_add],?_⟩
  have q : unweight ρ (f+g) = unweight ρ f + unweight ρ g := funext fun _ => map_add _ _ _
  rw [q]
  exact h.bound.add k.bound

/-- Differences: `Fast S ρ r A f` and `Fast S ρ r B g` give `Fast S ρ r (A + B) (f - g)`. -/
lemma Fast.sub (h : Fast S ρ r A f) (k : Fast S ρ r B g) : Fast S ρ r (A+B) (f-g) := by
  refine ⟨fun p i => by rw [Pi.sub_apply,h.support p i,k.support p i,sub_zero],?_⟩
  have q : unweight ρ (f-g) = unweight ρ f - unweight ρ g := funext fun _ => map_sub _ _ _
  rw [q]
  exact h.bound.sub k.bound

/-- Scalar multiples: `Fast S ρ r A f` gives `Fast S ρ r (|c| * A) (c • f)` for every real `c`. -/
lemma Fast.scale (h : Fast S ρ r A f) (c : ℝ) : Fast S ρ r (|c| * A) (c • f) := by
  refine ⟨fun p i => by rw [Pi.smul_apply,h.support p i,smul_zero],?_⟩
  have q : unweight ρ (c • f) = c • unweight ρ f := funext fun p => map_smul ρ.input c (f p)
  rw [q]
  exact h.bound.scale c

/-- `Fast S ρ r A f` gives `Fast S ρ r A (-f)`. -/
lemma Fast.neg (h : Fast S ρ r A f) : Fast S ρ r A (-f) := by
  simpa using h.scale (-1)

/-- Product with an unweighted factor: `Fast S ρ r A f` and `Bound r B g` give
`Fast S ρ r (A * B) (f * g)`; the factor `g` need not be localized. -/
lemma Fast.mul (h : Fast S ρ r A f) (k : Bound r B g) : Fast S ρ r (A*B) (f*g) := by
  refine ⟨fun p i => by rw [Pi.mul_apply,h.support p i,zero_mul],?_⟩
  have q : unweight ρ (f*g) = unweight ρ f * g :=
    funext fun p => (mul_assoc ρ.inv (f p) (g p)).symm
  rw [q]
  exact h.bound.mul k

/-- `Fast.mul` with the factors in the other order: `Fast S ρ r A f` and `Bound r B g` give
`Fast S ρ r (B * A) (g * f)`. -/
lemma Fast.mul' (h : Fast S ρ r A f) (k : Bound r B g) : Fast S ρ r (B*A) (g*f) := by
  rw [mul_comm,mul_comm g]
  exact h.mul k

/-- Directional derivatives cost radius: if `Fast S ρ r A f`, `S` is closed, `0 < s < r` and
`‖v‖ ≤ B`, then `column v f = Df · v` satisfies `Fast S ρ s (B * (tax r s * A))`, where
`tax r s = 4r/(r - s)²`. -/
lemma Fast.col (h : Fast S ρ r A f) (l : IsClosed S) (v : P) (i : 0<s) (j : s<r)
    (k : ‖v‖ ≤ B) : Fast S ρ s (B*(tax r s*A)) (column v f) := by
  refine ⟨h.support.col l v,?_⟩
  unfold unweight
  rw [← column_map h.reg]
  exact h.bound.col _ i j k

/-- Pointwise bound: `Fast S ρ r A f` gives `|f p t| ≤ ρ.w t * A` for every label `p` and time
`t ∈ [0,T]`. -/
lemma Fast.point (h : Fast S ρ r A f) (p : P) (t : Time T) : |f p t| ≤ ρ.w t * A := by
  have e := DFunLike.congr_fun (ρ.undo_input (f p)) t
  rw [← e,_root_.mul_apply,abs_mul,abs_of_pos (ρ.pos t)]
  exact mul_le_mul_of_nonneg_left (((unweight ρ f p).norm_coe_le_norm t).trans
    (h.bound.value p)) (ρ.pos t).le

/-- Pointwise bound for label derivatives: if `Fast S ρ r A f`, then for every order `m`, label
`p`, directions `v₁, …, v_m` and time `t`,
`rᵐ/(m!)² · |Dᵐf(p)(v₁, …, v_m)(t)| ≤ ρ.w t * (A * ∏ ‖vᵢ‖)`. -/
lemma Fast.deriv (h : Fast S ρ r A f) (m : ℕ) (p : P) (v : Fin m → P) (t : Time T) :
    Gevrey.weight r m * |iteratedFDeriv ℝ m f p v t| ≤
      ρ.w t * (A * ∏ i, ‖v i‖) := by
  have q := h.bound.nth p m
  unfold unweight at q
  rw [ρ.input.iteratedFDeriv_comp_left h.reg.contDiffAt (nat_infty m)] at q
  let L := ρ.input.compContinuousMultilinearMap (iteratedFDeriv ℝ m f p)
  have e := DFunLike.congr_fun (ρ.undo_input (iteratedFDeriv ℝ m f p v)) t
  rw [← e,_root_.mul_apply,abs_mul,abs_of_pos (ρ.pos t),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (ρ.pos t).le
  calc
    _ ≤ Gevrey.weight r m*(‖L‖*∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_left (((L v).norm_coe_le_norm _).trans (L.le_opNorm _))
        (Gevrey.weight_nonneg h.rad.le m)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right q (by positivity)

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}

/-- Weighted Gevrey bound with a label-dependent weight frozen at the point of evaluation:
`Weighted w r A f` says that there is a sequence `b` with `‖Dⁿ(f / w_p)(p)‖ ≤ b n` for all labels
`p` and orders `n`, where the weight `w_p = (w p).w` of the base point is held fixed while
differentiating in the label (so no derivative falls on the weight), and
`∑_{n<N} rⁿ/(n!)² · b n ≤ A` for all `N`. -/
structure Weighted (w : P → Clock T) (r A : ℝ) (f : Field P T) : Prop where
  /-- The radius `r` is positive. -/
  rad : 0<r
  /-- The field `f` is `C^∞` in the label. -/
  reg : Reg f
  /-- There is an envelope `b n` bounding, at every `p`, the `n`-th label derivative at `p` of
  `f / w_p` with the weight `w_p` of the same point `p` held fixed, and all weighted partial sums
  `∑_{n<N} rⁿ/(n!)² · b n` are at most `A`. -/
  jets : ∃ b : ℕ → ℝ, (∀ p n, ‖iteratedFDeriv ℝ n (unweight (w p) f) p‖ ≤ b n) ∧
    ∀ N, Gevrey.size r N b ≤ A

/-- For a weight not depending on the label and a field vanishing outside `S`,
`Weighted (fun _ => ρ) r A f` is equivalent to `Fast S ρ r A f`. -/
lemma Weighted.const_iff (s : Inside S f) :
    Weighted (fun _ => ρ) r A f ↔ Fast S ρ r A f :=
  ⟨fun a => ⟨s,⟨a.rad,ρ.input.contDiff.comp a.reg,a.jets⟩⟩,
    fun a => ⟨a.rad,a.reg,a.bound.jets⟩⟩

/-- Change of a label-dependent weight: if `Weighted ρ₁ r A f`, `f` vanishes outside the closed
set `S`, `B ≥ 0`, and `(ρ₁ p).w ≤ B * (ρ₂ p).w` on `[0,T]` for every `p ∈ S`, then
`Weighted ρ₂ r (B * A) f`. No comparison is needed off `S`, where `f` vanishes locally. -/
lemma Weighted.change (h : Weighted ρ₁ r A f) (hs : IsClosed S) (a : Inside S f)
    (k : 0≤B) (d : ∀ p ∈ S, domin (ρ₁ p) (ρ₂ p) B) :
    Weighted ρ₂ r (B*A) f := by
  obtain ⟨u,j,q⟩ := h.jets
  refine ⟨h.rad,h.reg,fun n => B*u n,?_,?_⟩
  · intro p n
    by_cases hp : p ∈ S
    · let L := ratioOp (ρ₁ p) (ρ₂ p)
      have e : unweight (ρ₂ p) f = ⇑L ∘ unweight (ρ₁ p) f :=
        funext fun x => (ratio_apply _ _ _).symm
      have b : Reg (unweight (ρ₁ p) f) := (ρ₁ p).input.contDiff.comp h.reg
      rw [e,L.iteratedFDeriv_comp_left b.contDiffAt (nat_infty n)]
      exact (L.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul (ratio_norm (d p hp) k) (j p n) (norm_nonneg _) k)
    have z : unweight (ρ₂ p) f =ᶠ[𝓝 p] 0 := by
      filter_upwards [a.near hs hp] with x e
      change (ρ₂ p).input (f x) = 0
      rw [e,Pi.zero_apply,map_zero]
    rw [(z.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg k ((norm_nonneg _).trans (j p n))
  · intro N
    rw [Gevrey.size_factor]
    exact mul_le_mul_of_nonneg_left (q N) k

/-- From a fixed to a label-dependent weight: if `Fast S ρ r A f`, `S` is closed, `B ≥ 0` and
`ρ.w ≤ B * (ρ₁ p).w` on `[0,T]` for every `p ∈ S`, then `Weighted ρ₁ r (B * A) f`. -/
lemma Fast.weighted (h : Fast S ρ r A f) (hs : IsClosed S) (k : 0≤B)
    (d : ∀ p ∈ S, domin ρ (ρ₁ p) B) : Weighted ρ₁ r (B*A) f :=
  ((Weighted.const_iff h.support).mpr h).change hs h.support k d

/-- From a label-dependent to a fixed weight: if `Weighted ρ₁ r A f`, `f` vanishes outside the
closed set `S`, `B ≥ 0` and `(ρ₁ p).w ≤ B * ρ.w` on `[0,T]` for every `p ∈ S`, then
`Fast S ρ r (B * A) f`. -/
lemma Weighted.fast (h : Weighted ρ₁ r A f) (hs : IsClosed S) (a : Inside S f)
    (k : 0≤B) (d : ∀ p ∈ S, domin (ρ₁ p) ρ B) : Fast S ρ r (B*A) f :=
  (Weighted.const_iff a).mp (h.change hs a k d)

/-- An unweighted Gevrey bound gives a weighted one when the weights are bounded below: if
`Bound r A f`, `B ≥ 0` and `‖1 / (ρ₁ p).w‖ ≤ B` (sup norm on `[0,T]`) for every `p`, then
`Weighted ρ₁ r (B * A) f`. -/
lemma Weighted.of_bound (h : Bound r A f) (k : 0≤B)
    (d : ∀ p, ‖(ρ₁ p).inv‖ ≤ B) : Weighted ρ₁ r (B*A) f := by
  obtain ⟨u,j,q⟩ := h.jets
  refine ⟨h.rad,h.smooth,fun n => B*u n,?_,?_⟩
  · intro p n
    let L := (ρ₁ p).input
    unfold unweight
    rw [L.iteratedFDeriv_comp_left h.smooth.contDiffAt (nat_infty n)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul (mul_norm_line (d p)) (j p n) (norm_nonneg _) k)
  · intro N
    rw [Gevrey.size_factor]
    exact mul_le_mul_of_nonneg_left (q N) k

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}

/-- The values at the label `p` of a triple of fields `a = (a₀, a₁, a₂)`, as the triple
`![a₀ p, a₁ p, a₂ p]` of continuous functions on `[0,T]` (a `Transverse.Jet T`). -/
def encode (a : Jet P T) (p : P) : Transverse.Jet T := ![a.1 p,a.2.1 p,a.2.2 p]
/-- The inverse of `encode`: a family `f : P → Transverse.Jet T` of triples of functions of time,
regrouped as the triple of fields `(p ↦ f p 0, p ↦ f p 1, p ↦ f p 2)`. -/
def decode (f : P → Transverse.Jet T) : Jet P T :=
  (fun p => f p 0,fun p => f p 1,fun p => f p 2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- `encode (decode u) = u` for every family `u : P → Transverse.Jet T`. -/
lemma encode_decode (u : P → Transverse.Jet T) : encode (decode u) = u := by
  funext p i
  fin_cases i <;> rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The map `encode` from triples of fields to families of triples is injective. -/
lemma encode_injective : Function.Injective (encode (P:=P) (T:=T)) := by
  intro a b e
  exact congrArg decode e

/-- The second-order pairing for label-dependent jets: `ode a b = a₀ b₀ + a₁ b₁ + a₂ b₂`
(pointwise products of fields). When `b = (y, y', y'')` and `a = (-q, p', p)` this is
`(p y')' - q y`. -/
def ode (a b : Jet P T) : Field P T :=
  a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- At each label `p`, `ode a b p` is the pairing `Transverse.scalar` of the coefficient triple
`encode a p` with the jet `encode b p`. -/
lemma ode_apply (a b : Jet P T) (p : P) :
    ode a b p = Transverse.scalar (encode a p) (encode b p) := rfl

/-- `Ends ht bc b` says that the triple of fields `b = (y, v, a)` lies in the domain of the
transverse operator at every label: `v` is the time derivative of `y` and `a` that of `v` (in the
integrated sense `Rate`), `y` vanishes at time `0`, and either `y` vanishes at time `T`
(`bc = true`) or `v` vanishes at time `0` (`bc = false`). -/
structure Ends (ht : 0<T) (bc : Bool) (b : Jet P T) : Prop where
  /-- At every label, `b.2.1` is the time derivative of `b.1` and `b.2.2` that of `b.2.1`: each
  difference from the initial value is the time integral of the next component. -/
  run : Varies ht b
  /-- The first component vanishes at time `0` for every label. -/
  init : Gone b.1 (start ht)
  /-- The second boundary condition, for every label: the first component vanishes at time `T` if
  `bc = true`; the second component (the velocity) vanishes at time `0` if `bc = false`. -/
  other : if bc then Gone b.1 (finish ht) else Gone b.2.1 (start ht)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `Ends ht bc b`, then at every label `p` the triple `encode b p` lies in
`Transverse.Domain bc`. -/
lemma Ends.domain (h : Ends ht bc b) (p : P) : Transverse.Domain bc (encode b p) := by
  have q := h.run.pos p
  have j := h.run.vel p
  refine ⟨contPath ht (b.1 p) (b.2.1 p),contPath ht (b.2.1 p) (b.2.2 p),
    (q.eq (start ht)).trans (h.init p),?_,?_⟩
  · have m := h.other
    cases bc
    · exact (j.eq (start ht)).trans (m p)
    · exact (q.eq (finish ht)).trans (m p)
  · intro t
    refine ⟨q.eq t,j.eq t,?_,contPath_d _ _ ht t⟩
    rw [j.eq t]
    exact contPath_d _ _ ht t

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Converse of `Ends.domain`: if `encode b p` lies in `Transverse.Domain bc` for every label `p`
(and `0 < T`), then `Ends ht bc b`. -/
lemma Ends.of_domain (ht : 0<T) (h : ∀ p, Transverse.Domain bc (encode b p)) : Ends ht bc b := by
  constructor
  · constructor <;> intro p <;> obtain ⟨y,v,_,_,j⟩ := h p
    · apply rate_of_deriv (z:=y) (fun t => (j t).1)
      intro t
      have m := (j t).2.2.1
      rw [(j t).2.1] at m
      exact m
    · exact rate_of_deriv (z:=v) (fun t => (j t).2.1) (fun t => (j t).2.2.2)
  · intro p
    obtain ⟨y,v,q,_,j⟩ := h p
    exact ((j (start ht)).1.symm).trans q
  · cases bc
    · change Gone b.2.1 (start ht)
      intro p
      obtain ⟨y,v,_,q,j⟩ := h p
      exact ((j (start ht)).2.1.symm).trans q
    · change Gone b.1 (finish ht)
      intro p
      obtain ⟨y,v,_,q,j⟩ := h p
      exact ((j (finish ht)).1.symm).trans q

/-- The solution of the label-dependent scalar problem as a triple of fields: `answer D f`
regroups `Transverse.response D f`, so its components are `p ↦ y_p`, `p ↦ y_p'`, `p ↦ y_p''`,
where `y_p` solves the equation of the datum `D p` with right-hand side `f p` and boundary
condition `bc`. -/
def answer (D : P → Transverse.Datum T K bc) (f : Field P T) :=
  decode (Transverse.response D f)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Characterization of `answer`: if the coefficient triple of each datum `U' p` is `encode a p`,
then for every field `f` (with `0 < T`) the triple `answer U' f` satisfies `Ends ht bc`, solves
`ode a (answer U' f) = f`, and is the only triple of fields with these two properties. -/
lemma answer_spec (ht : 0<T) (d : ∀ p, (U' p).a = encode a p) (f : Field P T) :
    Ends ht bc (answer U' f) ∧ ode a (answer U' f) = f ∧
    ∀ y, Ends ht bc y → ode a y = f → y = answer U' f := by
  have e := encode_decode (Transverse.response U' f)
  change encode (answer U' f) = _ at e
  refine ⟨Ends.of_domain ht ?_,?_,?_⟩
  · rw [e];exact fun p => (Transverse.response_spec U' f p).1
  · funext p
    rw [ode_apply,e,← d p]
    exact (Transverse.response_spec U' f p).2.1
  · intro y k q
    apply encode_injective
    rw [e]
    funext p
    apply (Transverse.response_spec U' f p).2.2 _ (k.domain p)
    rw [d p,← ode_apply,q]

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}

/-- A triple `(x₁, x₂, x₃)` as a function on `Fin 3`. -/
def triArray {R : Type*} (x : Triple R) : Fin 3 → R := ![x.1,x.2.1,x.2.2]

/-- The sup norm of `triArray x` is at most the (maximum) norm of the triple `x`. -/
lemma tri_bound {R : Type*} [NormedAddCommGroup R] (x : Triple R) : ‖triArray x‖ ≤ 1*‖x‖ := by
  rw [one_mul,pi_norm_le_iff_of_nonempty]
  have e : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans e
  · exact (le_max_right _ _).trans e

/-- `triArray` as a continuous linear map from `R × R × R` to `Fin 3 → R`. -/
def triL (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] : Hom (Triple R) (Fin 3 → R) :=
  (show Triple R →ₗ[ℝ] Fin 3 → R from
    { toFun := triArray
      map_add' := by intro a b; funext i; fin_cases i <;> rfl
      map_smul' := by intro c a; funext i; fin_cases i <;> rfl }).mkContinuous 1 tri_bound

/-- The linear map `triL R` has operator norm at most `1`. -/
lemma tri_norm {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] : ‖triL R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one tri_bound

/-- If each of the three fields of `a` satisfies `High r B` (Gevrey sums of the derivatives of
positive order at most `B`), then the family of triples `encode a` satisfies `High r (3 * B)`. -/
lemma high_encode (h : Three (High r B) a) : High r (3*B) (encode a) := by
  have q := (h.a.pair (h.b.pair h.c)).contract _ tri_norm
  exact q.mono (le_of_eq (by ring))

/-- The `i`-th component of a triple of functions of time, as a continuous linear map. -/
def lineProj (T : ℝ) (i : Fin 3) : Hom (Transverse.Jet T) (Line T) := proj i

/-- The component projection `lineProj T i` has operator norm at most `1`. -/
lemma lineProj_norm (i : Fin 3) : ‖lineProj T i‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u => by rw [one_mul];exact norm_le_pi_norm u i

/-- The time weight of the datum at the label `p`: `gauges D p = (D p).gauge`. -/
def gauges (D : P → Transverse.Datum T K bc) (p : P) := (D p).gauge

/-- Weighted Gevrey bound for the scalar solution, with the weight frozen at the label of
evaluation. Let `T ≥ 0`, `K ≥ 0`, let the data `U' p` have coefficient triples `encode a p`, where
each of the three coefficient fields satisfies `High r B`, and let `f` satisfy
`Weighted (gauges U') r A`. If `3 * price T K * (3 * B) ≤ 1/2`, then each of the three components
of `answer U' f` satisfies `Weighted (gauges U') r (2 * price T K * A)`. This repackages
`Transverse.scalar_gevrey` (companion p. 29). -/
lemma scalar_response_bound (t : 0≤T) (k : 0≤K)
    (d : ∀ p, (U' p).a = encode a p) (b : Three (High r B) a)
    (i : Weighted (gauges U') r A f)
    (s : 3*Transverse.price T K*(3*B) ≤ 1/2) :
    Three (Weighted (gauges U') r (2*Transverse.price T K*A)) (answer U' f) := by
  have e : High r (3*B) (fun p => (U' p).a) := by
    rw [show (fun p => (U' p).a) = encode a from funext d]
    exact high_encode b
  obtain ⟨c,l,m⟩ := e.jets
  obtain ⟨u,v,w⟩ := i.jets
  have p := Transverse.price_nn t k
  obtain ⟨g,z,_,q,n⟩ := Transverse.scalar_gevrey (D:=U') (g:=f) i.rad.le e.smooth i.reg
    (fun p n _ => l p n) v
    (fun N => (mul_le_mul_of_nonneg_left (m N) (by positivity)).trans s)
  have h (j : Fin 3) : Weighted (gauges U') r (2*Transverse.price T K*A)
      (fun x => Transverse.response U' f x j) := by
    let L := lineProj T j
    refine ⟨i.rad,L.contDiff.comp g,z,?_,fun N => (n N).trans
      (mul_le_mul_of_nonneg_left (w N) (by positivity))⟩
    intro x N
    let R := ⇑(U' x).gauge.output ∘ Transverse.response U' f
    change ‖iteratedFDeriv ℝ N (⇑L ∘ R) x‖ ≤ z N
    have a : Reg R := (U' x).gauge.output.contDiff.comp g
    rw [L.iteratedFDeriv_comp_left a.contDiffAt (nat_infty N)]
    apply (L.norm_compContinuousMultilinearMap_le _).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (lineProj_norm j)).trans (q x N)
  exact ⟨h 0,h 1,h 2⟩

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The solution depends only on the coefficients and the right-hand side: if the data have
coefficient triples `encode a`, and both `encode a` and `f` take equal values at the labels `p`
and `q`, then `answer U' f` takes equal values at `p` and `q` (the weights of the two data may
differ). -/
lemma answer_same {p q : P} (d : ∀ p, (U' p).a = encode a p)
    (e : encode a p = encode a q) (b : f p=f q) :
    encode (answer U' f) p = encode (answer U' f) q := by
  unfold answer
  rw [encode_decode]
  apply (Transverse.response_spec U' f q).2.2 _ (Transverse.response_spec U' f p).1
  rw [d q,← e,← d p,← b]
  exact (Transverse.response_spec U' f p).2.1

/-- If `f` vanishes outside `S`, then so do all three components of `answer d f`, for any family
`d` of data. -/
lemma answer_vanish (d : P → Transverse.Datum T K bc) (h : Inside S f) :
    Three (Inside S) (answer d f) := by
  have q (p : P) (i : p ∉ S) : Transverse.response d f p = 0 := by
    unfold Transverse.response
    rw [h p i]
    exact map_zero (d p).linear
  exact ⟨fun p i => congrFun (q p i) 0,fun p i => congrFun (q p i) 1,
    fun p i => congrFun (q p i) 2⟩

/-- The solution operator respects differences of right-hand sides, for any family `d` of data:
`answer d (f - g) = answer d f - answer d g` (componentwise difference of triples). -/
lemma answer_sub (d : P → Transverse.Datum T K bc) (f g : Field P T) :
    answer d (f-g) = answer d f - answer d g := by
  apply encode_injective
  have q (x y : Jet P T) : encode (x-y) = encode x - encode y := by
    funext p i
    fin_cases i <;> rfl
  rw [q]
  unfold answer
  rw [encode_decode,encode_decode,encode_decode]
  funext p
  exact map_sub (d p).linear (f p) (g p)

end

omit [NormedSpace ℝ P] in
/-- Periodicity is inherited by the solution: if the data have coefficient triples `encode a`, the
three coefficient fields are invariant under translation by every element of `Γ`, and so is `f`,
then the three components of `answer U' f` are invariant under translation by `Γ`. -/
lemma answer_repeat (d : ∀ p, (U' p).a = encode a p)
    (e : Recurs Γ a) (h : Repeats Γ f) :
    Recurs Γ (answer U' f) := by
  have q (z : P) (i : z∈Γ) (p : P) : encode a (p+z)=encode a p := by
    unfold encode
    rw [e.a z i,e.b z i,e.c z i]
  have t z i p := answer_same d (q z i p) (h z i p)
  exact ⟨fun z i p => congrFun (t z i p) 0,fun z i p => congrFun (t z i p) 1,
    fun z i p => congrFun (t z i p) 2⟩

/-- Hypotheses under which the scalar solution operator `answer U` is bounded on `Fast S ρ r`
fields (`ModeBound.solve`): the data `U p : Transverse.Datum T K bc` have coefficient triples
`encode a p` with a small positive-order Gevrey size `B`, and on the closed set `S` their own
weights are comparable, within the factor `M` in both directions, to one fixed weight `ρ`. -/
structure ModeBound (S : Set P) (ρ : Clock T) (r B M : ℝ) (a : Jet P T)
    (U : P → Transverse.Datum T K bc) : Prop where
  /-- The set `S` is closed. -/
  closed : IsClosed S
  /-- The time horizon is positive. -/
  time : 0 < T
  /-- The constant `K` of the data is nonnegative. -/
  k : 0 ≤ K
  /-- The comparison factor `M` is nonnegative. -/
  m : 0 ≤ M
  /-- The coefficient triple of the datum at each label `p` consists of the values at `p` of the
  three fields of `a`. -/
  data : ∀ p, (U p).a = encode a p
  /-- Each of the three coefficient fields satisfies `High r B`: the Gevrey sums at radius `r` of
  its label derivatives of positive order are at most `B`. -/
  high : Three (High r B) a
  /-- Smallness of the coefficient variation relative to the solution operator:
  `3 * price T K * (3 * B) ≤ 1/2`. -/
  small : 3*Transverse.price T K*(3*B) ≤ 1/2
  /-- On `S`, the fixed weight is at most `M` times the weight of the datum:
  `ρ.w ≤ M * (U p).gauge.w` on `[0,T]` for `p ∈ S`. -/
  front : ∀ p ∈ S, domin ρ (gauges U p) M
  /-- On `S`, the weight of the datum is at most `M` times the fixed weight:
  `(U p).gauge.w ≤ M * ρ.w` on `[0,T]` for `p ∈ S`. -/
  back : ∀ p ∈ S, domin (gauges U p) ρ M

/-- The constant `2 * price T K * M²` of `ModeBound.solve`: twice the weighted norm bound
`Transverse.price T K` of the scalar solution operator, times one factor `M` for each of the two
changes of weight. -/
def modeCost (T K M : ℝ) := 2*Transverse.price T K*M^2

/-- Weighted bound for the scalar solution with a fixed weight: under `ModeBound S ρ r B M a U'`,
if `Fast S ρ r A f` then each of the three components (solution, velocity, acceleration) of
`answer U' f` satisfies `Fast S ρ r (modeCost T K M * A)`. -/
lemma ModeBound.solve (b : ModeBound S ρ r B M a U') (h : Fast S ρ r A f) :
    FastJet S ρ r (modeCost T K M*A) (answer U' f) := by
  have i := h.weighted b.closed b.m b.front
  have j := scalar_response_bound b.time.le b.k b.data b.high i b.small
  have g := answer_vanish U' h.support
  have c : M*(2*Transverse.price T K*(M*A)) ≤ modeCost T K M*A :=
    le_of_eq (by unfold modeCost;ring)
  exact ⟨(j.a.fast b.closed g.a b.m b.back).mono c,
    (j.b.fast b.closed g.b b.m b.back).mono c,
    (j.c.fast b.closed g.c b.m b.back).mono c⟩

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint intervalIntegral
variable {T K L A B c : ℝ} {ht : 0<T} {f g a b p q u v : Line T}

/-- The exponential `t ↦ exp (c t)` as a continuous function on `[0,T]`. -/
def expo (T c : ℝ) : Line T :=
  ⟨fun t => Real.exp (c*t.val),by fun_prop⟩

/-- The exponential `expo T c` is positive at every time. -/
lemma expo_pos (c : ℝ) (t : Time T) : 0 < expo T c t := Real.exp_pos _

/-- `exp (c t) * exp (-c t) = 1` as an identity in `C([0,T], ℝ)`. -/
lemma expo_inv (T c : ℝ) : expo T c * expo T (-c) = 1 := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (c*t.val)*Real.exp (-c*t.val) = 1
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]

/-- For `c > 0` and every real `t`, `∫₀ᵗ exp (c s) ds = (exp (c t) - 1)/c`. -/
lemma exp_primitive (hc : 0<c) (t : ℝ) :
    ∫ s in (0:ℝ)..t, Real.exp (c*s) = (Real.exp (c*t)-1)/c := by
  have d (s : ℝ) : HasDerivAt (fun x => Real.exp (c*x)/c) (Real.exp (c*s)) s := by
    apply ((((hasDerivAt_id' s).const_mul c).exp).div_const c).congr_deriv
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (f:=fun x => Real.exp (c*x)/c)
    (f':=fun x => Real.exp (c*x)) (fun s _ => d s)
    ((by fun_prop : Continuous (fun x => Real.exp (c*x))).intervalIntegrable _ _)]
  rw [mul_zero,Real.exp_zero,sub_div]

/-- For `0 < T`, `c > 0`, continuous `x` on `[0,T]` and `t ∈ [0,T]`:
`|∫₀ᵗ exp (c s) x s ds| ≤ exp (c t)/c * ‖x‖`. -/
lemma expo_integral (ht : 0<T) (hc : 0<c) (x : Line T) (t : Time T) :
    ‖integrate ht (expo T c * x) t‖ ≤ Real.exp (c*t.val) / c * ‖x‖ := by
  let y := expo T c * x
  have w : ∀ s ∈ Icc 0 t.val,
      ‖Endpoint.extend ht y s‖ ≤ Real.exp (c*s)*‖x‖ := by
    intro s hs
    have j : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans t.property.2⟩
    rw [Endpoint.extend_eq ht _ s j]
    change ‖Real.exp (c*s)*x ⟨s,j⟩‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm _) (Real.exp_pos _).le
  rw [integrated,Endpoint.anti]
  apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
  apply (intervalIntegral.integral_mono_on t.property.1
    ((extend_c ht y).norm.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun s => Real.exp (c*s)*‖x‖)).intervalIntegrable _ _) w).trans
  rw [intervalIntegral.integral_mul_const,exp_primitive hc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hc.le) (norm_nonneg _)

/-- The exponentially damped integration operator on `C([0,T], ℝ)` (the companion's `J_c`):
`damped ht c x t = exp (-c t) ∫₀ᵗ exp (c s) x s ds`. -/
def damped (ht : 0<T) (c : ℝ) : Hom (Line T) (Line T) :=
  ((ContinuousLinearMap.mul ℝ (Line T)) (expo T (-c))).comp
    ((integrate ht).comp ((ContinuousLinearMap.mul ℝ (Line T)) (expo T c)))

/-- For `0 < T` and `c > 0`, the damped integration operator has norm at most `1/c`. -/
lemma damped_bound (ht : 0<T) (hc : 0<c) : ‖damped ht c‖ ≤ 1/c := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖Real.exp (-c*t.val) * integrate ht (expo T c * x) t‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (expo_integral ht hc x t) (Real.exp_pos _).le).trans
  rw [neg_mul,Real.exp_neg]
  exact le_of_eq (by have := Real.exp_pos (c*t.val);field_simp)

/-- Undoing the damping: `exp (c t) * damped ht c x t = ∫₀ᵗ exp (c s) x s ds`, as an identity of
functions on `[0,T]`. -/
lemma damped_apply (ht : 0<T) (c : ℝ) (x : Line T) :
    expo T c * damped ht c x = integrate ht (expo T c*x) := by
  change expo T c * (expo T (-c)*_) = _
  rw [← mul_assoc,expo_inv,one_mul]
  rfl

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint intervalIntegral
variable {T K L A B c : ℝ} {ht : 0<T} {f g a b p q u v : Line T}

/-- Damped integration after multiplication by a coefficient:
`flowOp ht c f x = damped ht c (f * x)`, the operator `J_c(f ·)` of the companion. -/
def flowOp (ht : 0<T) (c : ℝ) (f : Line T) : Hom (Line T) (Line T) :=
  (damped ht c).comp (ContinuousLinearMap.mul ℝ (Line T) f)

/-- For `0 < T`, `c > 0` and `‖f‖ < c`, the operator `flowOp ht c f` is a strict contraction: its
norm is less than `1`. -/
lemma flowOp_bound (ht : 0<T) (hc : 0<c) (h : ‖f‖ < c) : ‖flowOp ht c f‖ < 1 := by
  apply (opNorm_comp_le _ _).trans_lt
  apply (mul_le_mul (damped_bound ht hc) (mul_norm_line (le_refl ‖f‖)) (norm_nonneg _)
    (by positivity)).trans_lt
  rw [one_div,inv_mul_lt_iff₀ hc,mul_one]
  exact h

/-- In undamped variables `flowOp` is integration against `f`:
`exp (c t) * flowOp ht c f x t = ∫₀ᵗ f s * (exp (c s) * x s) ds` on `[0,T]`. -/
lemma flowOp_map (ht : 0<T) (c : ℝ) (f x : Line T) :
    expo T c * flowOp ht c f x = integrate ht (f*(expo T c*x)) := by
  change expo T c * damped ht c (f*x) = _
  rw [damped_apply,mul_left_comm]

/-- The primitive `integrate ht f` vanishes at time `0`. This is
`intervalIntegral.integral_same` for the project operator `integrate`. -/
lemma integrate_zero (ht : 0<T) (f : Line T) : integrate ht f (start ht) = 0 := by
  rw [integrated,Endpoint.anti]
  exact intervalIntegral.integral_same

/-- Existence for a coupled linear system: for `0 < T` and continuous `f`, `g` on `[0,T]` there
are continuous `x`, `y` on `[0,T]` with `x' = f y`, `y' = g x` (in the integrated sense `Rate`),
`x 0 = 0` and `y 0 = 1`. The proof inverts the identity minus a strict contraction after
multiplying the unknowns by `exp (-c t)`, `c = 1 + ‖f‖ + ‖g‖`. It produces the pair `(A, B)` of
`Ray.Pulse` (companion p. 25). -/
theorem coupled_initial (ht : 0<T) (f g : Line T) :
    ∃ x y : Line T, Rate ht x (f*y) ∧ Rate ht y (g*x) ∧
      x (start ht) = 0 ∧ y (start ht) = 1 := by
  let c := 1+‖f‖+‖g‖
  have hc : 0<c := by unfold c;positivity
  have i := flowOp_bound (f:=f) ht hc (by unfold c;linarith [norm_nonneg g])
  have j := flowOp_bound (f:=g) ht hc (by unfold c;linarith [norm_nonneg f])
  let P := flowOp ht c f
  let Q := flowOp ht c g
  have k : ‖Q.comp P‖ < 1 := (opNorm_comp_le Q P).trans_lt
    ((mul_le_of_le_one_right (norm_nonneg Q) i.le).trans_lt j)
  obtain ⟨v,e⟩ :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one k)).2 (expo T (-c))
  let y := expo T c*v
  let x := expo T c*(P v)
  have u : x = integrate ht (f*y) := flowOp_map ht c f v
  have w : y = 1 + integrate ht (g*x) := by
    change v - Q (P v) = expo T (-c) at e
    change expo T c*v = 1+integrate ht (g*(expo T c*(P v)))
    rw [← flowOp_map,← sub_eq_iff_eq_add]
    change _ - expo T c*(Q (P v)) = 1
    rw [← mul_sub,e,expo_inv]
  refine ⟨x,y,?_,?_,?_,?_⟩
  · rw [u]
    exact Rate.integral ht _
  · rw [w]
    have h : Rate ht (1 : Line T) 0 := Rate.const ht 1
    simpa using h.add (Rate.integral ht (g*x))
  · rw [u,integrate_zero]
  · rw [w,_root_.add_apply,integrate_zero,add_zero]
    rfl

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T K L M H β : ℝ} {ht : 0<T} {f g x y v w a b u p q : Line T}

/-- An extension to the whole line that stays positive: `outside ht x y t` is the maximum of
`contPath ht x y t = x 0 + ∫₀ᵗ y` (with `y` extended to `ℝ` by its endpoint values) and half the
value at `t` of the similarly extended `x`. When `x` is positive with derivative `y` it agrees
with `x` on `[0,T]` (`outside_eq`). -/
def outside (ht : 0<T) (x y : Line T) (t : ℝ) :=
  max (contPath ht x y t) (Endpoint.extend ht x t/2)

/-- The function `outside ht x y` is continuous on `ℝ`. -/
lemma outside_c (ht : 0<T) (x y : Line T) : Continuous (outside ht x y) :=
  (contPath_c _ _ _).max ((extend_c ht _).div_const _)

/-- If `x` is positive on `[0,T]`, then `outside ht x y` is positive on all of `ℝ`. -/
lemma outside_pos (ht : 0<T) (y : Line T) (h : ∀ t, 0<x t) (t : ℝ) :
    0 < outside ht x y t := by
  apply lt_of_lt_of_le _ (le_max_right _ _)
  exact half_pos (h (projIcc 0 T ht.le t))

/-- If `x` has time derivative `y` (`Rate ht x y`) and is positive on `[0,T]`, then near every
`t ∈ [0,T]` the function `outside ht x y` coincides with `contPath ht x y`. -/
lemma outside_near (d : Rate ht x y) (h : ∀ t, 0<x t) (t : Time T) :
    outside ht x y =ᶠ[𝓝 t.val] contPath ht x y := by
  have z := isOpen_lt ((extend_c ht x).div_const 2) (contPath_c x y ht)
  apply Filter.eventuallyEq_of_mem (z.mem_nhds ?_)
  · exact fun _ k => max_eq_left (le_of_lt k)
  change Endpoint.extend ht x t.val/2 < contPath ht x y t.val
  rw [Endpoint.extend_eq _ _ _ t.property,d.eq t]
  exact half_lt_self (h t)

/-- If `Rate ht x y` and `x` is positive on `[0,T]`, then `outside ht x y t = x t` for
`t ∈ [0,T]`. -/
lemma outside_eq (d : Rate ht x y) (h : ∀ t, 0<x t) (t : Time T) :
    outside ht x y t.val = x t := (outside_near d h t).eq_of_nhds.trans (d.eq t)

/-- If `Rate ht x y` and `x` is positive on `[0,T]`, then `outside ht x y` has (two-sided)
derivative `y t` at every `t ∈ [0,T]`, including the endpoints. -/
lemma outside_d (d : Rate ht x y) (h : ∀ t, 0<x t) (t : Time T) :
    HasDerivAt (outside ht x y) (y t) t.val :=
  (contPath_d _ _ ht t).congr_of_eventuallyEq (outside_near d h t)

/-- A covector path on `[0,T]` with its first two time derivatives and the one-sided hypotheses of
the comparison lemma: `k = (x, y)` is nowhere zero, `k' = (v, w)`, `k'' = (r, s)`, the initial
bound `k 0 · k' 0 ≥ -M |k 0|²`, the lower bound `k · k'' + β x ≥ -H |k|²`, and `M T + H T² ≤ 1/2`,
where `M, H ≥ 0` and `β` is a real constant. This is the continuous-path form on `[0,T]` of
`Return.Motion` without the amplitudes `A`, `B`. -/
structure Ray (ht : 0<T) (M H β : ℝ) where
  /-- The first component of the covector `k`, a continuous function on `[0,T]`. -/
  x : Line T
  /-- The second component of the covector `k`. -/
  y : Line T
  /-- The time derivative of `x`. -/
  v : Line T
  /-- The time derivative of `y`. -/
  w : Line T
  /-- The second time derivative of `x`. -/
  r : Line T
  /-- The second time derivative of `y`. -/
  s : Line T
  /-- `x' = v` in integrated form: `x t - x 0 = ∫₀ᵗ v`. -/
  dx : Rate ht x v
  /-- `y' = w` in integrated form. -/
  dy : Rate ht y w
  /-- `v' = r` in integrated form. -/
  dv : Rate ht v r
  /-- `w' = s` in integrated form. -/
  dw : Rate ht w s
  /-- The initial-slope constant `M` is nonnegative. -/
  start_nn : 0 ≤ M
  /-- The curvature constant `H` is nonnegative. -/
  load : 0 ≤ H
  /-- The time horizon is short relative to the two constants: `M T + H T² ≤ 1/2`. -/
  budget : M*T + H*T^2 ≤ 1/2
  /-- The covector never vanishes: `x t² + y t² > 0` for all `t ∈ [0,T]`. -/
  nz : ∀ t, 0 < x t^2 + y t^2
  /-- Initial one-sided bound `k 0 · k' 0 ≥ -M |k 0|²`. -/
  resting : -M*(x (start ht)^2+y (start ht)^2) ≤
    x (start ht)*v (start ht) + y (start ht)*w (start ht)
  /-- One-sided bound `k · k'' + β x ≥ -H |k|²` at every time `t ∈ [0,T]`. -/
  curvature : ∀ t, -H*(x t^2+y t^2) ≤ x t*r t+y t*s t+β*x t

namespace Ray
variable (d : Ray ht M H β)

/-- The squared length `|k|² = x² + y²` of the covector, as a function on `[0,T]`; it is the
leading coefficient `p` of the scalar equation. -/
def mass := d.x*d.x + d.y*d.y
/-- The function `2 (x v + y w)`, the time derivative of `|k|²` (see `Ray.dr`). -/
def rate := d.v*d.x+d.x*d.v + (d.w*d.y+d.y*d.w)
/-- The potential `q = β x` of the scalar equation `(p y')' - q y = f`. -/
def potential := β • d.x

/-- Pointwise formula `d.mass t = x t² + y t²`. -/
lemma mass_sq (t : Time T) : d.mass t = d.x t^2 + d.y t^2 := by
  simp only [mass, _root_.add_apply, _root_.mul_apply, pow_two]

/-- The squared length `|k|²` is positive at every time of `[0,T]`. -/
lemma pos (t : Time T) : 0 < d.mass t := (d.mass_sq t).symm ▸ d.nz t

/-- The time derivative of `|k|² = d.mass` is `d.rate`, in the integrated sense `Rate`. -/
lemma dr : Rate ht d.mass d.rate := (d.dx.mul d.dx).add (d.dy.mul d.dy)

/-- The continuous function `β / |k|²` on `[0,T]`. -/
def quotient : Line T := ⟨fun t => β/d.mass t,
   continuous_const.div d.mass.continuous (fun t => (d.pos t).ne')⟩

/-- The amplitude pair of a ray: continuous `a`, `b` on `[0,T]` with `a' = x b`,
`b' = β a / |k|²`, `a 0 = 0` and `b 0 = 1` (the companion's `A`, `B`). Then `b` is a homogeneous
solution of `(p y')' - q y = 0` for `p = |k|²`, `q = β x`, with flux `p b' = β a`. -/
structure Pulse where
  /-- The function `A`, with `β A` the flux `p B'` of the amplitude. -/
  a : Line T
  /-- The amplitude `B`, normalized by `B 0 = 1`; it is positive on `[0,T]` (`Ray.Pulse.positive`)
  and solves the homogeneous equation `(p B')' = q B`. -/
  b : Line T
  /-- `a' = x b` in integrated form. -/
  da : Rate ht a (d.x*b)
  /-- `b' = (β / |k|²) a` in integrated form. -/
  db : Rate ht b (d.quotient*a)
  /-- `a` vanishes at time `0`. -/
  inactive : a (start ht) = 0
  /-- `b` equals `1` at time `0`. -/
  unit : b (start ht) = 1

/-- Every ray has an amplitude pair: `d.Pulse` is nonempty, by `coupled_initial` with `f = x` and
`g = β / |k|²`. -/
lemma launch : Nonempty d.Pulse := by
  obtain ⟨a,b,i,j,f,g⟩ := coupled_initial ht d.x d.quotient
  exact ⟨a,b,i,j,f,g⟩

/-- An amplitude pair of the ray `d`, chosen by `Ray.launch`. -/
def pulse : d.Pulse := d.launch.some

end Ray

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T K L M H β : ℝ} {ht : 0<T} {f g x y v w a b u p q : Line T}

/-- If `Rate ht x y`, then `contPath ht x y t = x t` for every real `t ∈ [0,T]`. -/
lemma Rate.onTime (h : Rate ht x y) {t : ℝ} (e : t ∈ Icc 0 T) :
    contPath ht x y t = x ⟨t,e⟩ := h.eq ⟨t,e⟩

namespace Ray.Pulse
variable {d : Ray ht M H β} (i : d.Pulse)

/-- The flux `β a` of the amplitude; it equals `p b'` for `p = |k|²`. -/
def flux := β • i.a
/-- The time derivative `b' = (β / |k|²) a` of the amplitude. -/
def speed := d.quotient*i.a

/-- Pointwise formula `i.speed t = β * a t / |k t|²`. -/
lemma velocity (t : Time T) : i.speed t = β*i.a t/d.mass t := by
  change β / d.mass t * i.a t = _
  ring

/-- The flux `β a` has time derivative `q b`, with `q = β x` the potential (integrated sense
`Rate`); this is the homogeneous equation `(p b')' = q b`. -/
lemma du : Rate ht i.flux (d.potential*i.b) := by
  rw [Ray.potential,smul_mul_assoc]
  exact i.da.scale _

/-- The `Return.Motion T M H β` of a ray with an amplitude pair: all functions are extended from
`[0,T]` to `ℝ` as initial value plus primitive (`contPath`), and the second derivatives `r`, `s`
by their endpoint values. Through it `Return.Motion.positive` and `Return.Motion.growth` apply to
the amplitude pair (`Ray.Pulse.positive`, `Ray.Pulse.growth`). -/
def path : Return.Motion T M H β where
  X := contPath ht d.x d.v
  Y := contPath ht d.y d.w
  V := contPath ht d.v d.r
  W := contPath ht d.w d.s
  R := Endpoint.extend ht d.r
  S := Endpoint.extend ht d.s
  A := contPath ht i.a (d.x*i.b)
  B := contPath ht i.b i.speed
  time := ht.le
  start := d.start_nn
  load := d.load
  budget := d.budget
  incident := by
    change 0 < contPath ht i.b (d.quotient*i.a) (start ht).val
    rw [i.db.eq,i.unit]
    exact one_pos
  initial := (i.da.eq (start ht)).trans i.inactive
  resting := by
    have z : (0:ℝ) ∈ Icc 0 T := (start ht).property
    rw [d.dx.onTime z,d.dy.onTime z,d.dv.onTime z,d.dw.onTime z]
    exact d.resting
  nz := by
    intro t e
    rw [d.dx.onTime e,d.dy.onTime e]
    exact d.nz _
  dx := by
    intro t e
    rw [d.dv.onTime e]
    exact contPath_d _ _ ht ⟨t,e⟩
  dy := by
    intro t e
    rw [d.dw.onTime e]
    exact contPath_d _ _ ht ⟨t,e⟩
  dv := by
    intro t e
    rw [Endpoint.extend_eq _ _ _ e]
    exact contPath_d _ _ ht ⟨t,e⟩
  dw := by
    intro t e
    rw [Endpoint.extend_eq _ _ _ e]
    exact contPath_d _ _ ht ⟨t,e⟩
  da := by
    intro t e
    rw [d.dx.onTime e,show contPath ht i.b i.speed t=i.b ⟨t,e⟩ from i.db.onTime e]
    exact contPath_d _ _ ht ⟨t,e⟩
  db := by
    intro t e
    rw [i.da.onTime e,d.dx.onTime e,d.dy.onTime e,← d.mass_sq,← i.velocity]
    exact contPath_d _ _ ht ⟨t,e⟩
  curvature := by
    intro t e
    rw [d.dx.onTime e,d.dy.onTime e,Endpoint.extend_eq _ _ _ e,Endpoint.extend_eq _ _ _ e]
    exact d.curvature _

/-- The amplitude `b` is positive on `[0,T]` (from the comparison lemma
`Return.Motion.positive`). -/
lemma positive (t : Time T) : 0 < i.b t := by
  rw [← i.db.eq t]
  exact i.path.positive _ t.property

/-- At `t ∈ [0,T]` the length of the covector of the motion `i.path` is `√(d.mass t) = |k t|`. -/
lemma length_eq (t : Time T) : i.path.length t.val = Real.sqrt (d.mass t) := by
  change Real.sqrt (contPath ht d.x d.v t.val ^ 2 + contPath ht d.y d.w t.val ^ 2) = _
  rw [d.dx.eq t,d.dy.eq t,d.mass_sq]

/-- One-sided comparison of the gradient amplitude `|k| b`: for `s ≤ t` in `[0,T]`,
`|k s| * b s ≤ 2 * (|k t| * b t)`. -/
lemma growth (s t : Time T) (e : s≤t) :
    Real.sqrt (d.mass s)*i.b s ≤ 2*(Real.sqrt (d.mass t)*i.b t) := by
  rw [← i.length_eq,← i.length_eq,← i.db.eq s,← i.db.eq t]
  exact i.path.growth _ _ s.property t.property e

end Ray.Pulse

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T K L M H β : ℝ} {ht : 0<T} {f g x y v w a b u p q : Line T}

namespace Ray
variable {d : Ray ht M H β}

/-- Size bounds for a ray with one constant `L`: `L ≥ max 1 T`, and on `[0,T]` `1/|k|² ≤ L`,
`|(|k|²)'| ≤ L`, `|β x| ≤ L`, and `2 |k t| ≤ L |k s|` for all pairs of times. From these
`Ray.Pulse.datum` derives the bounds of `Transverse.Positive T L` for `p = |k|²`, `q = β x`; the
last one gives `b s ≤ L * b t` for `s ≤ t` (`Ray.Pulse.cmp`). `L` is the companion's `Λ`. -/
structure Size (d : Ray ht M H β) (L : ℝ) : Prop where
  /-- `1 ≤ L`. -/
  one : 1 ≤ L
  /-- `T ≤ L`. -/
  span : T ≤ L
  /-- `1 ≤ L * |k t|²` for all `t`, a lower bound for the leading coefficient. -/
  lower : ∀ t, 1 ≤ L*d.mass t
  /-- The derivative of `|k|²` is bounded by `L` in absolute value. -/
  change : ∀ t, |d.rate t| ≤ L
  /-- The potential `β x` is bounded by `L` in absolute value. -/
  potential : ∀ t, |d.potential t| ≤ L
  /-- The lengths at any two times `s`, `t` satisfy `2 |k t| ≤ L |k s|`. -/
  ratio : ∀ s t, 2*Real.sqrt (d.mass t) ≤ L*Real.sqrt (d.mass s)

namespace Pulse
variable (i : d.Pulse)

/-- Forward comparison of the amplitude: under `d.Size L`, `b s ≤ L * b t` for `s ≤ t` in
`[0,T]`. -/
lemma cmp (h : d.Size L) (s t : Time T) (e : s ≤ t) : i.b s ≤ L*i.b t := by
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (d.pos s))
  apply (i.growth s t e).trans
  linarith only [mul_le_mul_of_nonneg_right (h.ratio s t) (i.positive t).le]

/-- The data of the scalar equation `(p y')' - q y = f` defined by a ray of size `L` and an
amplitude pair: `p = |k|²` and `b` extended positively to `ℝ` by `outside`, `p' = d.rate` and
`q = β x` extended by endpoint values, and flux `u = β a` extended by `contPath`. -/
def datum (h : d.Size L) : Transverse.Positive T L where
  p := outside ht d.mass d.rate
  dp := Endpoint.extend ht d.rate
  q := Endpoint.extend ht d.potential
  b := outside ht i.b i.speed
  u := contPath ht i.flux (d.potential*i.b)
  cp := outside_c _ _ _
  cd := extend_c _ _
  cq := extend_c _ _
  cb := outside_c _ _ _
  cu := contPath_c _ _ _
  hp := outside_pos _ _ d.pos
  hb := outside_pos _ _ i.positive
  time := ht
  one := h.one
  span := h.span
  deriv := by
    intro t e
    rw [Endpoint.extend_eq _ _ _ e]
    exact outside_d d.dr d.pos ⟨t,e⟩
  mode := by
    intro t e
    apply (outside_d i.db i.positive ⟨t,e⟩).congr_deriv
    change i.speed ⟨t,e⟩ = _ / outside ht d.mass d.rate (⟨t,e⟩ : Time T).val
    rw [i.velocity,i.du.onTime e,outside_eq d.dr d.pos]
    rfl
  flux := by
    intro t e
    apply (contPath_d _ _ ht ⟨t,e⟩).congr_deriv
    rw [Endpoint.extend_eq _ _ _ e]
    exact congrArg (d.potential ⟨t,e⟩ * ·) (outside_eq i.db i.positive ⟨t,e⟩).symm
  init := by
    apply (i.du.eq (start ht)).trans
    change β*i.a (start ht) = 0
    rw [i.inactive,mul_zero]
  lower := by
    intro t e
    exact (outside_eq d.dr d.pos ⟨t,e⟩).symm ▸ h.lower ⟨t,e⟩
  change := by
    intro t e
    rw [Endpoint.extend_eq _ _ _ e]
    exact h.change _
  potential := by
    intro t e
    rw [Endpoint.extend_eq _ _ _ e]
    exact h.potential _
  compare := by
    intro s hs t he e
    exact le_trans (outside_eq i.db i.positive ⟨s,hs⟩).le
      ((i.cmp h ⟨s,hs⟩ ⟨t,he⟩ e).trans
        (le_of_eq (congrArg (L*·) (outside_eq i.db i.positive ⟨t,he⟩).symm)))

/-- On `[0,T]` the homogeneous solution of `i.datum h` is the amplitude `b`. -/
lemma datum_b (h : d.Size L) (t : Time T) : (i.datum h).b t.val = i.b t :=
  outside_eq i.db i.positive t

/-- The coefficient triple of `i.datum h` is `(-q, p', p) = (-β x, (|k|²)', |k|²)` as functions on
`[0,T]`. -/
lemma datum_coeff (h : d.Size L) :
    (i.datum h).coeff = ![-d.potential,d.rate,d.mass] := by
  funext j
  apply ContinuousMap.ext
  intro t
  fin_cases j
  · exact congrArg (fun r : ℝ => -r) (Endpoint.extend_eq ht d.potential t.val t.property)
  · exact Endpoint.extend_eq ht d.rate t.val t.property
  · exact outside_eq d.dr d.pos t

end Pulse
end Ray

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {T K L M H β : ℝ} {ht : 0<T} {f g x y v w a b u p q : Line T}

namespace Ray.Pulse
variable {d : Ray ht M H β} (i : d.Pulse)

/-- The second time derivative of the amplitude, `b'' = (q b p - (β a) p') / p²` with `p = |k|²`,
`q = β x`, obtained by differentiating `b' = β a / p`. -/
def accel : Line T :=
  ⟨fun t => ((d.potential*i.b) t*d.mass t-i.flux t*d.rate t) / (d.mass t)^2,
    (((d.potential*i.b).continuous.mul d.mass.continuous).sub
      (i.flux.continuous.mul d.rate.continuous)).div (d.mass.continuous.pow 2)
      (fun t => pow_ne_zero 2 (d.pos t).ne')⟩

/-- The derivative of `i.speed = b'` is `i.accel`, in the integrated sense `Rate`. -/
lemma dv : Rate ht i.speed i.accel := by
  apply rate_of_deriv (z:=contPath ht i.flux (d.potential*i.b) / contPath ht d.mass d.rate)
  · intro t
    rw [Pi.div_apply,i.du.eq t,d.dr.eq t,i.velocity]
    rfl
  intro t
  have j := (contPath_d i.flux (d.potential*i.b) ht t).div
    (contPath_d d.mass d.rate ht t) (by rw [d.dr.eq];exact (d.pos t).ne')
  rw [d.dr.eq t,i.du.eq t] at j
  exact j

/-- The amplitude minus one solves the forced equation: `-q (b - 1) + p' b' + p b'' = q`, for
`p = |k|²` and `q = β x`. -/
lemma second :
    -d.potential*(i.b-1)+d.rate*i.speed+d.mass*i.accel = d.potential := by
  apply ContinuousMap.ext
  intro t
  simp only [_root_.add_apply,_root_.mul_apply,_root_.neg_apply,
    _root_.sub_apply,_root_.one_apply,i.velocity]
  change -d.potential t*(i.b t-1)+d.rate t*(i.flux t/d.mass t)+
    d.mass t*((d.potential t*i.b t*d.mass t-i.flux t*d.rate t)/(d.mass t)^2) = _
  have k := d.pos t
  field_simp
  ring

/-- The triple `(b - 1, b', b'')` lies in the domain of the initial-value problem (`bc = false`):
its components are successive time derivatives, and `b - 1` and `b'` vanish at time `0`. -/
lemma domain : Transverse.Domain false ![i.b-1,i.speed,i.accel] := by
  have q : Rate ht (i.b-1) i.speed := by
    have e : Rate ht (1 : Line T) 0 := Rate.const ht 1
    simpa only [sub_zero,speed] using i.db.sub e
  refine ⟨contPath ht (i.b-1) i.speed,contPath ht i.speed i.accel,?_,?_,?_⟩
  · apply (q.eq (start ht)).trans
    rw [_root_.sub_apply,i.unit,_root_.one_apply,sub_self]
  · apply (i.dv.eq (start ht)).trans
    rw [i.velocity,i.inactive,mul_zero,zero_div]
  intro t
  refine ⟨q.eq t,i.dv.eq t,?_,contPath_d _ _ ht t⟩
  rw [i.dv.eq]
  exact contPath_d _ _ ht t

/-- For a ray of size `L` and any `K > 0`, the solution of the initial-value problem of the datum
`(i.datum s).initial j` (weight `K b`) with right-hand side `q = β x` is the triple
`(b - 1, b', b'')`. -/
lemma solve (s : d.Size L) (j : 0 < K) :
    ((i.datum s).initial j).linear d.potential = ![i.b-1,i.speed,i.accel] := by
  let U := (i.datum s).initial j
  have c : U.a = ![-d.potential,d.rate,d.mass] := i.datum_coeff s
  have q := Transverse.response_spec (fun _ : Unit => U) (fun _ => d.potential) ()
  symm
  apply q.2.2 _ i.domain
  rw [c]
  exact i.second

end Ray.Pulse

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}

/-- A `Weighted` bound controls each derivative separately: `rⁿ/(n!)² · ‖Dⁿ(f / w_p)(p)‖ ≤ A` for
every label `p` and order `n`, the weight `w_p = (ρ₁ p).w` being frozen at `p`. -/
lemma Weighted.nth (h : Weighted ρ₁ r A f) (p : P) (n : ℕ) :
    Gevrey.weight r n * ‖iteratedFDeriv ℝ n (unweight (ρ₁ p) f) p‖ ≤ A := by
  obtain ⟨b,c,d⟩ := h.jets
  exact (mul_le_mul_of_nonneg_left (c p n) (Gevrey.weight_nonneg h.rad.le n)).trans
    ((size_zero_le h.rad.le (fun m => (norm_nonneg _).trans (c p m)) n).trans (d (n+1)))

/-- First-order consequence of `Weighted ρ₁ r A f`: `‖D(f / w_p)(p)‖ ≤ A / r` at every label `p`,
with the weight frozen at `p`. -/
lemma Weighted.first (h : Weighted ρ₁ r A f) (p : P) :
    ‖fderiv ℝ (unweight (ρ₁ p) f) p‖ ≤ A/r := by
  rw [le_div_iff₀ h.rad,mul_comm]
  simpa only [norm_iteratedFDeriv_one,Gevrey.weight,Nat.factorial_one,Nat.cast_one,pow_one,
    one_pow,div_one] using h.nth p 1

/-- Lipschitz bound for the logarithm of a weight that bounds itself: if `Weighted ρ₁ r A f` and
the weight is `(ρ₁ p).w t = f p t + 1` for all `p`, `t`, then
`|log (ρ₁ q).w t - log (ρ₁ p).w t| ≤ A / r * ‖q - p‖` for all labels `p`, `q` and times `t`
(companion p. 29, applied to `f = B - 1`). -/
lemma Weighted.logarithm (h : Weighted ρ₁ r A f)
    (e : ∀ p t, (ρ₁ p).w t = f p t + 1) (p q : P) (t : Time T) :
    |Real.log ((ρ₁ q).w t) - Real.log ((ρ₁ p).w t)| ≤ A/r*‖q-p‖ := by
  let G : P → ℝ := fun x => Real.log ((ρ₁ x).w t)
  let E : Hom (Line T) ℝ := ContinuousMap.evalCLM ℝ t
  have k : ‖E‖ ≤ 1 := opNorm_le_bound _ zero_le_one
    (fun y => by rw [one_mul];exact y.norm_coe_le_norm t)
  have m (x : P) : HasFDerivAt G (E.comp (fderiv ℝ (unweight (ρ₁ x) f) x)) x := by
    have z : Reg (unweight (ρ₁ x) f) := (ρ₁ x).input.contDiff.comp h.reg
    have b := E.hasFDerivAt.comp x ((h.reg.differentiable (by simp)) x).hasFDerivAt
    have j := E.hasFDerivAt.comp x ((z.differentiable (by simp)) x).hasFDerivAt
    have r' := (b.add_const 1).log (by change f x t + 1 ≠ 0; rw [← e]; exact ((ρ₁ x).pos _).ne')
    have e' : G = fun y => Real.log ((E ∘ f) y + 1) := funext fun y => congrArg Real.log (e y t)
    rw [e']
    change HasFDerivAt _ _ x
    convert r' using 1
    have u := b.const_mul (((ρ₁ x).w t)⁻¹)
    change E.comp _ = (f x t+1)⁻¹ • E.comp _
    rw [← e]
    exact j.unique u
  rw [← Real.norm_eq_abs]
  exact (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (m x).differentiableAt) (fun x _ => by
      rw [(m x).fderiv]
      exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) k).trans
        (h.first x))) (mem_univ p) (mem_univ q)

/-- Under the hypotheses of `Weighted.logarithm`, if `A / r * ‖q - p‖ ≤ 1/2` then the weight at
`q` is at most twice the weight at `p` at every time. -/
lemma Weighted.nearby (h : Weighted ρ₁ r A f)
    (e : ∀ p t, (ρ₁ p).w t = f p t + 1) {p q : P} (s : A/r*‖q-p‖ ≤ 1/2) :
    domin (ρ₁ q) (ρ₁ p) 2 := by
  intro t
  rw [←Real.log_le_log_iff ((ρ₁ q).pos t) (mul_pos (by norm_num) ((ρ₁ p).pos t)),
    Real.log_mul (by norm_num) ((ρ₁ p).pos t).ne']
  linarith [(abs_le.mp ((h.logarithm e p q t).trans s)).2,Real.log_two_gt_d9]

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}
variable {H l : ℝ} {β : P → ℝ}

/-- A family of rays indexed by the labels `p : P`, with the constant `β p` depending on the label
and a common size constant `l`, together with common constants `M`, `H`. -/
structure Beam (ht : 0<T) (M H l : ℝ) (β : P → ℝ) where
  /-- The ray at each label `p`, with constant `β p`. -/
  ray : (p : P) → Ray ht M H (β p)
  /-- Every ray of the family satisfies the size bounds `Ray.Size` with the same constant `l`. -/
  size : ∀ p, (ray p).Size l

namespace Beam
variable (d : Beam ht M H l β)

/-- The coefficient triple of fields `(-q, p', p)` of the scalar equation: `p = |k|²`, `q = β x`
at each label. -/
def coeff : Jet P T := (fun p => -(d.ray p).potential,
  fun p => (d.ray p).rate,fun p => (d.ray p).mass)
/-- The potential field `q = β x`; it is the right-hand side of the equation solved by `B - 1`. -/
def source : Field P T := fun p => (d.ray p).potential
/-- The amplitude field `B`: at each label, the component `b` of the chosen amplitude pair. -/
def amp : Field P T := fun p => (d.ray p).pulse.b
/-- The field `A`: at each label, the component `a` of the chosen amplitude pair. -/
def seed : Field P T := fun p => (d.ray p).pulse.a
/-- The time derivative `B'` of the amplitude field. -/
def speed : Field P T := fun p => (d.ray p).pulse.speed
/-- The second time derivative `B''` of the amplitude field. -/
def accel : Field P T := fun p => (d.ray p).pulse.accel
/-- The scalar data `Transverse.Positive T l` of the ray at the label `p`, built from its chosen
amplitude pair. -/
def data (p : P) := (d.ray p).pulse.datum (d.size p)

/-- The datum of the initial-value problem (zero value and zero derivative at time `0`) at the
label `p`, with weight `e * B p` for a constant `e > 0` and with comparison constant `3 l⁴`. -/
def first (u : 0 < e) (p : P) := (d.data p).initial u

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Forward comparison of the amplitude: `B p s ≤ l * B p t` for `s ≤ t` in `[0,T]`. -/
lemma compare (p : P) (s t : Time T) (i : s ≤ t) :
    d.amp p s ≤ l*d.amp p t := (d.ray p).pulse.cmp (d.size p) s t i

/-- The amplitude field is positive at every label and time. -/
lemma amp_pos (p : P) (t : Time T) : 0 < d.amp p t := (d.ray p).pulse.positive t

/-- The amplitude equals `1` at time `0`, at every label. -/
lemma amp_init (p : P) : d.amp p (start ht) = 1 := (d.ray p).pulse.unit

/-- Lower bound `1 ≤ l * B p t` for the amplitude, at every label and time. -/
lemma amp_lower (p : P) (t : Time T) : 1 ≤ l*d.amp p t :=
  (d.amp_init p).symm.le.trans (d.compare p (start ht) t t.property.1)

/-- At each label the coefficient triple of `d.data p` is the value of `d.coeff`. -/
lemma data_coeff (p : P) : (d.data p).coeff = encode d.coeff p :=
  (d.ray p).pulse.datum_coeff (d.size p)

/-- The coefficient triple of the initial-value datum `d.first u p` is `encode d.coeff p`. -/
lemma first_coeff (u : 0 < e) (p : P) : (d.first u p).a = encode d.coeff p := d.data_coeff p

/-- The weight of the datum `d.first u p` is `e * B p t`. -/
lemma gauge_eq (u : 0 < e) (p : P) (t : Time T) :
    (gauges (d.first u) p).w t = e*d.amp p t :=
  congrArg (e*·) ((d.ray p).pulse.datum_b (d.size p) t)

/-- For `e = 1` the weight of the initial-value datum at `p` is the amplitude `B p` itself. -/
lemma gauge_one (p : P) (t : Time T) : (gauges (d.first zero_lt_one) p).w t = d.amp p t := by
  rw [d.gauge_eq,one_mul]

/-- For every `e > 0`, the solution of the initial-value problems `d.first u` with right-hand side
`q = d.source` is `(B - 1, B', B'')`. -/
lemma answer_eq (u : 0 < e) :
    answer (d.first u) d.source = (d.amp-1,d.speed,d.accel) := by
  apply encode_injective
  unfold answer
  rw [encode_decode]
  exact funext fun p => (d.ray p).pulse.solve (d.size p) u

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}
variable {H l : ℝ} {β : P → ℝ}
open Transverse.Positive
namespace Beam
variable (d : Beam ht M H l β)

omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Weights with a floor are admissible: for `e > 0`, `N ≥ 0` and every label `p`, the function
`t ↦ N + e * b t`, with `b` the homogeneous solution of `d.data p`, is an admissible weight
(`Transverse.Positive.Admissible`) for the two-endpoint problem. -/
lemma withFloor (u : 0<e) (z : 0≤N) (p : P) :
    (d.data p).Admissible (fun t => N+e*(d.data p).b t) := by
  let y := d.data p
  have a := y.proportional u
  refine ⟨continuous_const.add a.cw,fun t ht => add_pos_of_nonneg_of_pos z (a.pos t ht),?_,?_⟩
  · intro s hs t ht st
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left z y.one) (a.inc s hs t ht st)
  intro s hs t ht st
  rw [mul_add,mul_add (y.b s),mul_add]
  apply add_le_add _ (a.ratio s hs t ht st)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (y.compare t ht s hs st) z

/-- The datum of the two-endpoint problem (zero values at times `0` and `T`) at the label `p`,
with weight `N + e * B p`, where `e > 0` and `N ≥ 0` is a floor, and with comparison constant
`3 l⁴`. -/
def last (u : 0<e) (z : 0≤N) (p : P) := two_ends (d.withFloor u z p)

/-- The coefficient triple of the two-endpoint datum `d.last u z p` is `encode d.coeff p`. -/
lemma last_coeff (u : 0<e) (z : 0≤N) (p : P) :
    (d.last u z p).a = encode d.coeff p := d.data_coeff p

/-- The weight of the datum `d.last u z p` is `N + e * B p t`. -/
lemma last_w (u : 0<e) (z : 0≤N) (p : P) (t : Time T) :
    (gauges (d.last u z) p).w t = N+e*d.amp p t :=
  congrArg (N+·) (d.gauge_eq u p t)

/-- The reciprocal of the weight `B p` of `d.first zero_lt_one p` has sup norm at most `l` on
`[0,T]`. -/
lemma inv_one (p : P) : ‖(gauges (d.first zero_lt_one) p).inv‖ ≤ l := by
  apply (ContinuousMap.norm_le _ (d.data p).lp.le).mpr
  intro t
  change ‖((gauges (d.first zero_lt_one) p).w t)⁻¹‖ ≤ l
  rw [d.gauge_one,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (d.amp_pos p t)),
    inv_le_iff_one_le_mul₀ (d.amp_pos p t)]
  exact d.amp_lower p t

/-- Lower bound for the weight of `d.first u p`: `e ≤ l * (e * B p t)` at every time. -/
lemma impulse (u : 0<e) (p : P) (t : Time T) :
    e ≤ l*(gauges (d.first u) p).w t := by
  rw [d.gauge_eq,mul_left_comm]
  exact le_mul_of_one_le_right u.le (d.amp_lower p t)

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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}
variable {H l : ℝ} {β : P → ℝ}
open Transverse.Positive
namespace Beam
variable (d : Beam ht M H l β)

/-- Regularity hypotheses on a beam in the label: the potential `q = d.source` has Gevrey bound
`A` at radius `r`, each coefficient field has positive-order Gevrey size at most `B`, and `B` is
small relative to the weighted solution bound `price T (3 l⁴)`. Here `A`, `B` are real constants,
not the amplitude pair. -/
structure Control (d : Beam ht M H l β) (r A B : ℝ) : Prop where
  /-- The potential field `q = β x` satisfies `Bound r A`. -/
  source : Bound r A d.source
  /-- Each of the three coefficient fields `(-q, p', p)` satisfies `High r B`. -/
  high : Three (High r B) d.coeff
  /-- Smallness condition `3 * price T (3 l⁴) * (3 * B) ≤ 1/2` of `scalar_response_bound`. -/
  small : 3*Transverse.price T (constant l)*(3*B) ≤ 1/2

/-- The constant `2 * price T (3 l⁴) * (l * A)` bounding `B - 1`, `B'`, `B''` in the norm weighted
by `B` (`Beam.Control.response`). -/
def charge (T l A : ℝ) := 2*Transverse.price T (constant l)*(l*A)

namespace Control
variable {d} (c : d.Control r A B)

include c
/-- Under `d.Control r A B`, each of `B - 1`, `B'`, `B''` satisfies the `Weighted` Gevrey bound of
radius `r` and size `charge T l A` with respect to the label-dependent weight `B p` frozen at the
label of evaluation. -/
lemma response :
    Three (Weighted (gauges (d.first zero_lt_one)) r (charge T l A))
      (d.amp-1,d.speed,d.accel) := by
  have y := d.data 0
  have h := Weighted.of_bound c.source y.lp.le d.inv_one
  rw [← d.answer_eq zero_lt_one]
  exact scalar_response_bound ht.le (y.lp.le.trans y.large)
    (d.first_coeff zero_lt_one) c.high h c.small

/-- Under `d.Control r A B`, if `charge T l A / r * ‖q - p‖ ≤ 1/2` then `B q t ≤ 2 * B p t` at
every time `t ∈ [0,T]`. -/
lemma close {p q : P} (s : charge T l A/r*‖q-p‖ ≤ 1/2) (t : Time T) :
    d.amp q t ≤ 2*d.amp p t := by
  have h : Weighted (gauges (d.first zero_lt_one)) r (charge T l A) (d.amp-1) := c.response.a
  have e (p : P) (t : Time T) : (gauges (d.first zero_lt_one) p).w t = (d.amp-1) p t + 1 := by
    rw [d.gauge_one,Pi.sub_apply,_root_.sub_apply,Pi.one_apply,_root_.one_apply,
      sub_add_cancel]
  rw [←d.gauge_one q,←d.gauge_one p]
  exact h.nearby e s t

omit c
/-- `Local d S` says that on `S` the amplitude is within a factor two of its value at the label
`0`: for `p ∈ S` and all times `t`, `B p t ≤ 2 * B 0 t` and `B 0 t ≤ 2 * B p t`. -/
def Local (d : Beam ht M H l β) (S : Set P) :=
  ∀ p ∈ S, ∀ t, d.amp p t ≤ 2*d.amp 0 t ∧ d.amp 0 t ≤ 2*d.amp p t

include c
/-- Under `d.Control r A B`, if every `p ∈ S` has the same amplitude as some label `q` with
`charge T l A / r * ‖q‖ ≤ 1/2` (for instance a translate of `p` by a period), then `Local d S`. -/
lemma localize (s : ∀ p ∈ S, ∃ q, d.amp p = d.amp q ∧
    charge T l A/r * ‖q‖ ≤ 1/2) : Local d S := by
  intro p i t
  obtain ⟨q,g,k⟩ := s p i
  rw [g]
  exact ⟨c.close (by rw [sub_zero]; exact k) t,c.close (by rw [zero_sub,norm_neg];exact k) t⟩

/-- Under `d.Control r A B`, for closed `S` with `Local d S` and `e > 0`, the initial-value data
`d.first u` satisfy `ModeBound` on `S` with the weight `e * d.amp 0` (the amplitude at the label
`0`), radius `r`, coefficient size `B` (the constant of `Control`) and comparison factor `2`. -/
lemma head (s : IsClosed S) (a : Local d S) (u : 0<e) :
    ModeBound S (gauges (d.first u) 0) r B 2 d.coeff (d.first u) := by
  have y := d.data 0
  refine ⟨s,ht,y.lp.le.trans y.large,by norm_num,d.first_coeff u,c.high,c.small,?_,?_⟩
  · intro p i t
    rw [d.gauge_eq,d.gauge_eq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (a p i t).2 u.le
  intro p i t
  rw [d.gauge_eq,d.gauge_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a p i t).1 u.le

/-- Under `d.Control r A B`, for closed `S` with `Local d S`, `e > 0` and `N ≥ 0`, the
two-endpoint data `d.last u z` satisfy `ModeBound` on `S` with the weight `N + e * d.amp 0` (the
amplitude at the label `0`), radius `r`, coefficient size `B` (the constant of `Control`) and
comparison factor `2`. -/
lemma tail (s : IsClosed S) (a : Local d S) (u : 0<e) (z : 0≤N) :
    ModeBound S (gauges (d.last u z) 0) r B 2 d.coeff (d.last u z) := by
  have y := d.data 0
  refine ⟨s,ht,y.lp.le.trans y.large,by norm_num,d.last_coeff u z,c.high,c.small,?_,?_⟩
  · intro p i t
    rw [d.last_w,d.last_w]
    linarith only [z,mul_le_mul_of_nonneg_left (a p i t).2 u.le]
  intro p i t
  rw [d.last_w,d.last_w]
  linarith only [z,mul_le_mul_of_nonneg_left (a p i t).1 u.le]

end Control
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
variable {ρ₁ ρ₂ : P → Clock T} {bc : Bool} {U' : P → Transverse.Datum T K bc}
variable {H l : ℝ} {β : P → ℝ}
open Transverse.Positive
namespace Beam
variable (d : Beam ht M H l β)

omit [NormedSpace ℝ P]

/-- If the three coefficient fields of a beam are invariant under translation by every element of
`Γ`, then so is the amplitude field `B`. -/
lemma amp_repeats (h : Recurs Γ d.coeff) : Repeats Γ d.amp := by
  have e : Repeats Γ d.source := by
    intro z i p
    exact neg_injective (h.a z i p)
  have q := answer_repeat (d.first_coeff zero_lt_one) h e
  rw [d.answer_eq] at q
  intro z i p
  exact sub_left_inj.mp (show d.amp (p+z)-1 = d.amp p-1 from q.a z i p)

omit [NormedAddCommGroup P]

/-- At every label, `B'` is the time derivative of `B` and `B''` that of `B'` (integrated sense
`Rate`). -/
lemma runs : Varies ht (d.amp,d.speed,d.accel) :=
  ⟨fun p => (d.ray p).pulse.db,fun p => (d.ray p).pulse.dv⟩

/-- The amplitude solves the homogeneous scalar equation: `-q B + p' B' + p B'' = 0`, i.e.
`ode d.coeff (B, B', B'') = 0`. -/
lemma forced :
    ode d.coeff (d.amp,d.speed,d.accel) = 0 := by
  have q := (answer_spec ht (d.first_coeff zero_lt_one) d.source).2.1
  rw [d.answer_eq] at q
  change -d.source*(d.amp-1)+d.coeff.2.1*d.speed+d.coeff.2.2*d.accel=d.source at q
  change -d.source*d.amp+d.coeff.2.1*d.speed+d.coeff.2.2*d.accel=0
  linear_combination q

end Beam

end
end BoussinesqWholePlane.Fiber
