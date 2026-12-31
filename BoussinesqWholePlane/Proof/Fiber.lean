/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Projection
import BoussinesqWholePlane.Proof.Radii
import BoussinesqWholePlane.Proof.GevreySquare

/-!
# Point values of translation-covariant L² families and frequency-free Gevrey bounds

The scalar unknowns of the construction are produced as smooth maps from a finite-dimensional
parameter space `P` (independent phases) into the real Hilbert space `H = L²(ℝ²)`, or into
`C(I,H)` for a compact time interval `I`. This module turns such a map into an honest function
on `P` and bounds all its derivatives, with constants that do not depend on the linear map
`ι : ℝ² → P` embedding the physical plane into the parameter space (the carrier frequencies).

* Point values: translations `shift a` on `H`, means `sample r` over centred squares of
  half-side `r`, and the dyadic trace estimate `Second.diff`: if the translation orbit of `u`
  is twice differentiable with second derivative `s` at the origin, the means over the squares
  of half-sides `2r` and `r` differ by at most `‖s‖ r`. Hence the means over squares of
  half-side `2⁻ⁿ` converge (`Second.converges`), and a Hahn-Banach extension gives a functional
  `evaluate` of norm at most `2` on `H × Hess` computing the limit (`Second.evaluation`).
* Representatives: if `u (p + ι a) = shift a (u p)` (`Orbit`) and `u` is smooth, Lebesgue
  differentiation shows that `read ι u` is a smooth function on `P` whose restriction to each
  plane `p + ι ℝ²` represents the class `u p` (`Orbit.represents`); `lift` and `lift_graph` are
  the versions with a continuous time dependence, and `Graph.eq_lift` is uniqueness.
* Gevrey calculus: the Gevrey-2 class `Bound r A f` (weights `rⁿ/(n!)²` on the sup norms of the
  iterated derivatives) and its calculus: sums, linear and bilinear images, restriction,
  differentiation with loss `tax r s`, and the first, `ι`-dependent, bound `Bound.readout`.
* Mesh bound: derivatives of representatives represent derivatives. `Mesh ι Γ d` says that for
  `0 < h ≤ 1` the image under `ι` of the square `‖x‖ ≤ h` is covered, modulo the periods `Γ`,
  by at most `(2/h)^d` balls of radius `h`. For a `Γ`-periodic continuous `f` representing `u`,
  an L¹ pigeonhole bound (`Mesh.sup`) and an absorption argument give `Mesh.embed`: a Gevrey
  bound for `f` in terms of the bound for `u` whose constant `3 * price s (d+1)` depends only
  on the radius `s` and on the exponent `d`, not on `ι`.

## Main definitions

* `shift`, `box`, `sample`: translation, indicator of a square, mean over a square.
* `Second`, `jets`, `evaluate`: twice differentiable translation orbits and their point value.
* `Orbit`, `Represents`, `read`; `Covariant`, `Graph`, `lift`: covariance, representation, readout.
* `Bound`, `tax`, `embedCost`: Gevrey-2 bounds and the losses of differentiation and readout.
* `Repeats`, `Mesh`, `nextPeriods`, `cell`, `price`: periodicity, meshes and their cost.

## Main results

* `Second.converges`, `Second.evaluation`: convergence of dyadic means to `evaluate (u,s)`.
* `Orbit.represents`, `lift_graph`, `Graph.eq_lift`: existence and uniqueness of representatives.
* `Bound.bilin`, `Bound.deriv`, `Bound.readout`: Gevrey calculus.
* `Mesh.more`, `Mesh.sup`, `Mesh.jet_bound`, `Mesh.embed`: the frequency-independent bound.

Companion: pages 12-15 of the proof companion (sections "A family of physical planes", "Two
estimates for the same field", "How a Hilbert-space solution gives point values" and "A bound
independent of the physical frequency").
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
/-- The physical plane `ℝ × ℝ`, with the sup norm `‖(x,y)‖ = max |x| |y|`; closed balls are
therefore closed axis-parallel squares. -/
abbrev Plane := ℝ × ℝ
/-- The real Hilbert space `L²(ℝ²)` of (almost-everywhere classes of) real-valued functions on
the plane, with Lebesgue measure (`ScalarL2`). -/
abbrev H := ScalarL2

/-- Translation `u ↦ u(· + a)` on `L²(ℝ²)`, as a continuous linear map; it is a linear isometry
because Lebesgue measure is translation invariant. -/
def shift (a : Plane) : H →L[ℝ] H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : Plane => x+a)
    (measurePreserving_add_right volume a)).toContinuousLinearMap

/-- The class `shift a u` is represented by `x ↦ u (x + a)`: the two agree almost everywhere. -/
lemma shift_ae (a : Plane) (u : H) :
    ⇑(shift a u) =ᵐ[volume] fun x => u (x+a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

/-- If `f` represents `u` almost everywhere, then `x ↦ f (x + a)` represents `shift a u`. -/
lemma shift_eq {u : H} {f : Plane → ℝ} (a : Plane)
    (h : ⇑u =ᵐ[volume] f) :
    ⇑(shift a u) =ᵐ[volume] fun x => f (x+a) :=
  (shift_ae a u).trans (h.comp_tendsto
    (measurePreserving_add_right volume a).quasiMeasurePreserving.tendsto_ae)

/-- Translation by the zero vector is the identity of `L²(ℝ²)`. -/
@[simp] lemma shift_zero (u : H) : shift 0 u = u := by
  apply Lp.ext
  simpa using shift_ae 0 u

/-- Translations compose additively: `shift (a + b) u = shift a (shift b u)`. -/
lemma shift_add (a b : Plane) (u : H) :
    shift (a+b) u = shift a (shift b u) := by
  apply Lp.ext
  apply (shift_ae _ _).trans
  simpa only [add_assoc] using (shift_eq a (shift_ae b u)).symm

/-- Translations preserve the `L²` norm. -/
@[simp] lemma shift_norm (a : Plane) (u : H) : ‖shift a u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (fun x : Plane => x+a)
    (measurePreserving_add_right volume a)).norm_map u

/-- Translations preserve the `L²` inner product: `⟪shift a u, shift a v⟫ = ⟪u, v⟫`. -/
lemma shift_pair (a : Plane) (u v : H) :
    ⟪shift a u,shift a v⟫ = ⟪u,v⟫ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (p:=2) (fun x : Plane => x+a)
    (measurePreserving_add_right volume a)).inner_map_map u v

/-- The adjoint of translation by `a` is translation by `-a`:
`⟪shift a u, v⟫ = ⟪u, shift (-a) v⟫`. -/
lemma shift_back (a : Plane) (u v : H) :
    ⟪shift a u,v⟫ = ⟪u,shift (-a) v⟫ := by
  rw [← shift_pair a u (shift (-a) v),← shift_add,add_neg_cancel,shift_zero]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- In the sup norm of the plane the closed ball of radius `r` about `a` is the square
`[a₁ - r, a₁ + r] × [a₂ - r, a₂ + r]`. This is `closedBall_prod_same` combined with
`Real.closedBall_eq_Icc`. -/
lemma box_eq (a : Plane) (r : ℝ) :
    closedBall a r =
      Icc (a.1-r) (a.1+r) ×ˢ Icc (a.2-r) (a.2+r) := by
  ext x
  simp only [← Real.closedBall_eq_Icc,mem_prod,mem_closedBall,Prod.dist_eq,max_le_iff]

/-- For `r ≥ 0` the square of centre `a` and half-side `r` has Lebesgue measure `(2r)²`. -/
lemma box_size (a : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall a r) = (2*r)^2 := by
  rw [box_eq]
  change (volume.prod volume).real _ = _
  rw [measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

/-- The indicator function of the closed square of centre `x` and half-side `r` (the closed
ball in the sup norm), as an element of `L²(ℝ²)`. -/
def box (x : Plane) (r : ℝ) : H := indicatorConstLp 2 measurableSet_closedBall
  (measure_closedBall_lt_top (μ:=volume) (x:=x) (r:=r)).ne 1

/-- The class `box x r` is represented almost everywhere by the indicator of the closed square
of centre `x` and half-side `r`. -/
lemma box_ae (x : Plane) (r : ℝ) :
    ⇑(box x r) =ᵐ[volume] (closedBall x r).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

/-- For `r ≥ 0` the indicator of a square of half-side `r` has `L²` norm `2r`. -/
lemma box_norm (x : Plane) {r : ℝ} (hr : 0 ≤ r) : ‖box x r‖ = 2*r := by
  unfold box
  rw [norm_indicatorConstLp (by norm_num) (by simp),box_size x hr,norm_one,one_mul]
  norm_num [← Real.sqrt_eq_rpow,Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)]

/-- The indicator of the square centred at `x` is the translate by `-x` of the indicator of the
square centred at the origin: `shift (-x) (box 0 r) = box x r`. -/
lemma translate_box (x : Plane) (r : ℝ) : shift (-x) (box 0 r) = box x r := by
  apply Lp.ext
  apply (shift_eq _ (box_ae _ _)).trans
  apply EventuallyEq.trans _ (box_ae _ _).symm
  exact Eventually.of_forall fun y => by
    simp [Set.indicator,mem_closedBall,← sub_eq_add_neg,dist_eq_norm]

/-- The functional `u ↦ (2r)⁻² ⟪box 0 r, u⟫` on `L²(ℝ²)`: for `r > 0` it is the mean of `u` over
the square of half-side `r` centred at the origin. -/
def sample (r : ℝ) : H →L[ℝ] ℝ :=
  ((2*r)^2)⁻¹ • innerSL ℝ (box 0 r)

/-- Unfolding of `sample`: `sample r u = ((2r)²)⁻¹ * ⟪box 0 r, u⟫`. -/
lemma sample_apply (r : ℝ) (u : H) : sample r u = ((2*r)^2)⁻¹ * ⟪box 0 r,u⟫ := rfl

/-- Cauchy-Schwarz for the mean over a square: for `r > 0`, `|sample r u| ≤ ‖u‖ / (2r)`. -/
lemma sample_est {r : ℝ} (hr : 0 < r) (u : H) :
    ‖sample r u‖ ≤ ‖u‖/(2*r) := by
  rw [sample_apply,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((2*r)^2)⁻¹)]
  apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans
  rw [box_norm 0 hr.le]
  exact le_of_eq (by field_simp)

/-- For `r > 0`, sampling the translate `shift x u` gives the mean of (the representative of)
`u` over the closed square of centre `x` and half-side `r`. -/
lemma sample_average {r : ℝ} (hr : 0 < r) (u : H) (x : Plane) :
    sample r (shift x u) = ⨍ y in closedBall x r, u y := by
  have s := shift_back (-x) (box 0 r) u
  rw [neg_neg,translate_box] at s
  rw [sample_apply,← s,setAverage_eq,box_size _ hr.le]
  unfold box
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The indicator of the interval `[c - r, c + r]`, evaluated at `x`: it is `1` if
`|x - c| ≤ r` and `0` otherwise. -/
def win (r c x : ℝ) := if |x-c| ≤ r then (1:ℝ) else 0

/-- For `r ≥ 0` and `x ≠ 0` the indicator of `[-2r, 2r]` at `x` is the sum of the indicators of
the two halves `[0, 2r]` and `[-2r, 0]`. -/
lemma win_sum {r x : ℝ} (hr : 0 ≤ r) (hx : x ≠ 0) :
    win (2*r) 0 x = win r r x + win r (-r) x := by
  unfold win
  simp only [abs_le]
  split_ifs <;> first | norm_num1; done | exfalso; grind

/-- Almost everywhere `box a r` is the product of the one-dimensional windows
`win r a.1 x.1 * win r a.2 x.2`. -/
lemma square_ae (a : Plane) (r : ℝ) :
    ⇑(box a r) =ᵐ[volume] fun x => win r a.1 x.1 * win r a.2 x.2 := by
  apply (box_ae _ _).trans
  exact Eventually.of_forall fun x => by
    simp only [Set.indicator,win,mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq]
    split_ifs <;> simp_all

/-- For `r ≥ 0` the indicator of the square of half-side `2r` centred at the origin is, in
`L²(ℝ²)`, the sum of the indicators of its four quarter squares of half-side `r`, centred at
`(r,r)`, `(-r,-r)`, `(r,-r)` and `(-r,r)`. -/
lemma box_halves {r : ℝ} (hr : 0 ≤ r) :
    box 0 (2*r) = box (r,r) r + box (-(r,r)) r + (box (r,-r) r + box (-(r,-r)) r) := by
  have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  have e : ∀ᵐ x : Plane ∂volume, x.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae nz
  have f : ∀ᵐ x : Plane ∂volume, x.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae nz
  have add {u v : H} {b c : Plane → ℝ} (p : ⇑u =ᵐ[volume] b) (q : ⇑v =ᵐ[volume] c) :
      ⇑(u+v) =ᵐ[volume] fun x => b x + c x := (Lp.coeFn_add _ _).trans (p.add q)
  apply Lp.ext
  apply (square_ae _ _).trans
  apply EventuallyEq.trans _ (add (add (square_ae _ _) (square_ae _ _))
    (add (square_ae _ _) (square_ae _ _))).symm
  filter_upwards [e,f] with x s t
  simp only [Prod.fst_zero,Prod.snd_zero,Prod.fst_neg,Prod.snd_neg,neg_neg,
    win_sum hr s,win_sum hr t]
  ring

/-- The symmetric sum of translates `shift a u + shift (-a) u`. -/
def pairShift (a : Plane) (u : H) := shift a u + shift (-a) u

/-- Pairing with a translated square equals pairing the translated function with the centred
square: `⟪box x r, u⟫ = ⟪box 0 r, shift x u⟫`. -/
lemma box_inner (x : Plane) (r : ℝ) (u : H) :
    ⟪box x r,u⟫ = ⟪box 0 r,shift x u⟫ := by
  rw [← translate_box x,shift_back,neg_neg]

/-- Dyadic refinement of means: for `r > 0` the mean of `u` over the centred square of
half-side `2r` is one quarter of the mean over the centred square of half-side `r` of
`pairShift (r,r) u + pairShift (r,-r) u`, the sum of the four diagonal translates of `u`. -/
lemma sample_halves {r : ℝ} (hr : 0 < r) (u : H) :
    sample (2*r) u = sample r (pairShift (r,r) u + pairShift (r,-r) u)/4 := by
  rw [sample_apply,box_halves hr.le,sample_apply]
  simp only [inner_add_left,box_inner (r,r),box_inner (-(r,r)),box_inner (r,-r),
    box_inner (-(r,-r)),pairShift,inner_add_right]
  field_simp
  ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quadratic Taylor remainder from a linear bound on the derivative at `0`. Let `f : E → F`
between real normed spaces have Fréchet derivative `g x` at every `x`, and suppose
`‖g x - g 0‖ ≤ B ‖x‖` for all `x`, with `B ≥ 0`. Then `‖f v - g 0 v - f 0‖ ≤ B ‖v‖²` for all
`v`. This is `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` on the closed ball of
radius `‖v‖` about `0`, with `φ = g 0` and `C = B ‖v‖`. -/
lemma quadratic_diff {f : E → F} {g : E → E →L[ℝ] F} {B : ℝ}
    (d : ∀ x, HasFDerivAt f (g x) x)
    (b : ∀ x, ‖g x-g 0‖ ≤ B*‖x‖) (p : 0 ≤ B) (v : E) :
    ‖f v - g 0 v - f 0‖ ≤ B * ‖v‖^2 := by
  have l (x : E) (hx : x ∈ closedBall (0:E) ‖v‖) : ‖g x - g 0‖ ≤ B * ‖v‖ :=
    (b x).trans (mul_le_mul_of_nonneg_left (by simpa using hx) p)
  have w := (convex_closedBall (0:E) ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => (d x).hasFDerivWithinAt) l (show (0:E) ∈ closedBall (0:E) ‖v‖ by simp)
    (show v ∈ closedBall (0:E) ‖v‖ by simp)
  rwa [sub_zero,sub_right_comm,mul_assoc,← pow_two] at w

/-- The space of continuous bilinear maps `ℝ² × ℝ² → L²(ℝ²)` (curried), in which second
derivatives of translation orbits take their values. -/
abbrev Hess := Plane →L[ℝ] Plane →L[ℝ] H
/-- Postcomposition with the translation `shift x`, acting on continuous linear maps
`ℝ² → L²(ℝ²)`: `onJet x v = shift x ∘ v`. -/
def onJet (x : Plane) : (Plane →L[ℝ] H) →L[ℝ] (Plane →L[ℝ] H) :=
  compL ℝ Plane H H (shift x)

/-- Postcomposition with a translation does not increase the operator norm:
`‖onJet x v‖ ≤ ‖v‖`. -/
lemma onJet_norm (x : Plane) (v : Plane →L[ℝ] H) :
    ‖onJet x v‖ ≤ ‖v‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  change ‖shift x (v a)‖ ≤ _
  rw [shift_norm]
  exact v.le_opNorm a

/-- `Second u d s` says that the translation orbit `x ↦ shift x u` of `u ∈ L²(ℝ²)` is twice
Fréchet differentiable on the plane, with first derivative `d` and second derivative `s` at
the origin, the derivatives at any other point `a` being their translates by `a`. -/
structure Second (u : H) (d : Plane →L[ℝ] H) (s : Hess) : Prop where
  /-- The orbit `x ↦ shift x u` has Fréchet derivative `shift a ∘ d` at every point `a`. -/
  first : ∀ a, HasFDerivAt (fun x => shift x u) (onJet a d) a
  /-- The map `x ↦ shift x ∘ d` has Fréchet derivative `h ↦ shift a ∘ s h` at every point
  `a`. -/
  second : ∀ a, HasFDerivAt (fun x => onJet x d) ((onJet a).comp s) a

namespace Second
variable {u : H} {d : Plane →L[ℝ] H} {s : Hess} (b : Second u d s)
include b

/-- Quadratic Taylor remainder for a twice differentiable translation orbit: if
`Second u d s` then `‖shift x u - d x - u‖ ≤ ‖s‖ ‖x‖²` for every `x` (here `onJet 0 d x` is
`d x`). -/
lemma single (x : Plane) :
    ‖shift x u - onJet 0 d x - u‖ ≤ ‖s‖ * ‖x‖^2 := by
  have l (y : Plane) (_ : y ∈ univ) : ‖(onJet y).comp s‖ ≤ ‖s‖ :=
    opNorm_le_bound _ (norm_nonneg s) fun a => (onJet_norm y (s a)).trans (s.le_opNorm _)
  have w (y : Plane) : ‖onJet y d - onJet 0 d‖ ≤ ‖s‖ * ‖y‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (b.second z).hasFDerivWithinAt) l (convex_univ)
      (mem_univ 0) (mem_univ y)
    simpa only [sub_zero] using h
  simpa only [shift_zero] using quadratic_diff b.first w (norm_nonneg s) x

/-- Symmetric second difference: if `Second u d s` then
`‖shift x u + shift (-x) u - 2u‖ ≤ 2 ‖s‖ ‖x‖²` for every `x`; the first-order terms cancel. -/
lemma symmetric (x : Plane) :
    ‖pairShift x u - (2:ℝ) • u‖ ≤ 2 * ‖s‖ * ‖x‖^2 := by
  have h := (norm_add_le _ _).trans (add_le_add (b.single x) (b.single (-x)))
  rw [norm_neg,map_neg] at h
  unfold pairShift
  rwa [show shift x u + shift (-x) u - (2:ℝ) • u =
    shift x u - onJet 0 d x - u + (shift (-x) u - -onJet 0 d x - u) by rw [two_smul]; abel,
    show 2*‖s‖*‖x‖^2= ‖s‖*‖x‖^2+‖s‖*‖x‖^2 by ring]

end Second

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The dyadic scale `2⁻ⁿ`, used as the half-side of the sampling squares. -/
def scale (n : ℕ) : ℝ := (1/2:ℝ)^n
/-- The dyadic scales `2⁻ⁿ` are positive. -/
lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

/-- The dyadic scales `2⁻ⁿ` tend to `0` from the right, i.e. within `(0, ∞)`. -/
lemma scale_limit : Tendsto scale atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
       ,Eventually.of_forall scale_pos⟩

/-- Lebesgue differentiation along dyadic squares: for every `u ∈ L²(ℝ²)` and almost every
`a`, the means of `u` over the squares of centre `a` and half-side `2⁻ⁿ`, written as
`sample (scale n) (shift a u)`, converge to the value `u a` of the chosen representative. -/
lemma sample_ae (u : H) : ∀ᵐ a : Plane ∂volume,
    Tendsto (fun n => sample (scale n) (shift a u)) atTop (𝓝 (u a)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
    ((Lp.memLp u).locallyIntegrable (by norm_num)) 1] with x h
  simp_rw [sample_average (scale_pos _)]
  exact h (fun _ => x) scale scale_limit (Eventually.of_forall fun i =>
    mem_closedBall_self (by simpa using (scale_pos i).le))

namespace Second
variable {u : H} {d : Plane →L[ℝ] H} {s : Hess} (b : Second u d s)
include b

/-- Dyadic trace estimate: if `Second u d s` and `r > 0`, the means of `u` over the centred
squares of half-sides `2r` and `r` differ by at most `‖s‖ r`. -/
lemma diff {r : ℝ} (hr : 0 < r) :
    dist (sample (2*r) u) (sample r u) ≤ ‖s‖ * r := by
  have p := b.symmetric (r,r)
  have q := b.symmetric (r,-r)
  simp only [Prod.norm_def,norm_neg,Real.norm_eq_abs,abs_of_pos hr,max_self] at p q
  let z := (pairShift (r,r) u - (2:ℝ) • u) + (pairShift (r,-r) u - (2:ℝ) • u)
  have h : ‖z‖ ≤ 4*‖s‖*r^2 := (norm_add_le _ _).trans ((add_le_add p q).trans
    (le_of_eq (by ring)))
  have k := (sample_est hr z).trans (div_le_div_of_nonneg_right h (by positivity))
  have e : sample (2*r) u - sample r u = sample r z / 4 := by
    rw [sample_halves hr]
    simp only [z,map_add,map_sub,map_smul,smul_eq_mul]
    ring
  rw [dist_eq_norm,e,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  apply (div_le_div_of_nonneg_right k (by norm_num : (0:ℝ) ≤ 4)).trans
  field_simp
  nlinarith [norm_nonneg s]

/-- If `Second u d s`, the means `sample (2⁻ⁿ) u` over shrinking centred squares converge to a
real number `y` with `|y| ≤ 2 ‖(u,s)‖`, where `‖(u,s)‖ = max ‖u‖ ‖s‖`: the differences are
summable by `Second.diff` and the first mean is at most `‖u‖ / 2`. -/
lemma converges : ∃ y, Tendsto (fun n => sample (scale n) u) atTop (𝓝 y) ∧
    ‖y‖ ≤ 2 * ‖(u,s)‖ := by
  have c (n : ℕ) :
      dist (sample (scale n) u) (sample (scale (n+1)) u) ≤ (‖s‖/2)*(1/2:ℝ)^n := by
    have h := b.diff (scale_pos (n+1))
    rw [show 2*scale (n+1) = scale n by unfold scale; rw [pow_succ];ring] at h
    exact h.trans (le_of_eq (by unfold scale; rw [pow_succ];ring))
  obtain ⟨y,h⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (‖s‖/2) (by norm_num) c)
  refine ⟨y,h,?_⟩
  have e := dist_le_of_le_geometric_of_tendsto (1/2) (‖s‖/2) (by norm_num) c h 0
  rw [dist_comm,dist_eq_norm] at e
  have g := (norm_sub_norm_le y (sample (scale 0) u)).trans e
  have k := sample_est (scale_pos 0) u
  norm_num [scale] at k g
  rw [Prod.norm_def,Real.norm_eq_abs]
  linarith [le_max_left ‖u‖ ‖s‖,le_max_right ‖u‖ ‖s‖,norm_nonneg u]

end Second

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The linear subspace of `H × Hess` consisting of the pairs `(u, s)` for which some `d`
satisfies `Second u d s`: functions with twice differentiable translation orbit, paired with
their second translation derivative at the origin. -/
def jets : Submodule ℝ (H × Hess) where
  carrier := {x | ∃ d, Second x.1 d x.2}
  zero_mem' := by
    refine ⟨0,fun a => ?_,fun a => ?_⟩
    · simpa only [Prod.fst_zero,map_zero] using
        (hasFDerivAt_const (𝕜:=ℝ) (0:H) a)
    · simpa only [Prod.snd_zero,map_zero,comp_zero] using
        (hasFDerivAt_const (𝕜:=ℝ) (0:Plane →L[ℝ] H) a)
  add_mem' := by
    rintro x y ⟨d,b⟩ ⟨e,c⟩
    refine ⟨d+e,fun a => ?_,fun a => ?_⟩
    · simp only [Prod.fst_add,map_add]
      exact (b.first a).add (c.first a)
    · simp only [Prod.snd_add,map_add,comp_add]
      exact (b.second a).add (c.second a)
  smul_mem' := by
    rintro r x ⟨d,b⟩
    refine ⟨r • d,fun a => ?_,fun a => ?_⟩
    · simp only [Prod.smul_fst,map_smul]
      exact (b.first a).const_smul r
    · simp only [Prod.smul_snd,map_smul,comp_smul]
      exact (b.second a).const_smul r

/-- For `x = (u, s)` in `jets` the dyadic means `sample (2⁻ⁿ) u` converge to a real number `y`
with `|y| ≤ 2 ‖x‖` (restatement of `Second.converges` on the subspace). -/
lemma jets_spec (x : jets) : ∃ y, Tendsto (fun n => sample (scale n) x.val.1) atTop (𝓝 y) ∧
    ‖y‖ ≤ 2 * ‖x.val‖ := x.property.choose_spec.converges

/-- The linear functional on `jets` sending `(u, s)` to the limit of the dyadic means
`sample (2⁻ⁿ) u`, i.e. to the point value of `u` at the origin. -/
def pointLinear : jets →ₗ[ℝ] ℝ where
  toFun x := (jets_spec x).choose
  map_add' x y := by
    refine tendsto_nhds_unique (jets_spec _).choose_spec.1 ?_
    simpa only [Submodule.coe_add,Prod.fst_add,map_add] using
      (Tendsto.add (jets_spec x).choose_spec.1 (jets_spec y).choose_spec.1)
  map_smul' r x := by
    refine tendsto_nhds_unique (jets_spec _).choose_spec.1 ?_
    simpa only [Submodule.coe_smul_of_tower,Prod.smul_fst,map_smul,RingHom.id_apply] using
      (tendsto_const_nhds (x:=r)).smul (jets_spec x).choose_spec.1

/-- Hahn-Banach extension with the constant `2`: a linear functional `f` on a subspace `S` of a
real normed space `E` with `|f x| ≤ 2 ‖x‖` on `S` extends to a continuous linear functional
`g` on `E` with `|g x| ≤ 2 ‖x‖` for all `x`. This is `exists_extension_norm_eq` (Hahn-Banach)
applied to `f.mkContinuous 2 h`. -/
lemma bounded_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (f : S →ₗ[ℝ] ℝ)
    (h : ∀ x : S, ‖f x‖ ≤ 2 * ‖x.val‖) :
    ∃ g : E →L[ℝ] ℝ, (∀ x : S, g x.val = f x) ∧ ∀ x, ‖g x‖ ≤ 2 * ‖x‖ := by
  let f' := f.mkContinuous 2 h
  obtain ⟨g,k,e⟩ := exists_extension_norm_eq S f'
  have a : ‖g‖ ≤ 2 := by rw [e];exact opNorm_le_bound _ (by norm_num) h
  exact ⟨g,k,fun x => g.le_of_opNorm_le a x⟩

set_option maxHeartbeats 5000000 in
-- The proof below needs more than the library default of 800000 heartbeats: elaborating
-- `bounded_extension` at `E = H × Hess` with the submodule `jets` and unifying its hypothesis
-- with `(jets_spec x).choose_spec` is slow (norms on `H × Hess` and on the subtype `jets`).
/-- There is a continuous linear functional on `H × Hess` which agrees with `pointLinear` on
`jets` and is bounded by `2 ‖x‖` everywhere. -/
lemma point_exists : ∃ g : H × Hess →L[ℝ] ℝ,
    (∀ x : jets, g x.val = pointLinear x) ∧ ∀ x, ‖g x‖ ≤ 2 * ‖x‖ :=
  by
    refine bounded_extension (E:=H × Hess) jets pointLinear ?_
    intro x
    have hx : pointLinear x = (jets_spec x).choose := rfl
    rw [hx]
    exact (jets_spec x).choose_spec.2

/-- A fixed continuous linear functional on `H × Hess` extending `pointLinear` with norm
bound `2`, chosen by `point_exists`. Only its values on `jets` are canonical: there it is the
limit of the dyadic means at the origin. -/
def point : H × Hess →L[ℝ] ℝ := point_exists.choose

/-- The functional `point` satisfies `|point x| ≤ 2 ‖x‖` for all `x ∈ H × Hess`. -/
lemma point_norm (x : H × Hess) : ‖point x‖ ≤ 2 * ‖x‖ := point_exists.choose_spec.2 x

/-- If `Second u d s`, the means `sample (2⁻ⁿ) u` over shrinking centred squares converge to
`point (u, s)`. -/
lemma Second.evaluation {u : H} {d : Plane →L[ℝ] H} {s : Hess} (b : Second u d s) :
    Tendsto (fun n => sample (scale n) u) atTop (𝓝 (point (u,s))) := by
  let x : jets := ⟨(u,s),d,b⟩
  have e : point (u,s) = pointLinear x := point_exists.choose_spec.1 x
  rw [e]
  exact (jets_spec x).choose_spec.1

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- Abbreviation for the space `E →L[ℝ] F` of continuous `ℝ`-linear maps between real normed
spaces, with the operator norm. -/
abbrev Hom (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

/-- The point-value functional `point`, as an element of `Hom (H × Hess) ℝ`. -/
def evaluate : Hom (H × Hess) ℝ := by exact point
/-- The point-value functional `evaluate` has operator norm at most `2`. -/
lemma evaluate_norm : ‖evaluate‖ ≤ 2 := opNorm_le_bound evaluate (by norm_num) point_norm

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivative along the plane embedded in the parameter space `P` by the linear map
`ι : ℝ² → P`: `diff ι u p = Du(p) ∘ ι`, a linear map from the plane to `E`. -/
def diff (ι : Hom Plane P) (u : P → E) (p : P) : Hom Plane E :=
  (fderiv ℝ u p).comp ι

/-- If `u : P → E` is `C^∞` then so is its plane derivative `diff ι u`. -/
lemma diff_smooth {u : P → E} (h : ContDiff ℝ ∞ u) (ι : Hom Plane P) :
    ContDiff ℝ ∞ (diff ι u) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

/-- For `C^∞` `u`, the restriction `b ↦ u (p + ι b)` of `u` to the plane through `p` has
Fréchet derivative `diff ι u (p + ι a)` at every point `a` of the plane. -/
lemma diff_eq {u : P → E} (h : ContDiff ℝ ∞ u)
    (ι : Hom Plane P) (p : P) (a : Plane) :
    HasFDerivAt (fun b => u (p + ι b)) (diff ι u (p+ι a)) a :=
  ((h.differentiable (by simp) _).hasFDerivAt.comp a
    (ι.hasFDerivAt.const_add p))

/-- If `u` is `C^∞` and satisfies `u (p + ι a) = S (u p)` for all `p`, with `S` a continuous
linear map, then its plane derivative satisfies `diff ι u (p + ι a) = S ∘ diff ι u p`. -/
lemma diff_covariant {u : P → E} (h : ContDiff ℝ ∞ u)
    (ι : Hom Plane P) {a : Plane} {S : Hom E E}
    (e : ∀ p, u (p+ι a) = S (u p)) (p : P) :
    diff ι u (p+ι a) = S.comp (diff ι u p) := by
  have d : fderiv ℝ u (p+ι a) = S.comp (fderiv ℝ u p) := by
    rw [← fderiv_comp_add_right,funext e]
    exact (S.hasFDerivAt.comp p (h.differentiable (by simp) p).hasFDerivAt).fderiv
  rw [diff,d];rfl

/-- Translation covariance of a family `u : P → L²(ℝ²)` along `ι : ℝ² → P`: moving the
parameter by `ι a` translates the function by `a`, i.e. `u (p + ι a) = shift a (u p)` for all
`a` and `p`. -/
def Orbit (ι : Hom Plane P) (u : P → H) := ∀ a p, u (p+ι a) = shift a (u p)

namespace Orbit
variable {u : P → H} {ι : Hom Plane P} (c : Orbit ι u) (h : ContDiff ℝ ∞ u)
include c h

/-- For a `C^∞` translation-covariant family `u`, the plane derivative is covariant as well:
`diff ι u (p + ι a) = shift a ∘ diff ι u p`. -/
lemma first (a : Plane) (p : P) :
    diff ι u (p+ι a) = onJet a (diff ι u p) :=
  diff_covariant h ι (c a) p

/-- For a `C^∞` translation-covariant family `u`, every `u p` has a twice differentiable
translation orbit, with first and second derivative at the origin given by the plane
derivatives `diff ι u p` and `diff ι (diff ι u) p`. -/
lemma second (p : P) :
    Second (u p) (diff ι u p) (diff ι (diff ι u) p) := by
  constructor
  · intro a
    have e := diff_eq h ι p a
    rw [show (fun b => u (p+ι b)) = (fun b => shift b (u p)) from funext fun b => c b p,
      c.first h a p] at e
    exact e
  · intro a
    have t := diff_smooth h ι
    have e := diff_eq t ι p a
    rw [show (fun b => diff ι u (p+ι b)) = (fun b => onJet b (diff ι u p))
      from funext fun b => c.first h b p, diff_covariant t ι (c.first h a) p] at e
    exact e

end Orbit

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Plane derivatives commute with a continuous linear map `S`: for `C^∞` `u`,
`diff ι (S ∘ u) p = S ∘ diff ι u p`. -/
lemma diff_map (S : Hom E F) {u : P → E} (h : ContDiff ℝ ∞ u)
    (ι : Hom Plane P) (p : P) :
    diff ι (⇑S ∘ u) p = S.comp (diff ι u p) := by
  rw [diff,(S.hasFDerivAt.comp p (h.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

/-- The scalar readout of a family `u : P → L²(ℝ²)` at the parameter `p`: the functional
`evaluate` applied to `u p` and its second plane derivative `diff ι (diff ι u) p`. For a
smooth covariant family this is the limit of the means of `u p` over squares shrinking to the
origin. -/
def read (ι : Hom Plane P) (u : P → H) (p : P) :=
  evaluate (u p,diff ι (diff ι u) p)

/-- If `u : P → L²(ℝ²)` is `C^∞` then the readout `read ι u : P → ℝ` is `C^∞`. -/
lemma read_smooth {u : P → H} (h : ContDiff ℝ ∞ u) (ι : Hom Plane P) :
    ContDiff ℝ ∞ (read ι u) :=
  evaluate.contDiff.comp (h.prodMk (diff_smooth (diff_smooth h ι) ι))

/-- A `C^∞` translation-covariant family of `L²` classes has a smooth representative on the
parameter space: if `Orbit ι u` and `u` is `C^∞`, then for every `p` the class `u p` is
represented almost everywhere by `a ↦ read ι u (p + ι a)`, the restriction of the smooth
function `read ι u` to the plane through `p`. -/
theorem Orbit.represents {u : P → H} {ι : Hom Plane P} (c : Orbit ι u)
    (h : ContDiff ℝ ∞ u) (p : P) :
    ⇑(u p) =ᵐ[volume] fun a => read ι u (p+ι a) := by
  filter_upwards [sample_ae (u p)] with a ha
  have e := (c.second h (p+ι a)).evaluation
  change Tendsto (fun n => sample (scale n) (u (p+ι a))) atTop (𝓝 (read ι u (p+ι a))) at e
  rw [c a p] at e
  exact tendsto_nhds_unique ha e

/-- `Represents ι u f` says that the function `f : P → ℝ` represents the family
`u : P → L²(ℝ²)`: for every `p`, the restriction `a ↦ f (p + ι a)` of `f` to the plane through
`p` agrees almost everywhere with the class `u p`. -/
def Represents (ι : Hom Plane P) (u : P → H) (f : P → ℝ) :=
  ∀ p, ⇑(u p) =ᵐ[volume] fun a => f (p + ι a)

namespace Represents
variable {ι : Hom Plane P} {u v : P → H} {f g : P → ℝ}

/-- A family represented by a function on the parameter space is translation covariant. -/
lemma orbit (h : Represents ι u f) : Orbit ι u := by
  intro a p
  apply Lp.ext
  apply (h _).trans
  apply EventuallyEq.trans _ (shift_eq a (h p)).symm
  filter_upwards with x
  rw [map_add,add_comm (ι x),add_assoc]

/-- Two families `u`, `v` represented by the same function `f` are equal. -/
lemma unique (h : Represents ι u f) (k : Represents ι v f) : u = v :=
  funext fun p => Lp.ext ((h p).trans (k p).symm)

/-- A family has at most one continuous representative: if continuous `f` and `g` both
represent `u`, then `f = g`. -/
lemma unique_continuous (h : Represents ι u f) (k : Represents ι u g)
    (a : Continuous f) (b : Continuous g) : f = g := by
  funext p
  have e : (fun x => f (p+ι x)) = fun x => g (p+ι x) :=
    Measure.eq_of_ae_eq ((h p).symm.trans (k p)) (by fun_prop) (by fun_prop)
  simpa using congrFun e 0

end Represents

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I : Type*} [TopologicalSpace I]

/-- A family `g : I → Hom Plane E` of linear maps on the plane, indexed by a topological
space, is continuous in operator norm as soon as `t ↦ g t a` is continuous for every vector
`a` (the plane is spanned by `(1,0)` and `(0,1)`). This is `continuous_clm_apply` specialized
to the finite-dimensional domain `ℝ × ℝ`. -/
lemma plane_continuous (g : I → Hom Plane E) (h : ∀ a, Continuous (fun t => g t a)) :
    Continuous g :=
  continuous_clm_apply.mpr h

variable [CompactSpace I]

/-- The time-dependent analogue of `H × Hess`, for a compact space `I` of times: pairs of a
continuous curve `I → L²(ℝ²)` and a bilinear map from the plane to such curves. -/
abbrev JetSpace (I : Type*) [TopologicalSpace I] [CompactSpace I] :=
  C(I,H) × Hom Plane (Hom Plane C(I,H))

/-- Evaluation of both components of an element of `JetSpace I` at the time `t`, giving an
element of `H × Hess`. -/
def atTime (t : I) (x : JetSpace I) : H × Hess :=
  (x.1 t, (compL ℝ Plane C(I,H) H (ContinuousMap.evalCLM ℝ t)).comp x.2)

/-- For fixed `x : JetSpace I` the evaluation `t ↦ atTime t x` is continuous into
`H × Hess`. -/
lemma atTime_continuous (x : JetSpace I) : Continuous fun t => atTime t x :=
  x.1.continuous.prodMk (plane_continuous _ fun a =>
    plane_continuous _ fun b => (x.2 a b).continuous)

/-- Evaluation at a time does not increase the norm: `‖atTime t x‖ ≤ ‖x‖`. -/
lemma atTime_bound (t : I) (x : JetSpace I) : ‖atTime t x‖ ≤ ‖x‖ := by
  refine max_le ((x.1.norm_coe_le_norm _).trans (le_max_left _ _)) ?_
  apply le_trans _ (le_max_right ‖x.1‖ ‖x.2‖)
  apply opNorm_le_bound _ (norm_nonneg x.2)
  intro a
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg x.2) (norm_nonneg a)) fun b => ?_
  exact ((x.2 a b).norm_coe_le_norm t).trans
    ((x.2 a).le_of_opNorm_le (x.2.le_opNorm a) b)

/-- A continuous linear map is continuous (stated for `Hom E F`). This is
`ContinuousLinearMap.continuous`; the wrapper fixes the type `Hom E F` for `timeLinear`. -/
lemma mapped_continuous (L : Hom E F) : Continuous L := L.continuous
/-- A continuous linear map is additive: `L (x + y) = L x + L y` (stated for `Hom E F`). This
is `map_add`; the wrapper fixes the type `Hom E F` for `timeLinear`. -/
lemma mapped_sum (L : Hom E F) (x y : E) : L (x+y) = L x + L y := map_add L _ _
/-- A continuous linear map is homogeneous: `L (r • v) = r • L v` (stated for `Hom E F`). This
is `map_smul`; the wrapper fixes the type `Hom E F` for `timeLinear`. -/
lemma mapped_scale (L : Hom E F) (r : ℝ) (v : E) : L (r • v) = r • L v := map_smul L _ _

set_option maxHeartbeats 700000 in
-- The three fields below, with `evaluate` applied on `H × Hess` inside `C(I,ℝ)`, need more than
-- Lean's default of 200000 heartbeats to elaborate. The option comes from the original
-- development and is now below the default of 800000 heartbeats set for this library.
/-- The linear map `JetSpace I → C(I,ℝ)` applying the point-value functional at each time:
`x ↦ (t ↦ evaluate (atTime t x))`. -/
def timeLinear (I : Type*) [TopologicalSpace I] [CompactSpace I] :
    JetSpace I →ₗ[ℝ] C(I,ℝ) where
  toFun x := ⟨fun t => evaluate (atTime t x),
    (mapped_continuous evaluate).comp (atTime_continuous x)⟩
  map_add' x y := ContinuousMap.ext fun t => mapped_sum evaluate (atTime t x) (atTime t y)
  map_smul' c x := ContinuousMap.ext fun t =>
    mapped_scale (E:=H × Hess) (F:=ℝ) evaluate c (atTime t x)

/-- In the sup norm over `I`, `‖timeLinear I x‖ ≤ 2 ‖x‖`. -/
lemma time_bound (x : JetSpace I) : ‖timeLinear I x‖ ≤ 2 * ‖x‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (evaluate.le_of_opNorm_le evaluate_norm (atTime t x)).trans
      (mul_le_mul_of_nonneg_left (atTime_bound _ _) (by norm_num))

/-- `timeLinear I` as a continuous linear map `JetSpace I → C(I,ℝ)`: the point-value
functional applied simultaneously at all times of the compact space `I`. -/
def timeMap (I : Type*) [TopologicalSpace I] [CompactSpace I] : Hom (JetSpace I) C(I,ℝ) :=
  (timeLinear I).mkContinuous 2 time_bound

/-- The time-dependent point-value map `timeMap I` has operator norm at most `2`. -/
lemma time_norm : ‖timeMap I‖ ≤ 2 := opNorm_le_bound _ (by norm_num) time_bound

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

/-- The time-dependent scalar readout of a family `u : P → C(I, L²(ℝ²))`: at the parameter `p`
it is the continuous function of time `timeMap I (u p, diff ι (diff ι u) p)`. For `C^∞` `u`
its value at time `t` is `read` of the family frozen at time `t` (`lift_apply`). -/
def lift (ι : Hom Plane P) (u : P → C(I,H)) (p : P) : C(I,ℝ) :=
  timeMap I (u p,diff ι (diff ι u) p)

/-- If `u : P → C(I,H)` is `C^∞` then the readout `lift ι u : P → C(I,ℝ)` is `C^∞`. -/
lemma lift_smooth {u : P → C(I,H)} (h : ContDiff ℝ ∞ u) (ι : Hom Plane P) :
    ContDiff ℝ ∞ (lift ι u) :=
  (timeMap I).contDiff.comp (h.prodMk (diff_smooth (diff_smooth h ι) ι))

/-- Evaluation at the time `t`, as a continuous linear map `C(I,E) → E`. -/
def timeEval (t : I) : Hom C(I,E) E := ContinuousMap.evalCLM ℝ t

/-- Evaluation at a time has operator norm at most `1` on `C(I,E)` with the sup norm. -/
lemma timeEval_norm (t : I) : ‖timeEval (E:=E) t‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact x.norm_coe_le_norm t

/-- For `C^∞` `u : P → C(I,H)` the value at time `t` of the time-dependent readout is the
readout of the family frozen at time `t`: `lift ι u p t = read ι (fun q => u q t) p`. -/
lemma lift_apply {u : P → C(I,H)} (h : ContDiff ℝ ∞ u) (ι : Hom Plane P)
    (p : P) (t : I) :
    lift ι u p t = read ι (⇑(timeEval t) ∘ u) p := by
  let e : Hom C(I,H) H := timeEval t
  let f := compL ℝ Plane C(I,H) H e
  have v : diff ι (⇑e ∘ u) = (⇑f ∘ diff ι u) :=
    funext fun a => diff_map e h ι a
  change _ = evaluate ((e ∘ u) p,diff ι (diff ι (⇑e ∘ u)) p)
  rw [v,diff_map f (diff_smooth h ι)]
  rfl

/-- Translation covariance at every time: for each `t ∈ I` the family `p ↦ u p t` of `L²`
classes satisfies `Orbit ι`. -/
def Covariant (ι : Hom Plane P) (u : P → C(I,H)) :=
  ∀ t : I, Orbit ι (⇑(timeEval t) ∘ u)

/-- `Graph ι u f` says that `f : P → C(I,ℝ)` represents `u : P → C(I, L²(ℝ²))` at every time:
for each `t ∈ I` and `p`, the function `a ↦ f (p + ι a) t` agrees almost everywhere with the
class `u p t`. -/
def Graph (ι : Hom Plane P) (u : P → C(I,H)) (f : P → C(I,ℝ)) :=
  ∀ t : I, Represents ι (⇑(timeEval t) ∘ u) (⇑(timeEval t) ∘ f)

/-- A `C^∞` family `u : P → C(I, L²(ℝ²))` which is translation covariant at every time is
represented at every time by its readout `lift ι u`. -/
theorem lift_graph {u : P → C(I,H)} {ι : Hom Plane P}
    (c : Covariant ι u) (h : ContDiff ℝ ∞ u) : Graph ι u (lift ι u) := by
  intro t
  have e : ⇑(timeEval t) ∘ lift ι u = read ι (⇑(timeEval t) ∘ u) :=
    funext fun p => lift_apply h ι p t
  rw [e]
  exact (c t).represents ((timeEval t).contDiff.comp h)

namespace Graph
variable {u v : P → C(I,H)} {f g : P → C(I,ℝ)} {ι : Hom Plane P}

/-- A family represented at every time by a function is translation covariant at every
time. -/
lemma covariant (e : Graph ι u f) : Covariant ι u := fun t => (e t).orbit

/-- Two families `u`, `v : P → C(I,H)` represented by the same function `f` are equal. -/
lemma unique (h : Graph ι u f) (k : Graph ι v f) : u = v :=
  funext fun p => ContinuousMap.ext fun t => congrFun ((h t).unique (k t)) p

/-- If `f` and `g : P → C(I,ℝ)` are continuous and both represent `u`, then `f = g`. -/
lemma unique_continuous (h : Graph ι u f) (k : Graph ι u g)
    (a : Continuous f) (b : Continuous g) : f = g := by
  funext p
  apply ContinuousMap.ext
  intro t
  exact congrFun ((h t).unique_continuous (k t) ((timeEval t).continuous.comp a)
    ((timeEval t).continuous.comp b)) p

/-- Uniqueness of the readout: if `f` is continuous and represents the `C^∞` family `u`, then
`f = lift ι u`; in particular `f` is then `C^∞`. -/
lemma eq_lift (h : Graph ι u f) (s : ContDiff ℝ ∞ u) (a : Continuous f) :
    f = lift ι u :=
  h.unique_continuous (lift_graph h.covariant s) a (lift_smooth s ι).continuous

end Graph

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- A global Gevrey-2 bound of radius `r` and size `A` for `f : P → E`: `f` is `C^∞` and
there is a sequence `a` with `‖Dⁿf(p)‖ ≤ a n` at every point `p` and every order `n` (operator
norm of the iterated Fréchet derivative) such that all partial sums `∑_{n<N} rⁿ/(n!)² · a n`
(`Gevrey.size r N a`) are at most `A`. The same envelope `a` must work at every point. -/
structure Bound (r A : ℝ) (f : P → E) : Prop where
  /-- The radius `r` is positive. -/
  rad : 0 < r
  /-- The function `f` is `C^∞`. -/
  smooth : ContDiff ℝ ∞ f
  /-- There is an envelope `a n` bounding `‖Dⁿf(p)‖` uniformly in `p`, whose weighted partial
  sums `∑_{n<N} rⁿ/(n!)² · a n` are all at most `A`. -/
  jets : ∃ a : ℕ → ℝ, (∀ p n, ‖iteratedFDeriv ℝ n f p‖ ≤ a n) ∧
    ∀ N, size r N a ≤ A

/-- A sequence bounding the norms of the iterated derivatives of `f` at every point is
nonnegative. -/
lemma envelope_nn' {a : ℕ → ℝ} (h : ∀ p n, ‖iteratedFDeriv ℝ n f p‖ ≤ a n)
    (n : ℕ) : 0 ≤ a n := (norm_nonneg _).trans (h 0 n)

/-- For `r ≥ 0` and a nonnegative sequence `a`, the single term `rⁿ/(n!)² · a n` is at most the
partial sum `size r (n+1) a` containing it. -/
lemma size_zero_le (hr : 0 ≤ r) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (n : ℕ) : weight r n * a n ≤ size r (n+1) a :=
  Finset.single_le_sum (fun i _ => mul_nonneg (weight_nonneg hr i) (ha i))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- The Gevrey weights `rⁿ/(n!)²` are monotone in the radius: for `0 ≤ s ≤ r`,
`weight s n ≤ weight r n`. -/
lemma small_weight (hs : 0 ≤ s) (le : s ≤ r) (n : ℕ) : weight s n ≤ weight r n :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hs le n) (by positivity)

/-- The weighted partial sums are monotone in the radius: for `0 ≤ s ≤ r` and a nonnegative
sequence `a`, `size s N a ≤ size r N a`. -/
lemma small_size (hs : 0 ≤ s) (le : s ≤ r) {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (N : ℕ) : size s N a ≤ size r N a :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (small_weight hs le i) (ha i))

namespace Bound

/-- A Gevrey bound controls each derivative separately: if `Bound r A f` then
`rⁿ/(n!)² · ‖Dⁿf(p)‖ ≤ A` for every `p` and `n`. -/
lemma nth (h : Bound r A f) (p : P) (n : ℕ) :
    weight r n * ‖iteratedFDeriv ℝ n f p‖ ≤ A := by
  obtain ⟨a,b,c⟩ := h.jets
  exact (mul_le_mul_of_nonneg_left (b p n) (weight_nonneg h.rad.le n)).trans
    ((size_zero_le h.rad.le (envelope_nn' b) n).trans (c (n+1)))

/-- A Gevrey bound of size `A` bounds the function itself: `‖f p‖ ≤ A` for every `p`. -/
lemma value (h : Bound r A f) (p : P) : ‖f p‖ ≤ A := by
  simpa only [weight,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,div_one,one_mul,
    norm_iteratedFDeriv_zero] using h.nth p 0

/-- The size `A` in a Gevrey bound `Bound r A f` is nonnegative. -/
lemma nn (h : Bound r A f) : 0 ≤ A := (norm_nonneg _).trans (h.value 0)

/-- The size in a Gevrey bound may be increased: `Bound r A f` and `A ≤ B` give
`Bound r B f`. -/
lemma mono (h : Bound r A f) (le : A ≤ B) : Bound r B f := by
  obtain ⟨a,b,c⟩ := h.jets
  exact ⟨h.rad,h.smooth,a,b,fun N => (c N).trans le⟩

/-- The radius in a Gevrey bound may be decreased: `Bound r A f` and `0 < s ≤ r` give
`Bound s A f`. -/
lemma shrink (h : Bound r A f) (hs : 0 < s) (le : s ≤ r) : Bound s A f := by
  obtain ⟨a,b,c⟩ := h.jets
  exact ⟨hs,h.smooth,a,b,fun N => (small_size hs.le le (envelope_nn' b) N).trans (c N)⟩

/-- For `r > 0` the constant function with value `y` has the Gevrey bound `Bound r ‖y‖`. -/
lemma const (hr : 0 < r) (y : E) : Bound r ‖y‖ (fun _ : P => y) := by
  refine ⟨hr,contDiff_const,fun i => if i=0 then ‖y‖ else 0,?_,?_⟩
  · intro p n
    by_cases e : n = 0
    · subst n; rw [norm_iteratedFDeriv_zero];simp
    simp [e,iteratedFDeriv_const_of_ne e]
  intro N
  cases N
  · simp [size]
  · simp [size,weight]

end Bound

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- Every natural number, as a smoothness exponent, is at most `∞`. -/
lemma nat_infty (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

/-- If all partial sums `size r N a` are at most `A` and all `size r N b` are at most `B`, then
all partial sums of the termwise sum `a + b` are at most `A + B`. -/
lemma mass_add {a b : ℕ → ℝ} (h : ∀ N, size r N a ≤ A) (k : ∀ N, size r N b ≤ B)
    (N : ℕ) : size r N (fun i => a i + b i) ≤ A+B := by
  simpa only [size,Finset.sum_add_distrib,mul_add] using add_le_add (h N) (k N)

namespace Bound

/-- Gevrey bounds add: `Bound r A f` and `Bound r B g` give `Bound r (A + B) (f + g)`. -/
lemma add (h : Bound r A f) (k : Bound r B g) : Bound r (A+B) (f+g) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.add k.smooth,fun i => a i+b i,?_,mass_add sa sb⟩
  intro p n
  rw [iteratedFDeriv_add_apply (h.smooth.contDiffAt.of_le (nat_infty n))
    (k.smooth.contDiffAt.of_le (nat_infty n))]
  exact (norm_add_le _ _).trans (add_le_add (ha p n) (hb p n))

/-- Gevrey bound for a difference: `Bound r A f` and `Bound r B g` give
`Bound r (A + B) (f - g)`. -/
lemma sub (h : Bound r A f) (k : Bound r B g) : Bound r (A+B) (f-g) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.sub k.smooth,fun i => a i+b i,?_,mass_add sa sb⟩
  intro p n
  rw [iteratedFDeriv_sub_apply (h.smooth.contDiffAt.of_le (nat_infty n))
    (k.smooth.contDiffAt.of_le (nat_infty n))]
  exact (norm_sub_le _ _).trans (add_le_add (ha p n) (hb p n))

/-- Gevrey bound for a pair: `Bound r A f` and `Bound r B u` give `Bound r (A + B)` for
`p ↦ (f p, u p)` with values in the product space (sup norm). -/
lemma pair (h : Bound r A f) (k : Bound r B u) :
    Bound r (A+B) (fun p => (f p,u p)) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.prodMk k.smooth,fun i => a i+b i,?_,mass_add sa sb⟩
  intro p n
  rw [iteratedFDeriv_prodMk h.smooth.contDiffAt k.smooth.contDiffAt (nat_infty n),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((ha p n).trans (le_add_of_nonneg_right (envelope_nn' hb n)))
    ((hb p n).trans (le_add_of_nonneg_left (envelope_nn' ha n)))

/-- Gevrey bounds pass through continuous linear maps: if `Bound r A f` and `‖L‖ ≤ M`, then
`p ↦ L (f p)` satisfies `Bound r (M * A)`. -/
lemma map (h : Bound r A f) (L : Hom E F) (e : ‖L‖ ≤ M) :
    Bound r (M*A) (fun p => L (f p)) := by
  obtain ⟨a,b,c⟩ := h.jets
  have n := (norm_nonneg L).trans e
  refine ⟨h.rad,L.contDiff.comp h.smooth,fun i => M*a i,?_,?_⟩
  · intro p i
    change ‖iteratedFDeriv ℝ i (⇑L ∘ f) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_left h.smooth.contDiffAt (nat_infty i)]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul e (b p i) (norm_nonneg _) n)
  intro N
  rw [size_factor]
  exact mul_le_mul_of_nonneg_left (c N) n

/-- Composition with a continuous linear map of norm at most `1` preserves a Gevrey bound
`Bound r A`. -/
lemma contract (h : Bound r A f) (L : Hom E F) (e : ‖L‖ ≤ 1) :
    Bound r A (fun p => L (f p)) := by simpa only [one_mul] using h.map L e

/-- Precomposition with a continuous linear map `L : R → P`: if `Bound r A f`, `0 < s` and
`s ‖L‖ ≤ r`, then `p ↦ f (L p)` satisfies `Bound s A`. -/
lemma restrict (h : Bound r A f) (L : Hom R P) (hs : 0 < s) (e : s*‖L‖ ≤ r) :
    Bound s A (fun p => f (L p)) := by
  obtain ⟨a,b,c⟩ := h.jets
  refine ⟨hs,h.smooth.comp L.contDiff,fun i => a i*‖L‖^i,?_,?_⟩
  · intro p i
    change ‖iteratedFDeriv ℝ i (f ∘ ⇑L) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_right h.smooth p (nat_infty i)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (b _ _) (by positivity)
  intro N
  apply le_trans _ (c N)
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (small_weight (by positivity) e i)
    (envelope_nn' b i))
  unfold weight
  rw [mul_pow]
  exact le_of_eq (by ring)

end Bound

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- If `a` and `b` bound the iterated derivatives of `f` and `u` at every point, then the
Leibniz sum `∑_{i ≤ n} (n choose i) ‖Dⁱf(p)‖ ‖Dⁿ⁻ⁱu(p)‖` is at most the binomial convolution
`Gevrey.leibniz a b n`. -/
lemma leibniz_upper {a b : ℕ → ℝ} (p : P) (n : ℕ)
    (ha : ∀ q i, ‖iteratedFDeriv ℝ i f q‖ ≤ a i)
    (hb : ∀ q i, ‖iteratedFDeriv ℝ i u q‖ ≤ b i) :
    ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * ‖iteratedFDeriv ℝ i f p‖ *
      ‖iteratedFDeriv ℝ (n-i) u p‖ ≤ leibniz a b n :=
  Finset.sum_le_sum fun i _ => mul_le_mul
    (mul_le_mul_of_nonneg_left (ha p i) (by positivity)) (hb p _)
    (norm_nonneg _) (mul_nonneg (by positivity) (envelope_nn' ha i))

/-- Gevrey bounds are multiplicative under bilinear maps: if `Bound r A f`, `Bound r B u` and
`L` is a continuous bilinear map with `‖L‖ ≤ M`, then `p ↦ L (f p) (u p)` satisfies
`Bound r (M * (A * B))` with the same radius. This is the algebra property of the weights
`rⁿ/(n!)²` (`Gevrey.product`). -/
lemma Bound.bilin (h : Bound r A f) (k : Bound r B u)
    (L : Hom E (Hom F R)) (e : ‖L‖ ≤ M) :
    Bound r (M*(A*B)) (fun p => L (f p) (u p)) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  have z := (norm_nonneg L).trans e
  refine ⟨h.rad,(L.contDiff.comp h.smooth).clm_apply k.smooth,fun i => M*leibniz a b i,?_,?_⟩
  · intro p n
    exact (L.norm_iteratedFDeriv_le_of_bilinear h.smooth k.smooth p (nat_infty n)).trans
      (mul_le_mul e (leibniz_upper p n ha hb) (Finset.sum_nonneg fun i _ => by positivity) z)
  intro N
  rw [size_factor]
  exact mul_le_mul_of_nonneg_left
    ((Gevrey.product h.rad.le N (envelope_nn' ha) (envelope_nn' hb)).trans
      (mul_le_mul (sa N) (sb N) (size_nn h.rad.le (envelope_nn' hb) N) h.nn)) z

/-- The case `‖L‖ ≤ 1` of `Bound.bilin`: `p ↦ L (f p) (u p)` satisfies `Bound r (A * B)`. -/
lemma Bound.product (h : Bound r A f) (k : Bound r B u)
    (L : Hom E (Hom F R)) (e : ‖L‖ ≤ 1) :
    Bound r (A*B) (fun p => L (f p) (u p)) := by
  simpa only [one_mul] using h.bilin k L e

/-- Gevrey bounds are multiplicative for pointwise products in a normed `ℝ`-algebra:
`Bound r A f` and `Bound r B g` give `Bound r (A * B) (f * g)`. -/
lemma Bound.mul {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]
    {f g : P → D} (h : Bound r A f) (k : Bound r B g) :
    Bound r (A*B) (f*g) := by
  obtain ⟨a,ha,sa⟩ := h.jets
  obtain ⟨b,hb,sb⟩ := k.jets
  refine ⟨h.rad,h.smooth.mul k.smooth,leibniz a b,?_,?_⟩
  · intro p n
    exact (norm_iteratedFDeriv_mul_le h.smooth k.smooth p (nat_infty n)).trans
      (leibniz_upper p n ha hb)
  intro N
  exact (Gevrey.product h.rad.le N (envelope_nn' ha) (envelope_nn' hb)).trans
    (mul_le_mul (sa N) (sb N) (size_nn h.rad.le (envelope_nn' hb) N) h.nn)

/-- Scalar multiples: `Bound r A f` gives `Bound r (|c| * A) (c • f)` for every real `c`. -/
lemma Bound.scale (h : Bound r A f) (c : ℝ) :
    Bound r (|c| * A) (c • f) :=
  h.map (c • ContinuousLinearMap.id ℝ E) (by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_le_bound _ zero_le_one
      (by intro x;rw [one_mul];exact le_rfl)))

/-- Negation preserves a Gevrey bound: `Bound r A f` gives `Bound r A (-f)`. -/
lemma Bound.neg (h : Bound r A f) : Bound r A (-f) := by
  simpa using h.scale (-1)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  {f g : P → E} {u : P → F} {r s A B M : ℝ}
open Gevrey

/-- The loss factor `4r/(r - s)²` for one derivative when the Gevrey radius is reduced from
`r` to `s` (see `Bound.deriv`). -/
def tax (r s : ℝ) := 4*r/(r-s)^2

/-- Differentiation costs radius: if `Bound r A f` and `0 < s < r`, then the Fréchet
derivative `Df : P → (P →L[ℝ] E)` satisfies `Bound s (tax r s * A)`, with
`tax r s = 4r/(r - s)²`. -/
lemma Bound.deriv (h : Bound r A f) (hs : 0 < s) (e : s < r) :
    Bound s (tax r s*A) (fderiv ℝ f) := by
  obtain ⟨a,b,c⟩ := h.jets
  refine ⟨hs,h.smooth.fderiv_right (by simp),fun i => a (i+1),?_,?_⟩
  · intro p i
    rw [norm_iteratedFDeriv_fderiv]
    exact b _ _
  intro N
  unfold tax
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr e))]
  exact (derivative_size hs.le e (envelope_nn' b) N).trans
    (mul_le_mul_of_nonneg_left (c _) (by have := h.rad; positivity))

/-- Gevrey bound for the plane derivative: if `Bound r A f`, `0 < s < r` and `‖ι‖ ≤ M`, then
`diff ι f` satisfies `Bound s (M * (tax r s * A))`. -/
lemma Bound.diff (h : Bound r A f) (ι : Hom Plane P) (hs : 0 < s) (e : s < r)
    (b : ‖ι‖ ≤ M) : Bound s (M*(tax r s*A)) (Fiber.diff ι f) := by
  refine (h.deriv hs e).map ((compL ℝ Plane P E).flip ι) ?_
  apply opNorm_le_bound _ ((norm_nonneg _).trans b)
  intro x
  rw [mul_comm]
  exact (opNorm_comp_le x ι).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- The directional derivative of `f : P → E` in the fixed direction `v` of the parameter
space: `column v f p = Df(p) v`. -/
def column (v : P) (f : P → E) (p : P) := fderiv ℝ f p v

/-- Gevrey bound for a directional derivative: if `Bound r A f`, `0 < s < r` and `‖v‖ ≤ M`,
then `column v f` satisfies `Bound s (M * (tax r s * A))`. -/
lemma Bound.col (h : Bound r A f) (v : P) (hs : 0 < s) (e : s < r)
    (b : ‖v‖ ≤ M) : Bound s (M*(tax r s*A)) (column v f) := by
  refine (h.deriv hs e).map (ContinuousLinearMap.apply ℝ E v) ?_
  apply opNorm_le_bound _ ((norm_nonneg _).trans b)
  intro x
  rw [mul_comm]
  exact (x.le_opNorm v).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {z : P → C(I,H)}

/-- The constant `2 (1 + M · tax q s · M · tax r q)`, with the midpoint `q = (s + r)/2`, by
which the Gevrey size grows in `Bound.readout`: the factor `2` is the norm bound of the
point-value map and the two `M · tax` factors pay for two plane derivatives with `‖ι‖ ≤ M`. -/
def embedCost (r s M : ℝ) := 2*(1+M*tax ((s+r)/2) s*(M*tax r ((s+r)/2)))

/-- Gevrey bound for the readout, depending on `ι`: if `z : P → C(I, L²(ℝ²))` satisfies
`Bound r A z`, `0 < s < r` and `‖ι‖ ≤ M`, then `lift ι z : P → C(I,ℝ)` satisfies
`Bound s (embedCost r s M * A)`. -/
theorem Bound.readout (h : Bound r A z) (ι : Hom Plane P)
    (hs : 0 < s) (e : s < r) (b : ‖ι‖ ≤ M) :
    Bound s (embedCost r s M*A) (lift ι z) := by
  let q := (s+r)/2
  have l : s < q := by unfold q;linarith
  have a := h.diff ι (hs.trans l) (show q < r by unfold q;linarith) b
  have c := (h.shrink hs e.le).pair (a.diff ι hs l b)
  refine (c.map (timeMap I) time_norm).mono (le_of_eq ?_)
  unfold embedCost q
  ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Limits of representatives: if `v i → u` in `L²(ℝ²)`, each `v i` is represented almost
everywhere by `g i`, and `g i x → f x` for every `x`, then `u` is represented almost
everywhere by `f`. -/
lemma ae_limit {v : ℕ → H} {u : H} {g : ℕ → Plane → ℝ} {f : Plane → ℝ}
    (h : Tendsto v atTop (𝓝 u)) (k : ∀ x, Tendsto (fun i => g i x) atTop (𝓝 (f x)))
    (e : ∀ i, ⇑(v i) =ᵐ[volume] g i) : ⇑u =ᵐ[volume] f := by
  obtain ⟨s,mono,t⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  have c : ∀ᵐ x ∂volume, ∀ i, (v i) x = g i x := ae_all_iff.mpr e
  filter_upwards [t,c] with x hx h'
  exact tendsto_nhds_unique hx (((k x).comp mono.tendsto_atTop).congr'
    (Eventually.of_forall fun i => (h' (s i)).symm))

/-- Derivatives of representatives: let `v : ℝ → L²(ℝ²)` have derivative `u` at `t`, let each
`v i` be represented almost everywhere by `g i`, and suppose that for every `x` the function
`i ↦ g i x` has derivative `f x` at `t`. Then `u` is represented almost everywhere by `f`. -/
lemma ae_time {v : ℝ → H} {u : H} {g : ℝ → Plane → ℝ} {f : Plane → ℝ} {t : ℝ}
    (h : HasDerivAt v u t) (k : ∀ x, HasDerivAt (fun i => g i x) (f x) t)
    (e : ∀ i, ⇑(v i) =ᵐ[volume] g i) : ⇑u =ᵐ[volume] f := by
  have s := scale_limit.mono_right (nhdsGT_le_nhdsNE _)
  refine ae_limit (h.tendsto_slope_zero.comp s)
    (g:=fun i x => (scale i)⁻¹ • (g (t+scale i) x - g t x))
    (fun x => (k x).tendsto_slope_zero.comp s) ?_
  intro i
  apply (Lp.coeFn_smul _ _).trans
  apply EventuallyEq.const_smul
  exact (Lp.coeFn_sub _ _).trans ((e _).sub (e _))

/-- If `f : P → E` is `C^∞` then so is each directional derivative `column v f`. -/
lemma column_smooth {f : P → E} (h : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (column v f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

/-- Directional derivatives of representatives: if `f` represents `u : P → L²(ℝ²)` and both
are differentiable, then for every direction `v ∈ P` the derivative `column v f` represents
`column v u`. -/
lemma Representatives_col {ι : Hom Plane P} {u : P → H} {f : P → ℝ}
    (g : Represents ι u f) (s : Differentiable ℝ u) (a : Differentiable ℝ f) (v : P) :
    Represents ι (column v u) (column v f) := by
  intro p
  refine ae_time (v:=fun t => u (p+t • v)) (t:=0)
    ((s p).hasFDerivAt.hasLineDerivAt v)
    (g:=fun t x => f (p+t • v+ι x)) ?_ (fun _ => g _)
  intro x
  simp_rw [add_right_comm p (_ • v) (ι x)]
  exact (a _).hasFDerivAt.hasLineDerivAt v

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]

/-- Directional derivatives commute with a continuous linear map `L`: for `C^∞` `f`,
`column v (L ∘ f) = L ∘ column v f`. -/
lemma column_map {f : P → E} (h : ContDiff ℝ ∞ f) (L : Hom E F) (v : P) :
    column v (⇑L ∘ f) = ⇑L ∘ (column v f) := by
  funext p
  unfold column
  rw [(L.hasFDerivAt.comp p (h.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

/-- Time-dependent version of `Representatives_col`: if `f` represents `u : P → C(I,H)` at
every time and both are `C^∞`, then `column v f` represents `column v u` at every time. -/
lemma Graph.col {ι : Hom Plane P} {u : P → C(I,H)} {f : P → C(I,ℝ)}
    (g : Graph ι u f) (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ f) (v : P) :
    Graph ι (column v u) (column v f) := by
  intro t
  rw [← column_map s,← column_map a]
  exact Representatives_col (g t)
    ((timeEval _).differentiable.comp (s.differentiable (by simp)))
    ((timeEval _).differentiable.comp (a.differentiable (by simp))) v

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `n`-th iterated Fréchet derivative of `f` evaluated on fixed directions
`m 0, …, m (n-1)` of the parameter space, as a function of the base point:
`evalJet f m p = Dⁿf(p)(m 0, …, m (n-1))`. -/
def evalJet (f : P → E) {n : ℕ} (m : Fin n → P) (p : P) :=
  iteratedFDeriv ℝ n f p m

/-- With no directions, `evalJet f m` is `f` itself. -/
lemma evalJet_zero {f : P → E} (m : Fin 0 → P) :
    evalJet f m = f := by
  funext p
  exact iteratedFDeriv_zero_apply m

/-- Recursion for evaluated jets of a `C^∞` function: the derivative of order `n+1` on the
directions `m` is the derivative of order `n`, on the first `n` directions, of the
directional derivative of `f` along the last direction. -/
lemma evalJet_step {f : P → E} (s : ContDiff ℝ ∞ f)
    {n : ℕ} (m : Fin (n+1) → P) :
    evalJet f m = evalJet (column (m (Fin.last n)) f) (Fin.init m) := by
  funext p
  unfold evalJet column
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_clm_apply_const_apply
    (s.fderiv_right (m:=∞) (by simp)) (nat_infty n)]

/-- If `f` is `C^∞`, every evaluated jet `evalJet f m` is `C^∞`. -/
lemma evalJet_smooth {f : P → E} (s : ContDiff ℝ ∞ f)
    {n : ℕ} (m : Fin n → P) :
    ContDiff ℝ ∞ (evalJet f m) := by
  induction n generalizing f with
  | zero => rw [evalJet_zero];exact s
  | succ n ih => rw [evalJet_step s];exact ih (column_smooth s _) _

/-- If `‖Dⁿf(p)‖ ≤ A` then `‖evalJet f m p‖ ≤ A · ∏ᵢ ‖m i‖`. -/
lemma evalJet_bound {f : P → E} {n : ℕ} (m : Fin n → P) (p : P) {A : ℝ}
    (b : ‖iteratedFDeriv ℝ n f p‖ ≤ A) :
    ‖evalJet f m p‖ ≤ A * ∏ i, ‖m i‖ :=
  ((iteratedFDeriv ℝ n f p).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right b (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- If `f` is `C^∞` and `‖Dⁿ⁺¹f(p)‖ ≤ B` at every point, then the evaluated jet of order `n`
is Lipschitz: `‖evalJet f m x - evalJet f m y‖ ≤ (B · ∏ᵢ ‖m i‖) ‖x - y‖`. -/
lemma evalJet_lipschitz {f : P → E} (s : ContDiff ℝ ∞ f)
    {n : ℕ} (m : Fin n → P) {B : ℝ}
    (b : ∀ p, ‖iteratedFDeriv ℝ (n+1) f p‖ ≤ B) (x y : P) :
    ‖evalJet f m x - evalJet f m y‖ ≤ (B * ∏ i, ‖m i‖) * ‖x-y‖ := by
  have d := s.differentiable_iteratedFDeriv (m:=n) (by exact_mod_cast ENat.natCast_lt_top n)
  have a := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ univ) => d z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv];exact b z)
    convex_univ (mem_univ y) (mem_univ x)
  unfold evalJet
  rw [mul_right_comm]
  exact ((iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right a (Finset.prod_nonneg fun _ _ => norm_nonneg _))

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {ι : Hom Plane P} {u : P → C(I,H)} {f : P → C(I,ℝ)}

/-- Evaluated jets of representatives: if `f` represents `u : P → C(I,H)` at every time and
both are `C^∞`, then for all directions `m` the function `evalJet f m` represents
`evalJet u m` at every time. -/
lemma Graph.evalJet (g : Graph ι u f) (s : ContDiff ℝ ∞ u) (a : ContDiff ℝ ∞ f)
    {n : ℕ} (m : Fin n → P) :
    Graph ι (Fiber.evalJet u m) (Fiber.evalJet f m) := by
  induction n generalizing u f with
  | zero => simpa only [evalJet_zero] using g
  | succ n ih =>
    rw [evalJet_step s,evalJet_step a]
    exact ih (g.col s a _) (column_smooth s _) (column_smooth a _) _

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Repeats Γ f` says that every element of the set `Γ ⊆ P` is a period of `f`:
`f (p + z) = f p` for all `z ∈ Γ` and all `p`. -/
def Repeats (Γ : Set P) (f : P → E) := ∀ z ∈ Γ, ∀ p, f (p+z) = f p

/-- Directional derivatives of a `Γ`-periodic function are `Γ`-periodic. -/
lemma Repeats.col {Γ : Set P} {f : P → E} (h : Repeats Γ f) (v : P) :
    Repeats Γ (column v f) := by
  intro z hz p
  unfold column
  rw [← fderiv_comp_add_right,funext (h z hz)]

/-- All evaluated jets `evalJet f m` of a `C^∞` `Γ`-periodic function are `Γ`-periodic. -/
lemma Repeats.jet {Γ : Set P} {f : P → E} (h : Repeats Γ f) (s : ContDiff ℝ ∞ f)
    {n : ℕ} (m : Fin n → P) : Repeats Γ (evalJet f m) := by
  induction n generalizing f with
  | zero => rw [evalJet_zero];exact h
  | succ n ih => rw [evalJet_step s];exact ih (h.col _) (column_smooth s _) _

/-- `Mesh ι Γ d` says that small squares of the embedded plane are covered modulo the periods
`Γ` at polynomial cost of exponent `d`: for every `0 < h ≤ 1` there is a finite set `S ⊆ P`
with at most `(2/h)^d` elements such that for every `x` in the plane with `‖x‖ ≤ h` some
`a ∈ S` and some `z ∈ Γ` satisfy `‖a + ι x - z‖ ≤ h`. Starting from `Mesh.base` (exponent `0`),
each linear phase added by `Mesh.more` raises `d` by one, whatever its frequency. -/
def Mesh (ι : Hom Plane P) (Γ : Set P) (d : ℕ) :=
  ∀ h : ℝ, 0<h → h ≤ 1 → ∃ S : Finset P, (S.card:ℝ) ≤ (2/h)^d ∧
    ∀ x : Plane, ‖x‖ ≤ h → ∃ a ∈ S, ∃ z ∈ Γ, ‖a+ι x-z‖ ≤ h

/-- The base case: the identity embedding of the plane, with the trivial period set `{0}`,
is a mesh of exponent `0`. -/
lemma Mesh.base : Mesh (ContinuousLinearMap.id ℝ Plane) {0} 0 := by
  intro h _ _
  exact ⟨{0},by simp,fun x hx => ⟨0,by simp,0,by simp,by simpa using hx⟩⟩

/-- The period set `Γ × ℤ ⊆ P × ℝ` obtained by adjoining one phase variable of period `1`. -/
def nextPeriods (Γ : Set P) : Set (P × ℝ) := Γ ×ˢ Set.range (Int.cast : ℤ → ℝ)

/-- Pigeonhole for the fractional part: for `h > 0` and real `u` there is a natural number
`k < ⌈1/h⌉` with `|u - ⌊u⌋ - k h| ≤ h`. -/
lemma bins {h : ℝ} (a : 0 < h) (u : ℝ) :
    ∃ k < ⌈1/h⌉₊, ‖-(k:ℝ)*h+u-⌊u⌋‖ ≤ h := by
  let v := Int.fract u
  have e : v = u-⌊u⌋ := rfl
  have b : 0 ≤ v/h := div_nonneg (Int.fract_nonneg _) a.le
  refine ⟨⌊v/h⌋₊,Nat.lt_ceil.mpr ((Nat.floor_le b).trans_lt
    (div_lt_div_of_pos_right (Int.fract_lt_one _) a)),?_⟩
  have t := (le_div_iff₀ a).mp (Nat.floor_le b)
  have q := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one (v/h))
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

/-- Adding a phase costs one exponent, whatever its frequency: if `Mesh ι Γ d` and
`M : ℝ² → ℝ` is any continuous linear functional, then the embedding `x ↦ (ι x, M x)` into
`P × ℝ` with period set `Γ × ℤ` is a mesh of exponent `d + 1`. -/
lemma Mesh.more {ι : Hom Plane P} {Γ : Set P} {d : ℕ}
    (h : Mesh ι Γ d) (M : Hom Plane ℝ) :
    Mesh (ι.prod M) (nextPeriods Γ) (d+1) := by
  classical
  intro r a b
  obtain ⟨S,k,c⟩ := h r a b
  let N := ⌈1/r⌉₊
  let y : ℕ → ℝ := fun i => -(i:ℝ)*r
  refine ⟨S ×ˢ (Finset.range N).image y,?_,?_⟩
  · rw [Finset.card_product,Nat.cast_mul,pow_succ]
    have q : (N:ℝ) ≤ 2/r := by
      apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/r)).le.trans
      field_simp
      linarith
    refine mul_le_mul k (le_trans ?_ q) (by positivity) (by positivity)
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_range N).le)
  intro x hx
  obtain ⟨p,hp,z,hz,l⟩ := c x hx
  obtain ⟨i,t,e⟩ := bins a (M x)
  refine ⟨(p,y i),Finset.mem_product.mpr ⟨hp,Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr t,rfl⟩⟩,(z,↑⌊M x⌋),⟨hz,⌊M x⌋,rfl⟩,?_⟩
  exact max_le l e

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local `L¹` bound by Cauchy-Schwarz: if `f` represents `u ∈ L²(ℝ²)` almost everywhere and
`r ≥ 0`, then `|f|` is integrable on the centred square of half-side `r` and its integral
there is at most `2r ‖u‖`. -/
lemma local_L1 {u : H} {f : Plane → ℝ} (e : ⇑u =ᵐ[volume] f)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x => |f x|) (closedBall 0 r) ∧
      (∫ x in closedBall 0 r, |f x|) ≤ 2*r*‖u‖ := by
  have c : ⇑|u| =ᵐ[volume] fun x => |f x| := by
    apply (Lp.coeFn_abs _).trans
    filter_upwards [e] with x hx
    rw [hx]
  refine ⟨((MemLp.ae_eq c (Lp.memLp |u|)).locallyIntegrable
    (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _),?_⟩
  have l : ⟪box 0 r,|u|⟫ = ∫ x in closedBall 0 r, |f x| := by
    unfold box
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    apply setIntegral_congr_ae measurableSet_closedBall
    filter_upwards [c] with x hx _
    simp [hx]
  rw [← l,← box_norm 0 hr,← norm_abs_eq_norm u]
  exact real_inner_le_norm _ _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Averaging pigeonhole. Let `S` be a finite set of indices, `u a ∈ L²(ℝ²)` be represented
almost everywhere by `f a` with `‖u a‖ ≤ A` for all `a`, and let `r > 0`. If for every `x`
with `‖x‖ ≤ r` some `a ∈ S` has `B ≤ |f a x|`, then `2r · B ≤ |S| · A`. -/
lemma select_small (S : Finset P) (u : P → H) (f : P → Plane → ℝ)
    (e : ∀ a, ⇑(u a) =ᵐ[volume] f a)
    {r A B : ℝ} (hr : 0 < r) (m : ∀ a, ‖u a‖ ≤ A)
    (b : ∀ x : Plane, ‖x‖ ≤ r → ∃ a ∈ S, B ≤ |f a x|) :
    (2*r) * B ≤ S.card * A := by
  classical
  have t a := local_L1 (e a) hr.le
  let V : Set Plane := closedBall 0 r
  let g := fun a x => |f a x|
  have i (a : P) (_ : a ∈ S) : Integrable (g a) (volume.restrict V) := (t a).1
  have l (x : Plane) (hx : x ∈ V) : B ≤ ∑ a ∈ S, g a x := by
    obtain ⟨a,m',j⟩ := b x (by simpa [V] using hx)
    exact j.trans (Finset.single_le_sum (f:=fun a => g a x)
      (fun y _ => abs_nonneg _) m')
  have d := setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    (integrable_finsetSum S i) measurableSet_closedBall l
  rw [setIntegral_const,box_size _ hr.le,smul_eq_mul,integral_finsetSum S i] at d
  have a : ∀ y ∈ S, (∫ x in V, g y x) ≤ 2*r*A :=
    fun y _ => (t y).2.trans (mul_le_mul_of_nonneg_left (m _) (by positivity))
  have k := d.trans (Finset.sum_le_sum a)
  rw [Finset.sum_const,nsmul_eq_mul] at k
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
  linarith only [k]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {Γ : Set P} {d n : ℕ}
  {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {u : P → C(I,H)} {f : P → C(I,ℝ)} {r h A B : ℝ}

/-- Sup bound from an `L²` bound, uniform in `ι`. Assume `Mesh ι Γ d`, `f : P → C(I,ℝ)` is
`Γ`-periodic and represents `u : P → C(I,H)` at every time, `‖u p‖ ≤ A` for all `p`, and `f`
is Lipschitz with constant `B` (`A, B ≥ 0`). Then for every `0 < h ≤ 1` and every `p`,
`‖f p‖ ≤ (2/h)^(d+1) · A + h · B`. -/
lemma Mesh.sup (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (hp : 0 < h) (hb : h ≤ 1) (ha : 0 ≤ A) (kb : 0 ≤ B)
    (m : ∀ p, ‖u p‖ ≤ A)
    (l : ∀ p q, ‖f p - f q‖ ≤ B*‖p-q‖) (p : P) :
    ‖f p‖ ≤ (2/h)^(d+1)*A + h*B := by
  obtain ⟨S,s,x⟩ := D h hp hb
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have e (y : Plane) (hy : ‖y‖ ≤ h) :
      ∃ a ∈ S, ‖f p t‖ - h*B ≤ |f (p+a+ι y) t| := by
    obtain ⟨a,k,z,hz,b⟩ := x y hy
    refine ⟨a,k,?_⟩
    let q := p+a+ι y
    have e : ‖q-(p+z)‖ ≤ h := by rwa [show q-(p+z)=a+ι y-z by unfold q;abel]
    have r := ((f q - f (p+z)).norm_coe_le_norm t).trans
      ((l _ _).trans (mul_le_mul_of_nonneg_left e kb))
    rw [c z hz p,_root_.sub_apply,norm_sub_rev] at r
    rw [← Real.norm_eq_abs]
    linarith [norm_sub_norm_le (f p t) (f q t)]
  have w := select_small S (fun a => u (p+a) t) (fun a y => f (p+a+ι y) t)
    (fun a => g t (p+a)) hp (fun a => ((u (p+a)).norm_coe_le_norm t).trans (m _)) e
  have a := w.trans (mul_le_mul_of_nonneg_right s ha)
  rw [pow_succ]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*h)
  have z : 2*h*((2/h)^d*(2/h)*A) = 4*((2/h)^d*A) := by field_simp;ring
  linarith only [a,z,show 0 ≤ (2/h)^d*A by positivity]

/-- Derivative version of `Mesh.sup`. Assume `Mesh ι Γ d`, `f` is `Γ`-periodic and represents
`u` at every time, `u` and `f` are `C^∞`, and `‖Dⁿu‖ ≤ A`, `‖Dⁿ⁺¹f‖ ≤ B` at every point. Then
for every `0 < h ≤ 1` and every `p`, `‖Dⁿf(p)‖ ≤ (2/h)^(d+1) · A + h · B`. -/
lemma Mesh.jet_bound (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (su : ContDiff ℝ ∞ u) (sf : ContDiff ℝ ∞ f) (hp : 0 < h) (hb : h ≤ 1)
    (a : ∀ p, ‖iteratedFDeriv ℝ n u p‖ ≤ A)
    (b : ∀ p, ‖iteratedFDeriv ℝ (n+1) f p‖ ≤ B) (p : P) :
    ‖iteratedFDeriv ℝ n f p‖ ≤ (2/h)^(d+1)*A + h*B := by
  have t := (norm_nonneg _).trans (a 0)
  have v := (norm_nonneg _).trans (b 0)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro m
  have pos : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  exact (D.sup (c.jet sf m) (g.evalJet su sf m) hp hb (mul_nonneg t pos) (mul_nonneg v pos)
    (fun q => evalJet_bound m q (a q)) (evalJet_lipschitz sf m b) p).trans
      (le_of_eq (by ring))

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Gevrey Finset
variable {r s : ℝ} {d : ℕ}

/-- The mesh width `s / (2 (n+1)²)` used for the derivative of order `n` at Gevrey radius
`s`. -/
def cell (s : ℝ) (n : ℕ) : ℝ := s / (2*((n:ℝ)+1)^2)
/-- The constant `(64 d² / s)^d` paid for a mesh of exponent `d` at Gevrey radius `s`. -/
def price (s : ℝ) (d : ℕ) : ℝ := (64*(d:ℝ)^2/s)^d

/-- For `s > 0` every mesh width `cell s n` is positive. -/
lemma cell_pos (hs : 0 < s) (n : ℕ) : 0 < cell s n := by unfold cell; positivity

/-- For `s ≤ 1` every mesh width `cell s n` is at most `1`. -/
lemma cell_small (le : s ≤ 1) (n : ℕ) : cell s n ≤ 1 := by
  rw [cell,div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- For `s > 0` and `d > 0` the constant `price s d` is positive. -/
lemma cost_pos (hs : 0 < s) (hd : 0<d) : 0 < price s d := by unfold price; positivity

/-- The mesh width converts the Gevrey weight of order `n` into half the weight of order
`n+1`: `weight s n * cell s n = weight s (n+1) / 2`. -/
lemma cell_weight (s : ℝ) (n : ℕ) : weight s n * cell s n = weight s (n+1)/2 := by
  rw [weight,cell,weight,Nat.factorial_succ,pow_succ s]
  push_cast
  have w : 0 < (n.factorial:ℝ) := by positivity
  field_simp

/-- For `d > 0` and all `n`, `((n+1)²)^d · 2⁻ⁿ ≤ (16 d²)^d`: the polynomial growth of the mesh
count in the order `n` is absorbed by a geometric factor. -/
lemma mesh_loss (hd : 0 < d) (n : ℕ) :
    (((n:ℝ)+1)^2)^d * (1/2:ℝ)^n ≤ (16*(d:ℝ)^2)^d := by
  have w : (1:ℝ) ≤ d := by exact_mod_cast hd
  let q := 1 - 1/(2*(d:ℝ))
  have a : 0 ≤ q := by
    unfold q
    rw [sub_nonneg,div_le_iff₀ (by positivity)];linarith
  have b : q ≤ 1 := sub_le_self _ (by positivity)
  have e : (1:ℝ)/2 ≤ q^d := by
    unfold q
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by unfold q at a;linarith) d)
    field_simp
    linarith
  have y := geom_sq a b n
  rw [show 1-q=1/(2*(d:ℝ)) by unfold q;ring] at y
  have z : ((n:ℝ)+1)^2 * q^n ≤ 16*(d:ℝ)^2 := by
    field_simp at y
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) e n) (by positivity)).trans
  rw [← pow_mul q, Nat.mul_comm d n,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) z _

/-- For `s > 0`, `2s ≤ r` and `d > 0`, the mesh count at order `n` is paid by halving the
radius: `weight s n · (2 / cell s n)^d ≤ price s d · weight r n`. -/
lemma cell_cost (hs : 0 < s) (h : 2*s ≤ r) (hd : 0 < d) (n : ℕ) :
    weight s n * (2/cell s n)^d ≤ price s d * weight r n := by
  have e : s^n ≤ (1/2:ℝ)^n*r^n := by
    rw [← mul_pow];exact pow_le_pow_left₀ hs.le (by linarith) _
  have c : 2/cell s n = (4/s)*((n:ℝ)+1)^2 := by unfold cell; field_simp;norm_num
  have k : price s d = (4/s)^d*(16*(d:ℝ)^2)^d := by
    rw [price,← mul_pow]
    congr 1
    field_simp
    ring
  rw [c,mul_pow,k,weight,weight]
  have y := mul_le_mul_of_nonneg_left (mesh_loss hd n)
    (show 0 ≤ (4/s)^d*r^n / (n.factorial:ℝ)^2 by have : 0 < r := (by linarith); positivity)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by positivity))
    (by positivity)).trans
  convert y using 1 <;> ring

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Hom Plane P} {Γ : Set P} {d n : ℕ}
  {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {u : P → C(I,H)} {f : P → C(I,ℝ)} {r h A B : ℝ}
open Gevrey Finset
variable {s : ℝ}

/-- Summation of the per-order bounds of `Mesh.jet_bound`. Let `s > 0`, `2s ≤ r`, and let
`a`, `b` be nonnegative sequences with `size r N a ≤ A` and `size s N b ≤ B` for all `N`. Then
the sequence `i ↦ (2 / cell s i)^(d+1) · a i + cell s i · b (i+1)` has all partial sums
`size s N` at most `price s (d+1) · A + B / 2`. -/
lemma absorb_cell (hs : 0 < s) (h : 2*s ≤ r)
    {a b : ℕ → ℝ} (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, size r i a ≤ A) (hb : ∀ i, size s i b ≤ B) (N : ℕ) :
    size s N (fun i => (2/cell s i)^(d+1)*a i + cell s i*b (i+1))
      ≤ price s (d+1)*A + B/2 := by
  have pd := Nat.zero_lt_succ d
  unfold size
  simp only [mul_add,Finset.sum_add_distrib]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha N) (cost_pos hs pd).le)
    rw [size,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cell_cost hs h pd i) (na i)
  · simp_rw [← mul_assoc,cell_weight,div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have w := hb (N+1)
    rw [size,sum_range_succ'] at w
    exact (le_add_of_nonneg_right (mul_nonneg (weight_nonneg hs.le 0) (nb 0))).trans w

/-- Self-improvement of the Gevrey size. Assume `Mesh ι Γ d`, `f` is `Γ`-periodic and
represents `u` at every time, `Bound r A u`, `Bound s B f`, `s ≤ 1` and `2s ≤ r`. Then
`Bound s (price s (d+1) · A + B / 2) f`: the size of `f` is halved up to a multiple of the
size of `u`. -/
lemma Mesh.improve (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (hu : Bound r A u) (hf : Bound s B f) (hb : s ≤ 1) (h : 2*s ≤ r) :
    Bound s (price s (d+1)*A + B/2) f := by
  obtain ⟨a,l,e⟩ := hu.jets
  obtain ⟨b,k,t⟩ := hf.jets
  exact ⟨hf.rad,hf.smooth,_,fun p i => D.jet_bound c g hu.smooth hf.smooth
    (cell_pos hf.rad i) (cell_small hb i) (fun q => l q i) (fun q => k q (i+1)) p,
    absorb_cell hf.rad h (envelope_nn' l) (envelope_nn' k) e t⟩

/-- Gevrey bound for the representative, independent of the embedding `ι`. Assume
`Mesh ι Γ d`, `f : P → C(I,ℝ)` is continuous, `Γ`-periodic and represents `u : P → C(I,H)` at
every time, `Bound r A u`, `0 < s ≤ 1` and `2s ≤ r`. Then `Bound s (3 · price s (d+1) · A) f`.
The proof starts from the `ι`-dependent bound `Bound.readout` and iterates `Mesh.improve`
until the dependence on `‖ι‖` has decayed below `price s (d+1)`. -/
lemma Mesh.embed (D : Mesh ι Γ d) (c : Repeats Γ f) (g : Graph ι u f)
    (hu : Bound r A u) (sf : Continuous f) (hs : 0 < s) (hb : s ≤ 1) (h : 2*s ≤ r) :
    Bound s (3*price s (d+1)*A) f := by
  have e : Bound s (embedCost r s ‖ι‖ * A) f := by
    rw [g.eq_lift hu.smooth sf]
    exact hu.readout ι hs (by linarith) le_rfl
  let C := price s (d+1)
  have pc : 0 < C := cost_pos hs (Nat.zero_lt_succ d)
  let B := embedCost r s ‖ι‖
  have j (n : ℕ) : Bound s ((2*C + B*(1/2)^n)*A) f := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using
        e.mono (mul_le_mul_of_nonneg_right (show B ≤ 2*C + B by linarith) hu.nn)
    | succ m ih =>
      apply (D.improve c g hu ih hb h).mono
      change C*A + _ ≤ _
      exact le_of_eq (by rw [pow_succ];ring)
  have t : Tendsto (fun n : ℕ => B*(1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  obtain ⟨n,y⟩ := (t.eventually (gt_mem_nhds pc)).exists
  apply (j n).mono
  apply mul_le_mul_of_nonneg_right _ hu.nn
  change 2*C + _ ≤ 3*C
  change B*(1/2)^n < C at y
  linarith

end
end BoussinesqWholePlane.Fiber
