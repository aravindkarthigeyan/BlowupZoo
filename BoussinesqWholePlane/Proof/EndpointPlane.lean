/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Newton

/-!
# Summation of the Newton corrections and the endpoint theorem on the plane

The Newton scheme of `Proof/Newton.lean` produces, from an approximate Lagrangian solution
(`Initial`), a sequence of trial solutions whose corrections decay geometrically in the fibrewise
energy class and whose two defects (the area defect and the momentum error) tend to zero. This
module sums the corrections and passes to the limit in every constraint, which gives an exact
Lagrangian solution (`Exact`): a motion with unit Jacobian whose pulled-back momentum residual is
orthogonal to the divergence-free fields `free` on every plane slice. The projected momentum
equation is passed to the limit in the actual Hilbert space `L²(ℝ²; ℝ²)` of each plane slice,
using that `freeᗮ` is closed.

Conventions: `P` is a real normed parameter space and `ι : ℝ² →L[ℝ] P` embeds the label plane;
fields are maps `P → C([0,T], ℝ)`; a `Body` is a triple (displacement, velocity, acceleration) of
vector fields; `Bound r A` is the Gevrey-2 bound with weights `r^n / (n!)²`; `Energy ι r A` is
the same bound for the `L²(ℝ²)`-valued lift along plane slices and `Mult ι r A` the one for the
field itself (sup norm over time), together with a bounded continuous representation of its plane
slices.

## Main definitions

* `Point`: convergence of a sequence of fields at every parameter `p`, uniformly in time.
* `Near`: convergence of a sequence of bodies in the energy class with rates tending to zero.
* `limitRadius`, `exitRadius`, `exitCost`: the Gevrey radii and the constant of the conclusion.

## Main results

* `Bound.sum`, `Energy.sum`, `Energy.complete`, `BodyEnergy.complete`: Gevrey and energy bounds
  are stable under absolutely convergent sums, and geometric increments have a limit.
* `Located.closed`: membership of plane slices in a closed subspace survives energy limits.
* `Trial.limit`: a limit of trial solutions whose defects tend to zero is an exact solution.
* `Initial.endpoint`: the material endpoint theorem on the plane.

Companion: "The infinite correction and its remainder" (page 24 of the proof companion).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {r A B : ℝ} {a : ℕ → ℝ} {f : ℕ → P → E}
open Gevrey

/-- For `r > 0` the Gevrey weight `weight r n = r^n / (n!)²` is strictly positive. -/
lemma weight_positive (hr : 0<r) (n : ℕ) : 0 < weight r n := by
  unfold weight
  positivity

/-- Let `r > 0`, let `a` be a summable real sequence and `v n i ≥ 0` a double sequence whose
truncated Gevrey sums satisfy `size r N (v n) = ∑ i < N, r^i / (i!)² * v n i ≤ a n` for all `n`
and `N`. Then for each fixed order `i` the series `∑ n, v n i` is summable. -/
lemma summable_envelope {v : ℕ → ℕ → ℝ} (hr : 0<r) (s : Summable a)
    (nv : ∀ n i, 0 ≤ v n i) (h : ∀ n N, size r N (v n) ≤ a n) (i : ℕ) :
    Summable (fun n => v n i) := by
  apply Summable.of_nonneg_of_le (fun n => nv n i) _ (s.div_const (weight r i))
  intro n
  rw [le_div_iff₀ (weight_positive hr i),mul_comm]
  exact (size_zero_le hr.le (nv n) i).trans (h n (i+1))

/-- Gevrey envelopes can be summed termwise: let `r > 0`, `∑ n, a n = A`, and let `v n i ≥ 0`
satisfy `size r N (v n) ≤ a n` for all `n` and `N`. Then the summed envelope `i ↦ ∑' n, v n i` has
truncated Gevrey sums `size r N (fun i => ∑' n, v n i) ≤ A` for every `N`. -/
lemma sum_envelope {v : ℕ → ℕ → ℝ} (hr : 0<r) (s : HasSum a A)
    (nv : ∀ n i, 0 ≤ v n i) (h : ∀ n N, size r N (v n) ≤ a n) (N : ℕ) :
    size r N (fun i => ∑' n, v n i) ≤ A := by
  have m (i : ℕ) := summable_envelope hr s.summable nv h i
  have t (i : ℕ) := (m i).mul_left (weight r i)
  have y : Summable (fun n => size r N (v n)) :=
    summable_sum (f:=fun i n => weight r i * v n i) (s:=Finset.range N) fun i _ => t i
  have q := y.tsum_le_tsum (fun n => h n N) s.summable
  rw [s.tsum_eq] at q
  unfold size at q ⊢
  rw [Summable.tsum_finsetSum (f:=fun i n => weight r i*v n i) (s:=Finset.range N)
    (fun i _ => t i)] at q
  simpa only [tsum_mul_left] using q

variable [CompleteSpace E]

/-- Countable sums preserve Gevrey bounds: if `E` is complete, `∑ n, a n = A` and every
`f n : P → E` satisfies the global Gevrey-2 bound `Bound r (a n) (f n)`, then the pointwise sum
`p ↦ ∑' n, f n p` is smooth and satisfies `Bound r A`. -/
lemma Bound.sum (s : HasSum a A) (h : ∀ n, Bound r (a n) (f n)) :
    Bound r A (fun p => ∑' n, f n p) := by
  have hr := (h 0).rad
  choose v b k using fun n => (h n).jets
  have nv (n : ℕ) := envelope_nn' (b n)
  have m (i : ℕ) := summable_envelope hr s.summable nv k i
  have d (n : ℕ) : ContDiff ℝ ∞ (f n) := (h n).smooth
  have q : ∀ (i : ℕ) n p, (i : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ i (f n) p‖ ≤ v n i :=
    fun i n p _ => b n p i
  refine ⟨hr,contDiff_tsum (N:=⊤) (v:=fun i n => v n i) d (fun i _ => m i) q,
    _,?_,sum_envelope hr s nv k⟩
  intro p i
  rw [iteratedFDeriv_tsum_apply (N:=⊤) (v:=fun i n => v n i)
    d (fun i _ => m i) q le_top p]
  have j := Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => b n p i) (m i)
  exact (norm_tsum_le_tsum_norm j).trans (j.tsum_le_tsum (fun n => b n p i) (m i))

/-- If `E` is complete, `a` is summable and `Bound r (a n) (f n)` holds for every `n`, then the
series `∑ n, f n p` is summable at every point `p` (because `‖f n p‖ ≤ a n`). -/
lemma Bound.summable (s : Summable a) (h : ∀ n, Bound r (a n) (f n)) (p : P) :
    Summable (fun n => f n p) :=
  Summable.of_norm_bounded s fun i => (h i).value p

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {a : ℕ → ℝ} {u : ℕ → P → Path T H} {f g : ℕ → Field P T} {x y : Field P T}

/-- The fibrewise `L²` representation passes to sums. Suppose every `u n : P → Path T H`
represents `f n` (`Graph ι (u n) (f n)`: for all `t` and `p` the class `u n p t ∈ L²(ℝ²)` is a.e.
equal to the plane slice `a ↦ f n (p + ι a) t`), and that for every `p` the series `∑ n, u n p`
and `∑ n, f n p` are summable (in the sup norms of `C([0,T], L²)` and `C([0,T], ℝ)`). Then
`p ↦ ∑' n, u n p` represents `p ↦ ∑' n, f n p`. -/
lemma Graph.sum (h : ∀ n, Graph ι (u n) (f n)) (k : ∀ p, Summable fun n => u n p)
    (l : ∀ p, Summable fun n => f n p) :
    Graph ι (fun p => ∑' n, u n p) (fun p => ∑' n, f n p) := by
  intro t p
  have g := ((k p).hasSum.map (timeEval t) (timeEval t).continuous).tendsto_sum_nat
  have m (x : Plane) :=
    ((l (p+ι x)).hasSum.map (timeEval t) (timeEval t).continuous).tendsto_sum_nat
  apply ae_limit g m
  intro n
  have r (i : ℕ) : ⇑(u i p t) =ᵐ[volume] fun z => f i (p+ι z) t := h i t p
  apply (Lp.coeFn_finsetSum (Finset.range n) (fun i => u i p t)).trans
  filter_upwards [ae_all_iff.mpr r] with z hz
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hz i

/-- If `a` is summable and `Energy ι r (a n) (f n)` holds for every `n`, then the series
`∑ n, f n p` is summable in `C([0,T], ℝ)` at every `p`. The sup bound on the terms comes from the
embedding `Energy.embed` at radius `r/2`, with constant `embedCost r (r/2) ‖ι‖`. -/
lemma Energy.summable (s : Summable a) (h : ∀ n, Energy ι r (a n) (f n)) (p : P) :
    Summable (fun n => f n p) := by
  have hr := (h 0).rad
  exact Bound.summable (s.mul_left (embedCost r (r/2) ‖ι‖))
    (fun n => ((h n).embed (by positivity) (by linarith) le_rfl).sup) p

/-- The fibrewise energy class is closed under absolutely convergent sums: if `∑ n, a n = A` and
`Energy ι r (a n) (f n)` holds for every `n`, then `Energy ι r A (fun p => ∑' n, f n p)`. -/
lemma Energy.sum (s : HasSum a A) (h : ∀ n, Energy ι r (a n) (f n)) :
    Energy ι r A (fun p => ∑' n, f n p) := by
  have hr := (h 0).rad
  have t : Bound (r/2) (embedCost r (r/2) ‖ι‖*A) (fun p => ∑' n, f n p) :=
    Bound.sum (s.mul_left _) (fun n => ((h n).embed (by positivity) (by linarith) le_rfl).sup)
  choose v b k using fun n => (h n).rep
  exact ⟨t.smooth.continuous,_,Bound.sum s b,Graph.sum k (Bound.summable s.summable b)
    (Energy.summable s.summable h)⟩

/-- The geometric series `∑ n, A * (1/2)^n` has sum `2 * A`, for every real `A`. This is
`hasSum_geometric_of_lt_one` (equivalently `hasSum_geometric_two`) multiplied by `A`. -/
lemma half_sum (A : ℝ) : HasSum (fun n : ℕ => A*(1/2)^n) (2*A) := by
  convert (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left A using 1
  ring

/-- The geometric tail `∑ i, A * (1/2)^(i+n)` has sum `2 * A * (1/2)^n`. -/
lemma half_tail (A : ℝ) (n : ℕ) :
    HasSum (fun i : ℕ => A*(1/2)^(i+n)) (2*A*(1/2)^n) := by
  simpa only [pow_add,← mul_assoc] using (half_sum A).mul_right ((1/2)^n)

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {a : ℕ → ℝ} {u : ℕ → P → Path T H} {f g : ℕ → Field P T} {x y : Field P T}

/-- Completeness of the energy class along geometrically decaying increments: if
`Energy ι r (A * (1/2)^n) (f (n+1) - f n)` for all `n`, then there is a field `x` with
`Energy ι r (2 * A * (1/2)^n) (x - f n)` for all `n`. The limit constructed is
`f 0 + ∑' n, (f (n+1) - f n)`. -/
lemma Energy.complete (h : ∀ n, Energy ι r (A*(1/2)^n) (f (n+1)-f n)) :
    ∃ x, ∀ n : ℕ, Energy ι r (2*A*(1/2)^n) (x-f n) := by
  let g := fun n => f (n+1)-f n
  let x := fun p => ∑' n, g n p
  refine ⟨x+f 0,fun n => ?_⟩
  have e : x + f 0 - f n = fun p => ∑' i, g (i+n) p := by
    funext p
    have k : Summable (fun n => g n p) := Energy.summable (half_sum A).summable h p
    have w := ((hasSum_nat_add_iff' n).mpr k.hasSum).tsum_eq
    have v : ∑ i ∈ Finset.range n, g i p = f n p - f 0 p :=
      Finset.sum_range_sub (fun i => f i p) n
    rw [w,v]
    change x p + f 0 p - f n p = x p - (f n p-f 0 p)
    abel
  rw [e]
  exact Energy.sum (half_tail A n) (fun i => h (i+n))

variable {X : ℕ → Vec P T} {Y : ℕ → Body P T}

/-- Vector version of `Energy.complete`: if the increments of a sequence of vector fields `X n`
satisfy `VectorBound ι r (A * (1/2)^n) (X (n+1) - X n)` (the energy bound on both components) for
all `n`, then there is a vector field `x` with `VectorBound ι r (2 * A * (1/2)^n) (x - X n)` for
all `n`. -/
lemma VectorBound.complete (h : ∀ n, VectorBound ι r (A*(1/2)^n) (X (n+1)-X n)) :
    ∃ x, ∀ n : ℕ, VectorBound ι r (2*A*(1/2)^n) (x-X n) := by
  obtain ⟨x,b⟩ := Energy.complete (f:=fun n => (X n).1) (fun n => (h n).x)
  obtain ⟨y,c⟩ := Energy.complete (f:=fun n => (X n).2) (fun n => (h n).y)
  exact ⟨(x,y),fun n => ⟨b n,c n⟩⟩

/-- Body version of `Energy.complete`: if the increments of a sequence of bodies `Y n`
(triples of vector fields) satisfy `BodyEnergy ι r (A * (1/2)^n) (Y (n+1) - Y n)` for all `n`,
then there is a body `y` with `BodyEnergy ι r (2 * A * (1/2)^n) (y - Y n)` for all `n`. -/
lemma BodyEnergy.complete (h : ∀ n, BodyEnergy ι r (A*(1/2)^n) (Y (n+1)-Y n)) :
    ∃ y, ∀ n : ℕ, BodyEnergy ι r (2*A*(1/2)^n) (y-Y n) := by
  obtain ⟨x,b⟩ := VectorBound.complete (X:=fun n => (Y n).1) (fun n => (h n).a)
  obtain ⟨y,c⟩ := VectorBound.complete (X:=fun n => (Y n).2.1) (fun n => (h n).b)
  obtain ⟨z,d⟩ := VectorBound.complete (X:=fun n => (Y n).2.2) (fun n => (h n).c)
  exact ⟨(x,y,z),fun n => ⟨b n,c n,d n⟩⟩

/-- `A * (1/2)^n → 0` as `n → ∞`, for every real `A`. This is
`tendsto_pow_atTop_nhds_zero_of_lt_one` at `1/2` combined with `Filter.Tendsto.const_mul`. -/
lemma half_zero (A : ℝ) : Tendsto (fun n : ℕ => A*(1/2)^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul A

/-- The Newton remainder `remainder A n = A * (1/128)^n` tends to `0` as `n → ∞`. -/
lemma rem_zero (A : ℝ) : Tendsto (remainder A) atTop (𝓝 0) := by
  unfold remainder
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/128:ℝ))
    (by norm_num) (by norm_num)).const_mul A

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {a : ℕ → ℝ} {u : ℕ → P → Path T H} {f g : ℕ → Field P T} {x y : Field P T}

variable {Γ : Set P} {S : Submodule ℝ HV} {v : Vec P T} {V : ℕ → Vec P T}

/-- The constraint `Located ι S` is closed under energy limits. Let `S` be a closed subspace of
the vector `L²` space `HV`, let every `V n` be located in `S` (for all `p` and `t` the plane slice
`a ↦ V n (p + ι a) t` is a.e. equal to an element of `S`), and suppose
`VectorBound ι r (a n) (v - V n)` for all `n` with `a n → 0`. Then `v` is located in `S`. -/
lemma Located.closed (c : IsClosed (S : Set HV)) (h : ∀ n, Located ι S (V n))
    (s : Tendsto a atTop (𝓝 0)) (d : ∀ n, VectorBound ι r (a n) (v-V n)) :
    Located ι S v := by
  intro p t
  choose w hw k using fun n => h n p t
  choose b g e using fun n => (d n).input
  let z := b 0 p t + w 0
  have q (n) : Realizes ι v p t (b n p t+w n) := by
    simpa only [sub_add_cancel] using (g n p t).add (k n)
  have j : Tendsto w atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have o : Tendsto (fun n => 4*a n) atTop (𝓝 0) := by simpa using s.const_mul 4
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) o
    have l : z = b n p t+w n := (q 0).unique (q n)
    rw [l,norm_sub_rev,add_sub_cancel_right]
    exact ((b n p).norm_coe_le_norm _).trans ((e n).value p)
  exact ⟨z,c.mem_of_tendsto j (Eventually.of_forall hw),q 0⟩

/-- `Point f x`: the sequence of fields `f n : P → C([0,T], ℝ)` converges to `x` at every
parameter `p ∈ P`, in the sup norm over time, i.e. `f n p → x p` in `C([0,T], ℝ)` for each `p`.
No uniformity in `p` is required. -/
def Point (f : ℕ → Field P T) (x : Field P T) :=
  ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (x p))

section
omit [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- If `Point f x`, then `f n p t → x p t` for every parameter `p` and every time `t ∈ [0,T]`. -/
lemma Point.eval (h : Point f x) (p : P) (t : Time T) :
    Tendsto (fun n => f n p t) atTop (𝓝 (x p t)) :=
  ((timeEval t).continuous.tendsto _).comp (h p)

/-- Vanishing at a fixed time passes to pointwise limits: if `Point f x` and every `f n`
vanishes identically at time `t` (`Gone (f n) t`, i.e. `f n p t = 0` for all `p`), then so does
`x`. -/
lemma Point.gone (h : Point f x) {t : Time T} (d : ∀ n, Gone (f n) t) : Gone x t :=
  fun p => tendsto_nhds_unique_of_eventuallyEq (h.eval p t) tendsto_const_nhds
    (Eventually.of_forall (fun n => d n p))

/-- The integral relation `Step ht` (for all `p` and `t ∈ [0,T]`,
`x p t - x p 0 = ∫ u in 0..t, y p u`) passes to pointwise limits: if `Point f x`, `Point g y` and
`Step ht (f n) (g n)` for all `n`, then `Step ht x y`. -/
lemma Point.step (h : Point f x) (k : Point g y) (d : ∀ n, Step ht (f n) (g n)) :
    Step ht x y := by
  intro p
  apply Rate.iff_map.mpr
  intro t
  have m := ((endpointMap ht t).continuous.tendsto _).comp ((h p).prodMk_nhds (k p))
  exact tendsto_nhds_unique_of_eventuallyEq m tendsto_const_nhds
    (Eventually.of_forall fun n => Rate.iff_map.mp (d n p) t)

/-- If `‖x p - f n p‖ ≤ a n` for all `n` and `p` (sup norm over `[0,T]`) and `a n → 0`, then
`Point f x`. -/
lemma Point.of_bound (s : Tendsto a atTop (𝓝 0)) (d : ∀ n p, ‖x p - f n p‖ ≤ a n) :
    Point f x := by
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_sub_rev _ _).le.trans (d n p)) s

/-- Pointwise limits of fields are additive: `Point f x` and `Point g y` give
`Point (fun n => f n + g n) (x + y)`. -/
lemma Point.add (h : Point f x) (k : Point g y) : Point (fun n => f n+g n) (x+y) :=
  fun p => (h p).add (k p)
/-- Pointwise limits of fields respect subtraction: `Point f x` and `Point g y` give
`Point (fun n => f n - g n) (x - y)`. -/
lemma Point.sub (h : Point f x) (k : Point g y) : Point (fun n => f n-g n) (x-y) :=
  fun p => (h p).sub (k p)
/-- Pointwise limits of fields are multiplicative: `Point f x` and `Point g y` give
`Point (fun n => f n * g n) (x * y)`. -/
lemma Point.mul (h : Point f x) (k : Point g y) : Point (fun n => f n*g n) (x*y) :=
  fun p => (h p).mul (k p)
/-- The constant sequence at a field `x` converges pointwise to `x`. -/
lemma Point.const (x : Field P T) : Point (fun _ => x) x := fun _ => tendsto_const_nhds

/-- Pointwise limits are unique: if `Point f x`, `Point g y` and `f n = g n` for all `n`, then
`x = y`. -/
lemma Point.unique (h : Point f x) (k : Point g y) (e : ∀ n, f n = g n) : x=y :=
  funext fun p => tendsto_nhds_unique_of_eventuallyEq (h p) (k p)
    (Eventually.of_forall fun n => congrFun (e n) p)
end

omit [NormedSpace ℝ P] in
/-- Periodicity passes to pointwise limits: if `Point f x` and every `f n` is invariant under
translation of the parameter by each element of `Γ ⊆ P` (`Repeats Γ (f n)`), then so is `x`. -/
lemma Point.repeat (h : Point f x) (e : ∀ n, Repeats Γ (f n)) : Repeats Γ x :=
  fun z hz p => tendsto_nhds_unique_of_eventuallyEq (h (p+z)) (h p)
    (Eventually.of_forall fun n => e n z hz p)

/-- Convergence in the energy class implies pointwise convergence: if `Energy ι r (a n) (x - f n)`
for all `n` and `a n → 0`, then `Point f x`. -/
lemma Point.energy (s : Tendsto a atTop (𝓝 0)) (d : ∀ n, Energy ι r (a n) (x-f n)) :
    Point f x := by
  have hr := (d 0).rad
  have k : Tendsto (fun n => embedCost r (r/2) ‖ι‖*a n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using s.const_mul (embedCost r (r/2) ‖ι‖)
  exact Point.of_bound k fun n p =>
    ((d n).embed (show 0<r/2 by positivity) (by linarith) le_rfl).sup.value p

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
variable {a b' : ℕ → ℝ} {m n : ℕ → Body P T} {w' : ℕ → Vec P T}

/-- `Near ι r a m X`: the sequence of bodies `m i` (triples displacement, velocity, acceleration
of vector fields on `P`) converges to the body `X` in the fibrewise energy class at Gevrey radius
`r`, with rates `a i → 0`, and the limit `X` has finite energy. This is the convergence hypothesis
under which the constraints of trial solutions pass to the limit in `Trial.limit`. -/
structure Near (ι : Hom Plane P) (r : ℝ) (a : ℕ → ℝ) (m : ℕ → Body P T) (X : Body P T) : Prop where
  /-- The convergence rates tend to zero. -/
  decay : Tendsto a atTop (𝓝 0)
  /-- The `i`-th approximant differs from the limit by at most `a i` in the energy class:
  `BodyEnergy ι r (a i) (X - m i)`. -/
  diff : ∀ i, BodyEnergy ι r (a i) (X-m i)
  /-- The limit has finite energy at radius `r`: `BodyEnergy ι r A X` for some `A`. -/
  finite : ∃ A, BodyEnergy ι r A X

namespace Near
variable (d : Near ι r a m X)
include d

/-- The Gevrey radius `r` of a `Near` hypothesis is positive. -/
lemma rad : 0<r := (d.diff 0).rad

/-- The limit `X` of a `Near` sequence is smooth: each of its six scalar components is a
`C^∞` map `P → C([0,T], ℝ)`. -/
lemma nice : Nice X := d.finite.choose_spec.nice

/-- Every approximant `m i` of a `Near` sequence is smooth (all six scalar components are
`C^∞` maps `P → C([0,T], ℝ)`). -/
lemma approx (i : ℕ) : Nice (m i) := by
  simpa only [sub_sub_cancel] using d.nice.sub (d.diff i).nice

/-- Being a motion passes to the limit: if `Near ι r a m X` and every `m i` satisfies
`Motion ht` (componentwise, the displacement minus its initial value is the time integral of the
velocity, and likewise the velocity for the acceleration), then `X` satisfies `Motion ht`. -/
lemma path (h : ∀ i, Motion ht (m i)) : Motion ht X := by
  have x := Point.energy (x:=X.1.1) (f:=fun i => (m i).1.1) d.decay fun i => (d.diff i).a.x
  have y := Point.energy (x:=X.1.2) (f:=fun i => (m i).1.2) d.decay fun i => (d.diff i).a.y
  have u := Point.energy (x:=X.2.1.1) (f:=fun i => (m i).2.1.1) d.decay fun i => (d.diff i).b.x
  have v := Point.energy (x:=X.2.1.2) (f:=fun i => (m i).2.1.2) d.decay fun i => (d.diff i).b.y
  have j := Point.energy (x:=X.2.2.1) (f:=fun i => (m i).2.2.1) d.decay fun i => (d.diff i).c.x
  have k := Point.energy (x:=X.2.2.2) (f:=fun i => (m i).2.2.2) d.decay fun i => (d.diff i).c.y
  exact ⟨⟨x.step u fun i => (h i).pos.x,y.step v fun i => (h i).pos.y⟩,
    ⟨u.step j fun i => (h i).vel.x,v.step k fun i => (h i).vel.y⟩⟩

/-- Periodicity passes to the limit: if `Near ι r a m X` and all components of every `m i` are
invariant under translation of the parameter by the elements of `Γ`, then so are those of `X`. -/
lemma cyclic (h : ∀ i, Cyclic Γ (m i)) : Cyclic Γ X := by
  have q {v : Field P T} {f : ℕ → Field P T} (g : ∀ i, Energy ι r (a i) (v-f i))
      (j : ∀ i, Repeats Γ (f i)) : Repeats Γ v := (Point.energy d.decay g).repeat j
  exact ⟨⟨q (f:=fun i => (m i).1.1) (fun i => (d.diff i).a.x) (fun i => (h i).a.x),
    q (f:=fun i => (m i).1.2) (fun i => (d.diff i).a.y) (fun i => (h i).a.y)⟩,
    ⟨q (f:=fun i => (m i).2.1.1) (fun i => (d.diff i).b.x) (fun i => (h i).b.x),
    q (f:=fun i => (m i).2.1.2) (fun i => (d.diff i).b.y) (fun i => (h i).b.y)⟩,
    ⟨q (f:=fun i => (m i).2.2.1) (fun i => (d.diff i).c.x) (fun i => (h i).c.x),
    q (f:=fun i => (m i).2.2.2) (fun i => (d.diff i).c.y) (fun i => (h i).c.y)⟩⟩

/-- If `Near ι r a m X` and the displacement of every `m i` vanishes identically at the time
`t`, then the displacement `X.1` of the limit vanishes identically at `t`. -/
lemma vanishes {t : Time T} (h : ∀ i, Vanishes (m i).1 t) : Vanishes X.1 t :=
  Vanishes.mk
    ((Point.energy (f:=fun i => (m i).1.1) d.decay (fun i => (d.diff i).a.x)).gone
      fun i => (h i).fst)
    ((Point.energy (f:=fun i => (m i).1.2) d.decay (fun i => (d.diff i).a.y)).gone
      fun i => (h i).snd)

/-- If `Near ι r a m X` and `0 < s < r`, the deformation gradients `frame ι x = 1 + D ι x` of
the displacements converge in the multiplier (Gevrey sup) class at radius `s`:
`MatrixBound ι s (dCost r s ‖ι‖ * a i) (frame ι X.1 - frame ι (m i).1)` for every `i`. -/
lemma frames_diff (i : ℕ) (hs : 0<s) (j : s<r) :
    MatrixBound ι s (dCost r s ‖ι‖ * a i) (frame ι X.1 - frame ι (m i).1) := by
  have q := (d.diff i).a.der hs j le_rfl
  change MatrixBound _ _ _ (D ι (X.1-(m i).1)) at q
  rw [D_sub _ d.nice.a (d.approx i).a] at q
  rw [frame,frame,add_sub_add_left_eq_sub]
  exact q

end Near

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
variable {a b' : ℕ → ℝ} {m n : ℕ → Body P T} {w' : ℕ → Vec P T}

/-- Convergence in the multiplier class implies pointwise convergence: if
`Mult ι r (a i) (v - l i)` for all `i` and `a i → 0`, then `Point l v`. -/
lemma Point.mult {v : Field P T} {l : ℕ → Field P T}
    (s : Tendsto a atTop (𝓝 0)) (h : ∀ i, Mult ι r (a i) (v-l i)) :
    Point l v :=
  Point.of_bound s fun i p => (h i).sup.value p

/-- If `Mult ι r (a i) (l i)` for all `i` and `a i → 0`, then the fields `l i` converge
pointwise to `0` (`Point l 0`). -/
lemma Point.mult_zero {l : ℕ → Field P T}
    (s : Tendsto a atTop (𝓝 0)) (h : ∀ i, Mult ι r (a i) (l i)) :
    Point l 0 := by
  apply Point.mult (ι:=ι) (r:=r) s
  intro i
  rw [zero_sub]
  exact (h i).neg

/-- If `a n → 0` then `A * a n → 0`, for every real constant `A`. This is
`Filter.Tendsto.const_mul` specialized to the limit `0`. -/
lemma scalar_zero (s : Tendsto a atTop (𝓝 0)) (A : ℝ) :
    Tendsto (fun n => A*a n) atTop (𝓝 0) := by simpa only [mul_zero] using s.const_mul A

/-- If `a n → 0` and `b' n → 0` then `a n + b' n → 0`. This is `Filter.Tendsto.add`
specialized to the limits `0`. -/
lemma add_zero_limit (s : Tendsto a atTop (𝓝 0)) (t : Tendsto b' atTop (𝓝 0)) :
    Tendsto (fun n => a n+b' n) atTop (𝓝 0) := by simpa only [add_zero] using s.add t

/-- If `Near ι r a m X`, the Jacobian determinants of the approximants,
`area ι (m i).1 = det (1 + D ι (m i).1)`, converge pointwise (in the sense of `Point`) to the
Jacobian determinant `area ι X.1` of the limit. -/
lemma Near.area (d : Near ι r a m X) :
    Point (fun i => area ι (m i).1) (area ι X.1) := by
  have hr := d.rad
  have g := scalar_zero d.decay (dCost r (r/2) ‖ι‖)
  have q i := d.frames_diff i (s:=r/2) (by positivity) (by linarith)
  have t {v : Field P T} (f : Mat P T → Field P T)
      (e : ∀ i, Mult ι (r/2) (dCost r (r/2) ‖ι‖*a i) (v-f (frame ι (m i).1))) :=
    Point.mult (l:=fun i => f (frame ι (m i).1)) g e
  have j := t (v:=(frame ι X.1).1.1) (fun z => z.1.1) fun i => (q i).x.x
  have k := t (v:=(frame ι X.1).1.2) (fun z => z.1.2) fun i => (q i).x.y
  have l := t (v:=(frame ι X.1).2.1) (fun z => z.2.1) fun i => (q i).y.x
  have g' := t (v:=(frame ι X.1).2.2) (fun z => z.2.2) fun i => (q i).y.y
  exact (j.mul g').sub (k.mul l)

/-- If `VectorBound ι r (a i) (w' i)` for all `i` and `a i → 0`, then the divergences
`div ι (w' i)` converge pointwise to `0` (in the sense of `Point`). -/
lemma div_limit (s : Tendsto a atTop (𝓝 0)) (d : ∀ i, VectorBound ι r (a i) (w' i)) :
    Point (fun i => div ι (w' i)) 0 := by
  have hr := (d 0).rad
  have q i := ((d i).der (s:=r/2) (by positivity) (by linarith) le_rfl).div
  exact Point.mult_zero (scalar_zero (scalar_zero s _) _) q

/-- Difference formula for the pulled-back momentum residual
`pull ι θ X = (frame ι X.1)ᵀ (X.2.2 - (0,θ))`, where `turn` is the transpose and
`net θ X = X.2.2 - (0,θ)` is the acceleration minus the buoyancy force:
`pull ι θ X - pull ι θ Y = (frame ι X.1 - frame ι Y.1)ᵀ (net θ X) + (frame ι Y.1)ᵀ (X - Y).2.2`. -/
lemma pull_gap (ι : Hom Plane P) (θ : Field P T) (X Y : Body P T) :
    pull ι θ X - pull ι θ Y =
    times (turn (frame ι X.1 - frame ι Y.1)) (net θ X) +
    times (turn (frame ι Y.1)) (X-Y).2.2 := by
  have l : (X-Y).2.2 = net θ X - net θ Y := (sub_sub_sub_cancel_right _ _ _).symm
  rw [l,turn_sub,sub_times,times_sub,pull,pull]
  abel

/-- A `Near` sequence has uniformly bounded energy: there is `A` with `BodyEnergy ι r A (m i)`
for every `i`. -/
lemma Near.uniform (d : Near ι r a m X) : ∃ A, ∀ i, BodyEnergy ι r A (m i) := by
  obtain ⟨N,b⟩ := d.decay.bddAbove_range
  obtain ⟨M,c⟩ := d.finite
  refine ⟨M+N,fun i => ?_⟩
  have h := c.sub ((d.diff i).mono (b (mem_range_self i)))
  rwa [sub_sub_cancel] at h

/-- If `Near ι r a m X` and `0 < s < r`, the deformation gradients `frame ι (m i).1` of the
approximants are bounded in the multiplier class at radius `s`, uniformly in `i`. -/
lemma Near.frames_bound (d : Near ι r a m X) (hs : 0<s) (e : s<r) :
    ∃ A, ∀ i, MatrixBound ι s A (frame ι (m i).1) := by
  obtain ⟨M,c⟩ := d.uniform
  exact ⟨_,fun i => (MatrixBound.unit hs).add ((c i).a.der hs e le_rfl)⟩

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
variable {a b' : ℕ → ℝ} {m n : ℕ → Body P T} {w' : ℕ → Vec P T}

/-- If `Near ι r a m X`, the temperature satisfies `Energy ι r B θ` and `0 < s < r`, then the
pulled-back momentum residuals converge in the energy class at radius `s` at the rate of the
sequence: there is `C` with `VectorBound ι s (C * a i) (pull ι θ X - pull ι θ (m i))` for
all `i`. -/
lemma Near.pull_bound (d : Near ι r a m X) (v : Energy ι r B θ) (hs : 0<s) (j : s<r) :
    ∃ C, ∀ i, VectorBound ι s (C*a i) (pull ι θ X - pull ι θ (m i)) := by
  obtain ⟨N,k⟩ := d.frames_bound hs j
  obtain ⟨A,h⟩ := d.finite
  refine ⟨2*dCost r s ‖ι‖*(A+B) + 2*N, fun i => ?_⟩
  rw [pull_gap]
  exact ((((h.net v).shrink hs j.le).times (d.frames_diff i hs j).turn).add
    (((d.diff i).c.shrink hs j.le).times (k i).turn)).mono (le_of_eq (by ring))

/-- Passage to the limit in the Newton scheme. Let `m i` be trial solutions (`Trial`) for the
temperature `θ` with flux triples `n i` (measuring the area defect) and momentum errors `w' i`,
so that `div ι (n i).1 = 1 - area ι (m i).1` and the slices of `pull ι θ (m i) - w' i` lie in
`freeᗮ`.
Assume `m i → X` in the energy class at radius `r` (`Near ι r a m X`), `Energy ι r B θ`, and that
the defects are bounded by `b' i → 0` (`Errors ι r (b' i) (n i) (w' i)`). Then `X` is an exact
Lagrangian solution (`Exact ι Γ ht θ X`): a `Γ`-periodic motion with zero initial displacement,
Jacobian determinant `1`, and pulled-back momentum residual `pull ι θ X` with slices in `freeᗮ`
(`θ` is `Γ`-periodic as part of `Trial`). The constant `B` and the energy of `X` are only required
to be finite. -/
theorem Trial.limit (h : ∀ i, Trial ι Γ ht θ (m i) (n i) (w' i))
    (d : Near ι r a m X) (v : Energy ι r B θ)
    (s : Tendsto b' atTop (𝓝 0)) (g : ∀ i, Errors ι r (b' i) (n i) (w' i)) :
    Exact ι Γ ht θ X := by
  refine ⟨d.path fun i => (h i).path,d.vanishes fun i => (h i).init,(h 0).repeatT,
    d.cyclic fun i => (h i).repeatX,?_,?_⟩
  · have q := div_limit (w':=fun i => (n i).1) s fun i => (g i).flux.a
    have k := d.area.unique ((Point.const 1).sub q) fun i => by
      rw [(h i).area,sub_sub_cancel]
    rwa [sub_zero] at k
  · have hr := d.rad
    have l : 0<r/2 := by positivity
    have j : r/2<r := by linarith
    obtain ⟨c,p⟩ := d.pull_bound v l j
    apply Located.closed free.isClosed_orthogonal (fun i => (h i).mom)
      (add_zero_limit (scalar_zero d.decay c) s) (r:=r/2)
    intro i
    rw [← sub_add]
    exact (p i).add ((g i).mom.shrink l j.le)

omit [NormedSpace ℝ P] in
/-- A field that does not depend on the parameter `p` is invariant under translation by the
elements of any set `Γ ⊆ P`. -/
lemma Repeats.const (v : Line T) : Repeats Γ (fun _ => v) := fun _ _ _ => rfl

/-- An energy bound gives all three bounds of `Gain` at a smaller radius: if `BodyEnergy ι r A X`,
`0 < s < r` and `‖ι‖ ≤ M`, then `X` satisfies the energy bound, the sup bound and the sup bound
on the first derivatives `D ι` of its three slots (`Gain`) at radius `s` with the common constant
`(1 + embedCost r s M + dCost r s M) * A`. -/
lemma bound_gain (d : BodyEnergy ι r A X) (hs : 0<s) (i : s<r) (k : ‖ι‖ ≤ M) :
    Gain ι s ((1+embedCost r s M+dCost r s M)*A) X := by
  have q := (norm_nonneg _).trans k
  have h := dCost_nn hs i q
  have b := embedCost_nn hs i q
  exact ⟨(d.shrink hs i.le).mono (le_mul_of_one_le_left d.nn (by linarith)),
    (d.embed hs i k).mono (mul_le_mul_of_nonneg_right (by linarith) d.nn),
    (d.der hs i k).mono (mul_le_mul_of_nonneg_right (by linarith) d.nn)⟩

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

/-- The Gevrey radius at which the Newton corrections are summed: half the entry radius,
`limitRadius r K = entryRadius r K / 2 = r * margin K / (2 * K)`. -/
def limitRadius (r K : ℝ) := entryRadius r K / 2
/-- The Gevrey radius at which the `Gain` bounds (energy, sup and derivative) on the total
correction are stated in `Initial.endpoint`: `exitRadius r K = limitRadius r K / 2`. -/
def exitRadius (r K : ℝ) := limitRadius r K / 2

/-- For `r > 0` and `K ≥ 1`, `limitRadius r K > 0`. -/
lemma limitRadius_pos (hr : 0<r) (o : 1≤K) : 0 < limitRadius r K :=
  half_pos (entryRadius_pos hr o)

/-- For `r > 0` and `K ≥ 1`, `limitRadius r K ≤ r`. -/
lemma limitRadius_le (hr : 0<r) (o : 1≤K) : limitRadius r K ≤ r :=
  (half_le_self (entryRadius_pos hr o).le).trans (entryRadius_le hr o)

/-- For `r > 0` and `K ≥ 1`, `exitRadius r K > 0`. -/
lemma exitRadius_pos (hr : 0<r) (o : 1≤K) : 0 < exitRadius r K :=
  half_pos (limitRadius_pos hr o)

/-- For `r > 0` and `K ≥ 1`, `exitRadius r K < limitRadius r K`. -/
lemma exitRadius_lt (hr : 0<r) (o : 1≤K) : exitRadius r K < limitRadius r K :=
  half_lt_self (limitRadius_pos hr o)

/-- For `r > 0` and `K ≥ 1`, `exitRadius r K ≤ r`. -/
lemma exitRadius_le (hr : 0<r) (o : 1≤K) : exitRadius r K ≤ r :=
  (exitRadius_lt hr o).le.trans (limitRadius_le hr o)

/-- The constant in the `Gain` bound of `Initial.endpoint`: with `ρ = limitRadius r K` and
`σ = exitRadius r K`,
`exitCost r K M = (1 + embedCost ρ σ M + dCost ρ σ M) * (2 * budget (entryRadius r K) K M)`.
In `Initial.endpoint` the total correction has `Gain` with constant `exitCost r K M * e`, where
`e` bounds the initial defects. -/
def exitCost (r K M : ℝ) :=
  (1+embedCost (limitRadius r K) (exitRadius r K) M+dCost (limitRadius r K) (exitRadius r K) M)*
    (2*budget (entryRadius r K) K M)

namespace Initial

variable (j : Initial ι Γ ht r K M e θ X U E)
include j

/-- Convergence of the Newton corrections. Under `Initial ι Γ ht r K M e θ X U E`, the
accumulated corrections `(j.levels n).dz` converge to a body `Z` in the energy class at radius
`limitRadius r K`, with rates `2 * charge r K M e * (1/2)^n`, and `Z` satisfies
`BodyEnergy ι (limitRadius r K) (2 * charge r K M e)`, where
`charge r K M e = budget (entryRadius r K) K M * e`. -/
lemma converges :
    ∃ Z, Near ι (limitRadius r K) (fun n : ℕ => 2*charge r K M e*(1/2)^n)
      (fun n => (j.levels n).dz) Z ∧ BodyEnergy ι (limitRadius r K) (2*charge r K M e) Z := by
  have q := entryRadius_pos j.base.rad j.base.one
  have t := limitRadius_pos j.base.rad j.base.one
  obtain ⟨Z,d⟩ := BodyEnergy.complete (Y:=fun n => (j.levels n).dz)
    fun n => (j.levels_step n).energy.shrink t (radius_half q (n+1))
  have b := d 0
  rw [j.levels_zero,sub_zero,pow_zero,mul_one] at b
  exact ⟨Z,⟨half_zero _,d,_,b⟩,b⟩

/-- Material endpoint theorem on the plane. Let `X` be an approximate Lagrangian solution for
the temperature `θ` in the sense of `Initial ι Γ ht r K M e θ X U E`: a trial solution with flux
triple `U` (area defect) and momentum error `E`, both of size `e` in the energy class at radius
`r`, satisfying the coefficient conditions `Base ι r K θ X` (`1 ≤ K`, `T ≤ K`, `1 ≤ K * T`,
multiplier bounds `K/8` at radius `r` for `1 + D X`, `D X_t`, `D X_tt` and `D (X_tt - (0,θ))`, a
pointwise lower bound for `1 + D X` and the pressure cushion), with `X` and `θ` of finite energy
at radius `r`, `‖ι‖ ≤ M`, `charge r K M e ≤ 1/128` and `2 * charge r K M e ≤ margin K`. Then there
is a correction `Z` such that `X + Z` is an exact solution (`Exact ι Γ ht θ (X + Z)`), `Z`
satisfies the energy, sup and derivative bounds `Gain` at radius `exitRadius r K` with constant
`exitCost r K M * e` and the energy bound `2 * charge r K M e` at radius `limitRadius r K`, and
the first slot `Z.1` vanishes at the final time `T` whenever the flux `U.1` does.

The energies of `X` and of `θ` are only assumed finite: no bound on them occurs in the smallness
conditions, and the constants `charge` and `exitCost` depend only on `r`, `K` and `M`. -/
theorem endpoint :
    ∃ Z, Exact ι Γ ht θ (X+Z) ∧ Gain ι (exitRadius r K) (exitCost r K M*e) Z ∧
      BodyEnergy ι (limitRadius r K) (2*charge r K M e) Z ∧
      (Vanishes U.1 (finish ht) → Vanishes Z.1 (finish ht)) := by
  obtain ⟨Z,a,b⟩ := j.converges
  have h := j.base.rad
  have o := j.base.one
  have s := limitRadius_pos h o
  have i := limitRadius_le h o
  obtain ⟨A,u⟩ := j.energy
  obtain ⟨B,v⟩ := j.heat
  have q : Near ι (limitRadius r K) (fun n : ℕ => 2*charge r K M e*(1/2)^n)
      (fun n => X+(j.levels n).dz) (X+Z) := by
    refine ⟨a.decay,?_,_,(u.shrink s i).add b⟩
    intro n
    rw [add_sub_add_left_eq_sub]
    exact a.diff n
  refine ⟨Z,Trial.limit (fun n => (j.levels n).trial) q (v.shrink s i) (rem_zero e) ?_,
    ?_,b,fun d => a.vanishes fun n => ((j.levels n).terminal d).2⟩
  · exact fun n => (j.levels n).errors.shrink s (radius_half (entryRadius_pos h o) n)
  · exact (bound_gain b (exitRadius_pos h o) (exitRadius_lt h o) j.size).mono
      (le_of_eq (by unfold exitCost charge;ring))

end Initial

end
end BoussinesqWholePlane.Fiber
