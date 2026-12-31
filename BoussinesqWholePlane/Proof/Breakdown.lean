/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Embedding
import BoussinesqWholePlane.Proof.Problem

/-!
# Divergence in every spatial Hᵐ with m ≥ 3

This module deduces the Sobolev clause `Breakdown` of the physical blowup statement from the
pointwise clause `Singular`. Write `S_m(f,t)` for `spatialMass m f t`, the sum over `n ≤ m` of
the integrals `∫ ‖Dⁿ f(t,·)(x)‖² dx` over the plane of the squared operator norm of the `n`-th
spatial derivative tensor of `f(t,·)`. For a field `f` that is smooth on the strip `-a < t < T`
with `a > 0` and satisfies `SmoothL2 a T f`, every first spatial directional derivative at the
origin along a direction `e` of sup norm at most `1` obeys `(∂_e f(t,0))² ≤ 16 S_m(f,t)` for
`m ≥ 3` and `0 ≤ t < T`. Hence the divergence of `-∂_y θ(t,0)`, of `(T-t)² (-∂_y θ(t,0))` and of
the velocity gradient at the origin as `t ↑ T` forces the divergence of `S_m(θ,t)`, of
`(T-t)⁴ S_m(θ,t)` and of `S_m(u,t) + S_m(v,t)`.

The pointwise bound is the planar trace estimate `trace_plane` (proved in `Embedding.lean` by
integrating over a unit square) applied to the first derivative `∂_e f(t,·)`: its right side is
`4` times the sum of the squared `L²` norms of `∂_e f`, `∂_x ∂_e f`, `∂_y ∂_e f` and
`∂_y ∂_x ∂_e f`, and these four functions are components of the spatial derivative tensors of
orders `1`, `2`, `2`, `3`, so each term is at most `S_m(f,t)` when `m ≥ 3`. All the norms use
Lebesgue measure.

Conventions: space-time points are `(t,(x,y))`, the plane `ℝ × ℝ` carries the sup norm, and
`ex = (1,0)`, `ey = (0,1)`.

## Main definitions

* `Trace.jet`: an iterated directional derivative of a function on the plane.

## Main results

* `Trace.direction`, `Trace.trace`: the bound `(∂_e f(t,0))² ≤ 16 S_m(f,t)` for `m ≥ 3`.
* `Trace.velocity`: the same bound for the velocity gradient at the origin.
* `Trace.breakdown`: `Singular` implies `Breakdown`.

Companion: Section 18.1, "Divergence of higher Sobolev norms" (inequalities (18.1) and
Corollary 18.1), page 84.
-/

namespace BoussinesqWholePlane.Cauchy
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
open BoussinesqWholePlane.Fiber.Uniqueness
open BoussinesqWholePlane.Fiber (ex ey)

namespace Trace

variable {g : Plane → ℝ} {f u v θ : Field} {a t T : ℝ} {m n : ℕ}
variable {r l : ℕ → ℝ}

/-- The iterated directional derivative of `g : ℝ² → ℝ` at `x` along the `n` vectors
`d 0, …, d (n-1)`: the `n`-th Fréchet derivative tensor `Dⁿg(x)` evaluated on the tuple `d`.
For `n = 0` it is `g x`. No regularity of `g` is assumed in the definition. -/
def jet (g : Plane → ℝ) (d : Fin n → Plane) (x : Plane) :=
  iteratedFDeriv ℝ n g x d

/-- If `g : ℝ² → ℝ` is `C^∞`, then for every tuple of directions `d` the iterated directional
derivative `x ↦ Dⁿg(x)(d)` is differentiable on the whole plane. -/
lemma differentiable (c : ContDiff ℝ ∞ g) (d : Fin n → Plane) :
    Differentiable ℝ (jet g d) := by
  have i := c.differentiable_iteratedFDeriv (m:=n) (by exact_mod_cast ENat.natCast_lt_top n)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Plane) ℝ d).differentiable.comp i

/-- For `C^∞` `g`, prepending a direction `e` to the tuple `d` differentiates once more:
`Dⁿ⁺¹g(x)(e, d) = D(y ↦ Dⁿg(y)(d))(x)(e)`, at every point `x` of the plane. This is
`DifferentiableAt.iteratedFDeriv_succ_apply_left'` specialized to the tuple `Fin.cons e d`. -/
lemma step (c : ContDiff ℝ ∞ g) (d : Fin n → Plane) (e x : Plane) :
    jet g (Fin.cons e d) x = fderiv ℝ (jet g d) x e := by
  have i := c.differentiable_iteratedFDeriv (m:=n) (by exact_mod_cast ENat.natCast_lt_top n)
  simpa only [jet,Fin.cons_zero,Fin.tail_cons] using!
    (i x).iteratedFDeriv_succ_apply_left' (m:=Fin.cons e d)

/-- Let `g : ℝ² → ℝ` be `C^∞` with `‖Dⁿg‖²` (operator norm of the `n`-th derivative tensor)
Lebesgue integrable on the plane, and let every direction `d i` have sup norm at most `1`. Then
`x ↦ Dⁿg(x)(d)` is continuous and square integrable (`Sq`), and
`∫ (Dⁿg(x)(d))² dx ≤ ∫ ‖Dⁿg(x)‖² dx`. -/
lemma sq (c : ContDiff ℝ ∞ g)
    (h : Integrable (fun x => ‖iteratedFDeriv ℝ n g x‖^2) volume)
    {d : Fin n → Plane} (u : ∀ i, ‖d i‖ ≤ 1) :
    Sq (jet g d) ∧ (∫ x, jet g d x ^ 2) ≤ ∫ x, ‖iteratedFDeriv ℝ n g x‖ ^ 2 := by
  have b (x : Plane) : (jet g d x)^2 ≤ ‖iteratedFDeriv ℝ n g x‖ ^ 2 := by
    rw [←sq_abs (jet g d x),←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((iteratedFDeriv ℝ n g x).unit_le_opNorm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr u)) 2
  have j := (differentiable c d).continuous
  have a : Sq (jet g d) := by
    refine ⟨j,int_of_bound h (j.pow 2) (fun x => ?_)⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    exact b x
  exact ⟨a,integral_mono a.int h b⟩

/-- If all entries of the tuple `d` and the vector `e` have norm at most `1`, then so do all
entries of the tuple `(e, d)` obtained by prepending `e`. -/
lemma cons {d : Fin n → Plane} (b : ∀ i, ‖d i‖ ≤ 1) {e : Plane} (h : ‖e‖ ≤ 1) :
    ∀ i, ‖(Fin.cons e d : Fin (n+1) → Plane) i‖ ≤ 1 := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using h
  | succ j => simpa only [Fin.cons_succ] using b j

/-- For `n ≤ m`, the squared `L²` integral `∫ ‖Dⁿ f(t,·)(x)‖² dx` of the `n`-th spatial
derivative tensor is at most `spatialMass m f t`, being one of the nonnegative summands of that
sum. No regularity or integrability of `f` is assumed. -/
lemma integral_le (f : Field) (t : ℝ) (h : n ≤ m) :
    (∫ x : Plane, ‖iteratedFDeriv ℝ n (slice f t) x‖^2) ≤ spatialMass m f t := by
  apply Finset.single_le_sum (f:=fun k => ∫ x : Plane, ‖iteratedFDeriv ℝ k (slice f t) x‖^2)
  · exact fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)

/-- `spatialMass m f t ≥ 0` for every field `f`, order `m` and time `t`. -/
lemma nonneg (f : Field) (m : ℕ) (t : ℝ) : 0 ≤ spatialMass m f t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- Pointwise bound by the spatial Sobolev mass. Suppose the time slice `f(t,·)` is `C^∞` on the
plane and `‖Dⁿ f(t,·)‖²` is integrable for every `n`. Then for `m ≥ 3` and every direction `e`
of sup norm at most `1`, `(D f(t,·)(0)(e))² ≤ 16 · spatialMass m f t`. The proof applies the
planar trace estimate `trace_plane` to `∂_e f`, `∂_x ∂_e f`, `∂_y ∂_e f` and `∂_y ∂_x ∂_e f`,
which are components of the derivative tensors of orders `1`, `2`, `2`, `3`. -/
lemma direction (c : ContDiff ℝ ∞ (slice f t))
    (h : ∀ n : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ n (slice f t) x‖^2) volume)
    (k : 3 ≤ m) {e : Plane} (he : ‖e‖ ≤ 1) :
    (fderiv ℝ (slice f t) 0 e)^2 ≤ 16 * spatialMass m f t := by
  have hx : ‖ex‖ ≤ 1 := by simp [ex,Prod.norm_def]
  have hy : ‖ey‖ ≤ 1 := by simp [ey,Prod.norm_def]
  let d : Fin 1 → Plane := fun _ => e
  have hd : ∀ i, ‖d i‖ ≤ 1 := fun _ => he
  obtain ⟨a,i⟩ := sq c (h 1) hd
  obtain ⟨b,j⟩ := sq c (h 2) (cons hd hx)
  obtain ⟨p,o⟩ := sq c (h 2) (cons hd hy)
  obtain ⟨q,z⟩ := sq c (h 3) (cons (cons hd hx) hy)
  have w := trace_plane a b p q
    (fun x y => by rw [step c]; exact section_x (differentiable c d) x y)
    (fun x y => by rw [step c]; exact section_y (differentiable c d) x y)
    (fun x y => by rw [step c]; exact section_y (differentiable c _) x y) 0 0
  have eq : jet (slice f t) d (0,0) = fderiv ℝ (slice f t) 0 e := iteratedFDeriv_one_apply _
  rw [eq] at w
  linarith only [w,i.trans (integral_le f t (by omega : 1 ≤ m)),
    j.trans (integral_le f t (by omega : 2 ≤ m)),
    o.trans (integral_le f t (by omega : 2 ≤ m)),z.trans (integral_le f t k)]

/-- If `SmoothL2 a T f` holds with `a > 0`, then for every `t ∈ [0,T)` and every order `n` the
squared norm `‖Dⁿ f(t,·)‖²` of the `n`-th spatial derivative tensor is Lebesgue integrable on the
plane; it agrees almost everywhere with the squared norm of an `L²` representative. -/
lemma all_integrable (h : SmoothL2 a T f) (ha : 0 < a) (i : t ∈ Ico 0 T) (n : ℕ) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n (slice f t) x‖^2) volume := by
  obtain ⟨F,_,q⟩ := (h.2.2 n).2
  have w : t ∈ Ioo (-a) T := ⟨(neg_lt_zero.mpr ha).trans_le i.1,i.2⟩
  have hF : Integrable (fun x => ‖F t x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  apply hF.congr
  filter_upwards [q t w] with x p
  rw [p]
  rfl

/-- Let `f` be `C^∞` on the strip `-a < t < T` with `a > 0` and satisfy `SmoothL2 a T f`. Then
for `t ∈ [0,T)`, `m ≥ 3` and every spatial direction `e` of sup norm at most `1`, the space-time
derivative of `f` at `(t,0)` in the direction `(0,e)` satisfies
`(Df(t,0)(0,e))² ≤ 16 · spatialMass m f t`. This is `direction` restated with the space-time
derivative. -/
lemma trace (c : ContDiffOn ℝ ∞ f (Limit.slab a T)) (h : SmoothL2 a T f)
    (ha : 0 < a) (i : t ∈ Ico 0 T) (k : 3 ≤ m) {e : Plane} (he : ‖e‖ ≤ 1) :
    (fderiv ℝ f (t,0) (0,e))^2 ≤ 16 * spatialMass m f t := by
  have d (x : Plane) : ContDiffAt ℝ ∞ f (t,x) :=
    c.contDiffAt ((Limit.slab_open _ _).mem_nhds
      (show (t,x) ∈ Limit.slab a T from ⟨(neg_lt_zero.mpr ha).trans_le i.1,i.2⟩))
  have r : ContDiff ℝ ∞ (slice f t) := contDiff_iff_contDiffAt.mpr fun x =>
    (d x).comp (f:=fun x => (t,x)) x (contDiffAt_const.prodMk contDiffAt_id)
  have z : HasFDerivAt (slice f t) (spaceD f (t,0)) 0 :=
    ((d 0).differentiableAt (by simp)).hasFDerivAt.comp (0:Plane)
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have g := direction (f:=f) (t:=t) r (all_integrable h ha i) k he
  rw [z.fderiv] at g
  exact g

/-- For real `x`, `y`, `K`: if `x² ≤ K` and `y² ≤ K` then the sup norm of the pair satisfies
`‖(x,y)‖² ≤ K`. -/
lemma vector_bound {x y K : ℝ} (h : x^2 ≤ K) (i : y^2 ≤ K) : ‖(x,y)‖^2 ≤ K := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases max_choice |x| |y| with c|c
  · rwa [c,sq_abs]
  rwa [c,sq_abs]

/-- Let `u`, `v` be `C^∞` on the strip `-a < t < T` with `a > 0` and satisfy `SmoothL2 a T`.
Then for `t ∈ [0,T)` and `m ≥ 3`, the velocity gradient at the origin (`gradientNorm u v t`, the
largest absolute value of the four first spatial partials of `u`, `v` at `(t,0)`) satisfies
`(gradientNorm u v t)² ≤ 16 (spatialMass m u t + spatialMass m v t)`. -/
lemma velocity (cu : ContDiffOn ℝ ∞ u (Limit.slab a T)) (hu : SmoothL2 a T u)
    (cv : ContDiffOn ℝ ∞ v (Limit.slab a T)) (hv : SmoothL2 a T v)
    (ha : 0 < a) (i : t ∈ Ico 0 T) (k : 3 ≤ m) :
    (gradientNorm u v t)^2 ≤ 16*(spatialMass m u t + spatialMass m v t) := by
  have a1 : ‖ex‖ ≤ 1 := by simp [ex,Prod.norm_def]
  have a2 : ‖ey‖ ≤ 1 := by simp [ey,Prod.norm_def]
  have l : ‖(dx u (t,0),dy u (t,0))‖^2 ≤ 16 * spatialMass m u t :=
    vector_bound (trace cu hu ha i k a1) (trace cu hu ha i k a2)
  have r : ‖(dx v (t,0),dy v (t,0))‖^2 ≤ 16 * spatialMass m v t :=
    vector_bound (trace cv hv ha i k a1) (trace cv hv ha i k a2)
  rw [gradientNorm,Prod.norm_def]
  rcases max_choice ‖(dx u (t,0),dy u (t,0))‖ ‖(dx v (t,0),dy v (t,0))‖ with c|c
  · rw [c]
    linarith only [l,nonneg v m t]
  rw [c]
  linarith only [r,nonneg u m t]

/-- Let `T > 0` and `w, y : ℝ → ℝ` with `w(t)² ≤ 16 y(t)` for all `t ∈ [0,T)`. If `w(t) → +∞`
as `t ↑ T`, then `y(t) → +∞` as `t ↑ T`. -/
lemma grow {w y : ℝ → ℝ} (ht : 0 < T) (h : Tendsto w (𝓝[<] T) atTop)
    (b : ∀ t ∈ Ico 0 T, w t ^ 2 ≤ 16*y t) : Tendsto y (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun z => ?_
  filter_upwards [Ioo_mem_nhdsLT ht,h.eventually (eventually_ge_atTop (16*z+1))] with t i k
  linarith only [b t ⟨i.1.le,i.2⟩,k,sq_nonneg (w t-1/2)]

/-- Divergence of every spatial `Hᵐ` norm with `m ≥ 3`. Let `a > 0`, `T > 0`, and let each of
`u`, `v`, `θ` be `C^∞` on the strip `-a < t < T` and satisfy `SmoothL2 a T`. If
`Singular T u v θ r l` holds for some sequences `r`, `l`, then `Breakdown T u v θ` holds: for
`t ∈ [0,T)` all spatial derivative tensors of `u`, `v`, `θ` are square integrable, and for every
`m ≥ 3`, as `t ↑ T`, `spatialMass m θ t → +∞`, `(T-t)⁴ · spatialMass m θ t → +∞` and
`spatialMass m u t + spatialMass m v t → +∞`. Only the first three clauses of `Singular` are used
(divergence of `-∂_y θ(t,0)`, of `(T-t)² (-∂_y θ(t,0))` and of `gradientNorm u v t`). This is
Corollary 18.1 of the companion; it is applied in `Solution.lean` to the constructed solution. -/
theorem breakdown (ha : 0 < a) (ht : 0 < T)
    (c : ∀ f ∈ ({u,v,θ} : Set Field), ContDiffOn ℝ ∞ f (Limit.slab a T))
    (b : ∀ f ∈ ({u,v,θ} : Set Field), SmoothL2 a T f)
    (h : Singular T u v θ r l) : Breakdown T u v θ := by
  refine ⟨fun _ j _ i => all_integrable (b _ j) ha i,fun m k => ?_⟩
  have y (t : ℝ) (i : t ∈ Ico 0 T) : (-dy θ (t,0))^2 ≤ 16 * spatialMass m θ t := by
    rw [neg_sq]
    exact trace (c θ (by simp)) (b θ (by simp)) ha i k (e:=ey) (by simp [ey,Prod.norm_def])
  refine ⟨grow ht h.1 y,grow ht h.2.1 ?_,grow ht h.2.2.1 ?_⟩
  · intro t i
    have z := mul_le_mul_of_nonneg_left (y t i) (show 0 ≤ (T-t)^4 by positivity)
    calc
      _ = (T-t)^4 * (-dy θ (t,0))^2 := by ring
      _ ≤ _ := z.trans_eq (by ring)
  intro t i
  exact velocity (c u (by simp)) (b u (by simp)) (c v (by simp)) (b v (by simp)) ha i k

end Trace
end
end BoussinesqWholePlane.Cauchy
