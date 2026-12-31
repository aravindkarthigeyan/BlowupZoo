/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.VectorEquations

/-!
# Integrability at every spatial order and the obstruction to extension

The blowup solution is constructed in the coordinate model: fields are functions of
`(t,(x,y)) ∈ ℝ × Plane`, where `Plane = ℝ × ℝ` carries the sup norm. The final statement
`euclidean_blowup` (module `VectorMain`) is phrased instead on the Euclidean plane
`E = EuclideanSpace ℝ (Fin 2)`, with fields written as functions of `(x,t)`. This module
transfers the qualitative regularity properties of a time slice through the linear
identification `coords : E ≃L[ℝ] Plane`: square integrability of the spatial derivatives of every
order, compact support of the temperature, and the impossibility of a `C¹` extension of the
temperature at the blowup point.

## Main definitions

* `VectorForm.AllOrders`: for every `n`, the squared norm of the `n`-th iterated Fréchet
  derivative of a map on `E` is Lebesgue integrable.

## Main results

* `VectorForm.read_orders`: `AllOrders` for `g ∘ coords` when `g : Plane → ℝ` is smooth with
  square-integrable derivatives of every order on `Plane`.
* `VectorForm.vel_orders`: `AllOrders` for an `E`-valued map built from two smooth scalar
  components that are each `AllOrders`.
* `VectorForm.on_slice`: time slices of a field smooth on an open space-time strip are smooth.
* `VectorForm.confined`: compact support of a temperature slice read on `E`.
* `VectorForm.obstruction`: `Cauchy.Nonextension` restated for functions of `(x,t) ∈ E × ℝ`.

Companion: the subsection "The vector formulation on the Euclidean plane" (p. 85 of the proof
companion).
-/

namespace BoussinesqWholePlane
noncomputable section
open MeasureTheory Set Filter Topology
open scoped _root_.Gradient ContDiff RealInnerProductSpace

namespace VectorForm

open BoussinesqWholePlane.Cauchy

variable {f u v θ p : Cauchy.Field} {t a T : ℝ} {x : E}

/-- `AllOrders g` says that, for a map `g : E → X` from the Euclidean plane to a real normed
space, the function `x ↦ ‖Dⁿ g(x)‖²` is integrable for Lebesgue measure on `E` for every `n : ℕ`,
where `Dⁿ g` is the `n`-th iterated Fréchet derivative with its operator norm as a multilinear
map. No differentiability of `g` is assumed in the definition. -/
def AllOrders {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : E → X) : Prop :=
  ∀ n : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ n g x‖^2) volume

/-- The order-zero case of `AllOrders`: if `g : E → X` satisfies `AllOrders g`, then `x ↦ ‖g x‖²`
is integrable for Lebesgue measure on `E`. -/
lemma AllOrders.zeroth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : E → X}
    (h : AllOrders g) : Integrable (fun x => ‖g x‖^2) volume := by
  simpa only [norm_iteratedFDeriv_zero] using h 0

/-- Transfer of square integrability of all derivatives from `Plane = ℝ × ℝ` (sup norm) to the
Euclidean plane `E`: if `g : Plane → ℝ` is `C^∞` and `x ↦ ‖Dⁿ g(x)‖²` is Lebesgue integrable on
`Plane` for every `n`, then `g ∘ coords : E → ℝ` satisfies `AllOrders`. The proof uses that
`coords` preserves Lebesgue measure and the bound
`‖Dⁿ(g ∘ coords)(x)‖ ≤ ‖Dⁿ g(coords x)‖ ‖coords‖ⁿ`. -/
lemma read_orders {g : Plane → ℝ} (c : ContDiff ℝ ∞ g)
    (h : ∀ n : ℕ, Integrable (fun x => ‖iteratedFDeriv ℝ n g x‖^2) volume) :
    AllOrders (g ∘ coords) := by
  intro n
  let L := coords.toContinuousLinearMap
  have v : ContDiff ℝ ∞ (g ∘ L) := c.comp L.contDiff
  have b := coords_vol.integrable_comp_of_integrable (h n)
  change Integrable (fun x => ‖iteratedFDeriv ℝ n (g ∘ L) x‖^2) volume
  have hc : Continuous (iteratedFDeriv ℝ n (g ∘ L)) :=
    v.continuous_iteratedFDeriv (by simp)
  apply (b.mul_const ((∏ _i : Fin n, ‖L‖)^2)).mono' (hc.norm.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖‖iteratedFDeriv ℝ n (g ∘ L) x‖^2‖ ≤
    ‖iteratedFDeriv ℝ n g (L x)‖^2 * (∏ _i : Fin n, ‖L‖)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow,
    L.iteratedFDeriv_comp_right c x (by simp)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) 2

/-- Square integrability of all derivatives of a vector field from that of its two components:
if `g, h : E → ℝ` are `C^∞` and both satisfy `AllOrders`, then the `E`-valued map
`x ↦ coords.symm (g x, h x)`, whose coordinates are `g` and `h`, satisfies `AllOrders`. The proof
uses `‖Dⁿ(coords.symm ∘ (g,h))(x)‖² ≤ ‖coords.symm‖² (‖Dⁿ g(x)‖² + ‖Dⁿ h(x)‖²)`. -/
lemma vel_orders {g h : E → ℝ} (c : ContDiff ℝ ∞ g) (d : ContDiff ℝ ∞ h)
    (i : AllOrders g) (j : AllOrders h) :
    AllOrders (coords.symm ∘ (fun x => (g x,h x))) := by
  intro n
  let L := coords.symm.toContinuousLinearMap
  let k (x : E) := (g x,h x)
  have w : ContDiff ℝ ∞ (coords.symm ∘ k) := coords.symm.contDiff.comp (c.prodMk d)
  have hc : Continuous (iteratedFDeriv ℝ n (coords.symm ∘ k)) :=
    w.continuous_iteratedFDeriv (by simp)
  apply (((i n).add (j n)).const_mul (‖L‖^2)).mono' (hc.norm.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖‖iteratedFDeriv ℝ n (coords.symm ∘ k) x‖^2‖ ≤
    ‖L‖^2 * (‖iteratedFDeriv ℝ n g x‖^2 + ‖iteratedFDeriv ℝ n h x‖^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),coords.symm.iteratedFDeriv_comp_left]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ n k x)) 2).trans
  unfold k
  rw [mul_pow,iteratedFDeriv_prodMk c.contDiffAt d.contDiffAt (by simp),
    ContinuousMultilinearMap.opNorm_prod]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases max_choice ‖iteratedFDeriv ℝ n g x‖ ‖iteratedFDeriv ℝ n h x‖ with e|e
  · rw [e]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [e]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Time slices of a smooth field are smooth: if `f : ℝ × Plane → ℝ` is `C^∞` on the open strip
`Limit.slab a T = {(t,x) | -a < t < T}` and `t ∈ (-a, T)`, then `x ↦ f (t,x)` is `C^∞` on the
whole of `Plane`. -/
lemma on_slice (c : ContDiffOn ℝ ∞ f (Limit.slab a T)) (i : t ∈ Ioo (-a) T) :
    ContDiff ℝ ∞ (fun x : Plane => f (t,x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (c.contDiffAt ((Limit.slab_open _ _).mem_nhds
      (show (t,x) ∈ Limit.slab a T from i))).comp (f:=fun x => (t,x)) x
        (contDiffAt_const.prodMk contDiffAt_id)

/-- Compact support of a time slice on the Euclidean plane: if, at the time `t`, the field `θ`
vanishes at every `x : Plane` with sup norm `‖x‖ > R`, then `x ↦ read θ x t = θ (t, coords x)` has
compact support in `E`. No sign condition on `R` and no regularity of `θ` is assumed. -/
lemma confined {R : ℝ} (h : ∀ x : Plane, R < ‖x‖ → θ (t,x) = 0) :
    HasCompactSupport (fun x => read θ x t) := by
  have s : HasCompactSupport (fun x : Plane => θ (t,x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) R)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun i => hx (h x i))
  exact s.comp_homeomorph coords.toHomeomorph

/-- The obstruction to extension in Euclidean variables `(x,t) ∈ E × ℝ`: assume
`Cauchy.Nonextension T θ`, i.e. no function that is `C¹` at `(T,0) ∈ ℝ × Plane` agrees with `θ` at
the points of some neighbourhood of `(T,0)` whose time lies in `(0,T)`. Then no `g : E × ℝ → ℝ`
that agrees with `(x,t) ↦ read θ x t = θ (t, coords x)` at the points of some neighbourhood of
`(0,T)` whose time lies in `(0,T)` is `C¹` at `(0,T)`. This gives the last clause of
`euclidean_blowup`. -/
lemma obstruction (h : Nonextension T θ) (g : E × ℝ → ℝ)
    (e : ∀ᶠ z in 𝓝 ((0:E),T), z.2 ∈ Ioo 0 T → g z = read θ z.1 z.2) :
    ¬ContDiffAt ℝ 1 g (0,T) := by
  let φ (z : ℝ × Plane) := (coords.symm z.2,z.1)
  have c : ContDiff ℝ 1 φ :=
    (coords.symm.contDiff.comp contDiff_snd).prodMk contDiff_fst
  have z : φ (T,0) = (0,T) := by simp [φ]
  have w : Tendsto φ (𝓝 (T,0)) (𝓝 (0,T)) := z ▸ c.continuous.continuousAt.tendsto
  intro k
  apply h (g ∘ φ)
  · filter_upwards [w.eventually e] with y i j
    simpa only [Function.comp_apply,φ,read,coords.apply_symm_apply] using i j
  rw [←z] at k
  exact k.comp _ c.contDiffAt

end VectorForm

end
end BoussinesqWholePlane
