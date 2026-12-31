/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Dual

/-! # Scalar and vector L² spaces for the projection argument

This module sets up the Hilbert-space framework in which the rotated-gradient component of a
planar vector field is estimated. Scalar fields live in `L²(ℝ²)` with Lebesgue measure, vector
fields in the `ℓ²` product of two copies of it, and `streams` is the subspace of rotated
gradients `(∂_y u, -∂_x u)` of functions `u` with continuous partial derivatives (such fields
are formally divergence free). The orthogonal projection onto the closure of `streams` is
defined as `project` in `Proof/Projection.lean`; there the abstract lemma `projection_bound`
of this module converts a duality estimate against rotated gradients into a bound on that
projection. (The library's solenoidal subspace `free` of `Proof/Leray.lean` is defined
separately, as the orthogonal complement of the gradients in the same space `VectorL2`; no
comparison with the closure of `streams` is made in this module.)

## Main definitions

* `ScalarL2`: the real Hilbert space `L²(ℝ × ℝ)` for Lebesgue measure.
* `VectorL2`: pairs of `ScalarL2` elements with the Hilbert (`ℓ²`) product norm.
* `streams`: the subspace of `VectorL2` of fields `(∂_y u, -∂_x u)` with `u`, `∂_x u`, `∂_y u`
  continuous on the plane.

## Main results

* `scalar_components`: the squared `L²` norm of a class is the integral of the square of any
  representative.
* `projection_bound`: if `⟪x, y⟫² ≤ C ‖y‖²` on a subspace `K`, then the orthogonal projection
  of `x` onto the closure of `K` is zero or has squared norm at most `C`.
-/

namespace BoussinesqWholePlane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

/-- The real Hilbert space `L²(ℝ × ℝ)` of (almost-everywhere classes of) square-integrable
scalar functions on the plane, with respect to Lebesgue measure. -/
abbrev ScalarL2 := Lp ℝ 2 (volume : Measure (ℝ × ℝ))
/-- The Hilbert space of square-integrable planar vector fields: pairs of `ScalarL2` components
with the `ℓ²` product structure, so that `‖y‖² = ‖y.fst‖² + ‖y.snd‖²` and
`⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫`. -/
abbrev VectorL2 := WithLp 2 (ScalarL2 × ScalarL2)

/-- The linear subspace of `VectorL2` of rotated gradients of stream functions: `y` belongs to
it iff there are continuous `u v w : ℝ × ℝ → ℝ` with `v = ∂_x u` and `w = ∂_y u` everywhere
(`Gradient u v w`) such that almost everywhere `y.fst = w` and `y.snd = -v`, i.e.
`y = (∂_y u, -∂_x u)`. No decay is imposed on `u` beyond the square integrability of its
gradient implied by `y ∈ VectorL2`. Its topological closure is the range of the projection
`project` of `Proof/Projection.lean`. -/
def streams : Submodule ℝ VectorL2 where
  carrier := {y | ∃ u v w, Gradient u v w ∧
    ⇑y.fst =ᵐ[volume] w ∧ ⇑y.snd =ᵐ[volume] fun z => -v z}
  zero_mem' := by
    refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,⟨continuous_const,continuous_const,continuous_const,
      fun x _ => hasDerivAt_const x 0,fun _ y => hasDerivAt_const y 0⟩,
      Lp.coeFn_zero ℝ 2 volume,?_⟩
    simp only [neg_zero]
    exact Lp.coeFn_zero ℝ 2 volume
  add_mem' := by
    rintro x y ⟨u,v,w,g,a,b⟩ ⟨p,q,r,k,c,d⟩
    refine ⟨u+p,v+q,w+r,⟨g.base.add k.base,g.first.add k.first,g.second.add k.second,
      fun i j => (g.dx i j).add (k.dx i j),fun i j => (g.dy i j).add (k.dy i j)⟩,?_,?_⟩
    · exact (Lp.coeFn_add x.fst y.fst).trans (a.add c)
    · apply (Lp.coeFn_add x.snd y.snd).trans
      filter_upwards [b,d] with z hz hz'
      simp only [Pi.add_apply,hz,hz']; ring
  smul_mem' := by
    rintro a x ⟨u,v,w,g,b,c⟩
    refine ⟨a • u,a • v,a • w,⟨continuous_const.smul g.base,continuous_const.smul g.first,
      continuous_const.smul g.second,fun i j => (g.dx i j).const_mul a,
      fun i j => (g.dy i j).const_mul a⟩,?_,?_⟩
    · apply (Lp.coeFn_smul a x.fst).trans
      filter_upwards [b] with z hz
      simp only [Pi.smul_apply,hz]
    · apply (Lp.coeFn_smul a x.snd).trans
      filter_upwards [c] with z hz
      simp only [Pi.smul_apply,hz,smul_neg]

/-- If `u : ℝ × ℝ → ℝ` agrees almost everywhere (for Lebesgue measure) with the `L²` class `x`,
then `u²` is integrable over the plane and `‖x‖² = ∫ u²`. -/
theorem scalar_components {x : ScalarL2} {u : ℝ × ℝ → ℝ} (h : ⇑x =ᵐ[volume] u) :
    Integrable (fun z => u z^2) ∧ ‖x‖ ^ 2 = ∫ z, u z^2 := by
  have h' : (fun z => ⟪x z,x z⟫) =ᵐ[volume] (fun z => u z^2) := by
    filter_upwards [h] with z hz
    simp only [Real.inner_apply,hz,pow_two]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) x x).congr h',
    by rw [← real_inner_self_eq_norm_sq,L2.inner_def,integral_congr_ae h']⟩

/-- Duality bound for an orthogonal projection: let `K` be a subspace of a real Hilbert space
`H`, `x ∈ H` and `C` a real number with `⟪x, y⟫² ≤ C ‖y‖²` for every `y ∈ K`. Then the orthogonal
projection `P x` of `x` onto the closure of `K` either vanishes or satisfies `‖P x‖² ≤ C`. (The
alternative is needed because no sign is assumed on `C`.) It is applied with `K = streams` in
`compact_curl_projection`. -/
theorem projection_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Submodule ℝ H) (x : H) (C : ℝ)
    (h : ∀ y ∈ K, ⟪x,y⟫^2 ≤ C * ‖y‖^2) :
    K.topologicalClosure.starProjection x = 0 ∨
    ‖K.topologicalClosure.starProjection x‖^2 ≤ C := by
  let L := K.topologicalClosure
  let y := L.starProjection x
  have hy : y ∈ L := (L.orthogonalProjectionOnto x).property
  have hs : IsClosed {z : H | ⟪x,z⟫^2 ≤ C*‖z‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have he : ⟪x,y⟫^2 ≤ C*‖y‖^2 := closure_minimal
    (s := (K : Set H)) (fun z hz => h z hz) hs hy
  have h' : ⟪x,y⟫ = ‖y‖^2 := by
    have k := L.inner_starProjection_left_eq_right x y
    rw [Submodule.starProjection_eq_self_iff.mpr hy] at k
    exact k.symm.trans (real_inner_self_eq_norm_sq _)
  rw [h'] at he
  by_cases z : y = 0
  · exact .inl z
  · exact .inr (le_of_mul_le_mul_right (by rw [← pow_two]; exact he) (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr z)))

end
end BoussinesqWholePlane
