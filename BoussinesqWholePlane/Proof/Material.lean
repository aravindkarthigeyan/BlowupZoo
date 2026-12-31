/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Projection

/-! # A bound for the curl error in material coordinates

This module transfers the compact-curl projection estimate of `Proof/Projection.lean` to a frame
changed by a bounded invertible operator `M` of `VectorL2 = L²(ℝ²; ℝ²)`. Instead of the orthogonal
projection of a field `F` onto the closure of the space `streams` of rotated gradients
`(∂_y u, -∂_x u)`, one solves the weighted variational problem `⟪M y, M z⟫ = ⟪F, z⟫` for all `z` in
that closure, with the solution `y` in the same closure. The solution costs only the factor
`‖M⁻¹‖` over the size of the ordinary projection of `F`, which is in turn bounded by the `L²` norm
of the scalar curl of `F` on the box `Q = [-1,1]²`.

As in `Proof/Projection.lean`, `σ` is Lebesgue measure restricted to `[-1,1]`, so `σ.prod σ` is
Lebesgue measure restricted to `Q`.

## Main results

* `projected_frame`: in a real Hilbert space `H` with a closed subspace `K` and a continuous linear
  automorphism `M`, every `f` has a `y ∈ K` with `⟪M y, M z⟫ = ⟪f, z⟫` for all `z ∈ K` and
  `‖M y‖ ≤ ‖M⁻¹‖ ‖P_K f‖`.
* `material_curl_bound`: for `F` represented by a field `(p, q)` satisfying `CurlData p q a b`,
  the solution `y` in the closure of `streams` satisfies `‖M y‖² ≤ ‖M⁻¹‖² · 8 ∫_Q (a - b)²`.
-/

namespace BoussinesqWholePlane
open MeasureTheory Set Filter ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section

/-- Weighted projection after a bounded invertible change of frame. Let `H` be a real Hilbert
space, `K` a closed subspace (admitting an orthogonal projection `P_K`), `M` a continuous linear
automorphism of `H` with continuous inverse, and `f ∈ H`. Then there is `y ∈ K` solving the
variational problem `⟪M y, M z⟫ = ⟪f, z⟫` for every `z ∈ K`, with `‖M y‖ ≤ ‖M⁻¹‖ ‖P_K f‖`, where
`‖M⁻¹‖` is the operator norm. Only the size of the ordinary projection of `f` onto `K` enters the
bound. (`M y` is the orthogonal projection of `(M⁻¹)* P_K f` onto the closed subspace `M K`.) -/
theorem projected_frame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : Submodule ℝ H) [K.HasOrthogonalProjection] (hk : IsClosed (K : Set H))
    (M : H ≃L[ℝ] H) (f : H) :
    ∃ y ∈ K, (∀ z ∈ K, ⟪M y,M z⟫ = ⟪f,z⟫) ∧
       ‖M y‖ ≤ ‖M.symm.toContinuousLinearMap‖ * ‖K.starProjection f‖ := by
  let J := K.map M.toLinearEquiv.toLinearMap
  have hc : IsClosed (J : Set H) := by
    unfold J
    rw [Submodule.map_equiv_eq_comap_symm M.toLinearEquiv K]
    exact hk.preimage M.symm.continuous
  let _ : CompleteSpace J := @IsClosed.completeSpace_coe _ _ _ _ hc
  let w := adjoint M.symm.toContinuousLinearMap (K.starProjection f)
  have m : J.starProjection w ∈ J := (J.orthogonalProjectionOnto w).property
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp m
  change M y = J.starProjection w at he
  refine ⟨y,hy,?_,?_⟩
  · intro z hz
    have jz : M z ∈ J := Submodule.mem_map.mpr ⟨z,hz,rfl⟩
    rw [he,J.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr jz]
    unfold w
    rw [adjoint_inner_left]
    change ⟪K.starProjection f,M.symm (M z)⟫ = _
    rw [M.symm_apply_apply,K.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hz]
  · rw [he]
    apply (J.norm_starProjection_apply_le _).trans
    apply ((adjoint M.symm.toContinuousLinearMap).le_opNorm _).trans
    rw [adjoint.norm_map]

/-- Material version of the compact-curl estimate `compact_curl_projection`. Assume
`h : CurlData p q a b`, i.e. `(p, q)` is a continuous vector field on the plane vanishing outside
the box `Q = [-1,1]²` (with `p = 0` on `y = ±1` and `q = 0` on `x = ±1`) and having continuous
cross derivatives `a = ∂_x q`, `b = ∂_y p`; let `F : VectorL2` have components almost everywhere
equal to `p` and `q`, and let `M` be a continuous linear automorphism of `VectorL2` with
continuous inverse. Then there is `y` in the closure of `streams` (rotated gradients
`(∂_y u, -∂_x u)`) such that `⟪M y, M z⟫ = ⟪F, z⟫` for every `z` in that closure and
`‖M y‖² ≤ ‖M⁻¹‖² · 8 ∫_Q (a - b)²`, the integral of the squared scalar curl over `Q`.
Think of `M` as multiplication by the deformation matrix and `F` as the pulled-back covector. -/
theorem material_curl_bound {p q a b : ℝ × ℝ → ℝ} (h : CurlData p q a b)
    (M : VectorL2 ≃L[ℝ] VectorL2) (F : VectorL2)
    (hp : ⇑F.fst =ᵐ[volume] p) (hq : ⇑F.snd =ᵐ[volume] q) :
    ∃ y ∈ streams.topologicalClosure,
      (∀ z ∈ streams.topologicalClosure, ⟪M y,M z⟫ = ⟪F,z⟫) ∧
      ‖M y‖^2 ≤ ‖M.symm.toContinuousLinearMap‖^2 * (8 * ∫ z, (a z-b z)^2 ∂σ.prod σ) := by
  obtain ⟨y,hy,e,k⟩ := projected_frame streams.topologicalClosure
    streams.isClosed_topologicalClosure M F
  refine ⟨y,hy,e,(pow_le_pow_left₀ (norm_nonneg _) k 2).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (compact_curl_projection h F hp hq) (sq_nonneg _)

end
end BoussinesqWholePlane
