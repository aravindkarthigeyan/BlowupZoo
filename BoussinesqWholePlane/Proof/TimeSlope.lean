/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Time

/-! # Interpolation of the first derivative on a compact time interval

For a twice differentiable curve `v : ℝ → V` in a real normed space, this module bounds the first
derivative on `[0, T]` by the sup norm of `v` and of its second derivative: if `‖v‖ ≤ M` and
`‖v''‖ ≤ A` on `[0, T]` and `0 < 2h ≤ T`, then `h ‖v'(x)‖ ≤ 2M + h² A` at every `x ∈ [0, T]`,
including the two endpoints (the increment of length `h` is taken forwards or backwards, whichever
stays inside the interval). This is the interpolation step in the a priori estimates for the
Jacobi operator along trajectories (companion, Jacobi section,
"Coercivity and surjectivity", p. 18), where it turns bounds on `v` and `v''` into bounds on `v'`.

## Main results

* `BoussinesqWholePlane.Endpoint.slope`: the inequality `h ‖v'(x)‖ ≤ 2M + h² A` on `[0, T]`.
-/
namespace BoussinesqWholePlane.Endpoint
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {v w f : ℝ → V} {T M A h : ℝ}

/-- Landau-type interpolation inequality on `[0, T]`, valid up to the endpoints. Let `V` be a real
normed space and `v, w, f : ℝ → V` with `v' = w` and `w' = f` at every point of `[0, T]`
(two-sided derivatives), `‖v t‖ ≤ M` and `‖f t‖ ≤ A` for all `t ∈ [0, T]`. If `0 < h` and
`2h ≤ T`, then `h ‖w x‖ ≤ 2M + h² A` for every `x ∈ [0, T]`. The proof compares `v` with its
tangent line at `x` on the segment from `x` to `x + h` or `x - h`, one of which lies in `[0, T]`.
Used in `Proof/JacobiEstimate.lean` and `Proof/JacobiStrong.lean` to bound the first time
derivative of a curve in the a priori estimates for the Jacobi operator. -/
theorem slope (dv : ∀ t ∈ Icc 0 T, HasDerivAt v (w t) t)
    (dw : ∀ t ∈ Icc 0 T, HasDerivAt w (f t) t)
    (bv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M) (bf : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ A)
    (ph : 0 < h) (ht : 2*h ≤ T) (x : ℝ) (hx : x ∈ Icc 0 T) :
    h * ‖w x‖ ≤ 2*M + h^2*A := by
  obtain ⟨y,hy,d⟩ : ∃ y ∈ Icc 0 T, ‖y-x‖ = h := by
    rw [mem_Icc] at hx
    by_cases y : x+h ≤ T
    · exact ⟨x+h,⟨by linarith,y⟩,by rw [add_sub_cancel_left,Real.norm_of_nonneg ph.le]⟩
    · exact ⟨x-h,⟨by linarith,by linarith⟩,
        by rw [sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_of_nonneg ph.le]⟩
  have a := (norm_nonneg _).trans (bf x hx)
  let p := fun t : ℝ => v t - (t-x) • w x
  have dp (t) (m : t ∈ uIcc x y) :
      HasDerivWithinAt p (w t-w x) (uIcc x y) t := by
    have h1 := ((hasDerivAt_id' t).sub_const x).smul_const (w x)
    rw [one_smul] at h1
    exact
      ((dv t (uIcc_subset_Icc hx hy m)).sub h1).hasDerivWithinAt (s:=uIcc x y)
  have b (t) (m : t ∈ uIcc x y) : ‖w t-w x‖ ≤ A*h := by
    have l := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t h => (dw t h).hasDerivWithinAt) bf (convex_Icc (0:ℝ) T)
      hx (uIcc_subset_Icc hx hy m)
    apply l.trans
    apply mul_le_mul_of_nonneg_left _ a
    rw [← d,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases mem_uIcc.mp m with g|g
    · rw [abs_of_nonneg (sub_nonneg.mpr g.1),
        abs_of_nonneg (sub_nonneg.mpr (g.1.trans g.2))]
      linarith [g.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr g.2),
        abs_of_nonpos (sub_nonpos.mpr (g.1.trans g.2))]
      linarith [g.1]
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le dp b
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [d] at e
  have pxy : p y - p x = (v y - v x) - (y-x) • w x := by simp [p,sub_right_comm]
  rw [pxy,norm_sub_rev] at e
  have g := norm_le_norm_sub_add ((y-x) • w x) (v y-v x)
  rw [norm_smul,d] at g
  linarith [norm_sub_le (v y) (v x),bv x hx,bv y hy]

end BoussinesqWholePlane.Endpoint
