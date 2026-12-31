/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiMass
import BoussinesqWholePlane.Proof.JacobiPosition
import BoussinesqWholePlane.Proof.TimeSlope

/-! # An estimate for the Jacobi equation

This module proves the a priori bound for the one-parameter family of Jacobi (second variation)
operators attached to a `Data V E T K`, for real Hilbert spaces `V` and `E`: coefficient paths
`F, G = F', H = F'', C` of bounded operators `V → E` on `[0, T]`, all of norm at most `K`, with
`‖u‖ ≤ K ‖F t u‖`, the curvature inequality `-‖F t u‖² ≤ T² ⟪F t u, C t u⟫`, and `1 ≤ K`,
`0 < T ≤ K`, `1 ≤ K T`. For a curve `v` vanishing at `0` and `T`, with velocity `w = v'` and
continuous acceleration `f = v''`, the blended operator is

`blend s t (v, w, f) = (1 - s) f + s (F* (F v)'' - C* F v)`, `s ∈ [0, 1]`,

interpolating between the second derivative (`s = 0`) and the Jacobi operator (`s = 1`).

## Main results

* `Data.estimate`: if `‖blend s t (v t, w t, f t)‖ ≤ B` on `[0, T]` then `‖f t‖ ≤ 74 K¹² B` on
  `[0, T]`, uniformly in `s ∈ [0, 1]`.

The proof combines the position bound `‖v‖ ≤ 2 K⁴ B` (`Data.position`), the pointwise bound
`‖f‖ ≤ K² ‖blend‖ + 2 K⁴ (‖v‖ + ‖w‖)` (`Data.acceleration`) and the interpolation inequality
`h ‖w‖ ≤ 2 sup ‖v‖ + h² sup ‖f‖` (`slope`) with `h = 1/(4 K⁴)`, evaluated at a maximum point of
`‖f‖`; the resulting term `sup ‖f‖ / 2` is absorbed on the left. This is the estimate
`‖x‖_∞ ≤ 2 (K² + 4 K⁸ + 32 K¹²) B ≤ 74 K¹² B` of the companion's section "Coercivity and
surjectivity" (page 18). It gives the lower bound `Data.norm_est` for the interpolated operators
in `JacobiOperator` and the acceleration bound of `Data.strong_estimate` in `JacobiStrong`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
variable {T K s B A : ℝ} {v w f : ℝ → V}

namespace Data
variable (d : Data V E T K)

/-- A priori bound for the blended Jacobi operator in the sup norm of the acceleration. Let `V`,
`E` be real Hilbert spaces,
`d : Data V E T K` (so `0 < T ≤ K`, `1 ≤ K`, `1 ≤ K T`), let `v` be a curve with velocity `w` and
acceleration `f` (`Curve T v w f`: all three continuous, `v' = w` and `w' = f` on `[0, T]`,
`v 0 = v T = 0`), and let `s ∈ [0, 1]`, `B ≥ 0`. If
`‖(1 - s) f t + s (F* (F v)'' - C* F v)(t)‖ ≤ B` for every `t ∈ [0, T]`, i.e. the image
`d.blend s t (v t) (w t) (f t)` of the curve is bounded by `B`, then `‖f t‖ ≤ 74 K¹² B` for every
`t ∈ [0, T]`. The constant does not depend on `s` or `T`. -/
theorem estimate (a : Curve T v w f) (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ B)
    (g : ∀ t ∈ Icc 0 T, ‖d.blend s t (v t) (w t) (f t)‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ 74*K^12*B := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr d.time.le) a.cf.norm.continuousOn
  apply le_trans (h ht)
  change ‖f x‖ ≤ _
  have kp := zero_lt_one.trans_le d.one
  let l : ℝ := 1/(4*K^4)
  have pl : 0 < l := by unfold l; positivity
  have e : 4*K^4*l=1 := by unfold l; field_simp
  have low : K ≤ K^4 := le_self_pow₀ d.one (by norm_num)
  have lt : 2*l ≤ T := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*K^4)
    linarith only [e,d.inv,mul_le_mul_of_nonneg_right low d.time.le]
  have z := slope a.dv a.dw (d.position a hs hb g) (A:=‖f x‖)
    (fun _ h' => h h') pl lt _ hx
  have w1 : 2*K^4*‖w x‖ ≤ 32*K^12*B+‖f x‖/2 := by
    have m := mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 8*K^8)
    rw [show 8*K^8*(l*‖w x‖) = (4*K^4*l)*(2*K^4*‖w x‖) by ring,mul_add,
      show 8*K^8*(l^2*‖f x‖) = (4*K^4*l)^2*(‖f x‖/2) by ring,e] at m
    linarith only [m]
  have k := d.acceleration hs hx (v x) (w x) (f x)
  have b1 := mul_le_mul_of_nonneg_left (g x hx) (sq_nonneg K)
  have b2 := mul_le_mul_of_nonneg_left (d.position a hs hb g x hx)
    (by positivity : 0 ≤ 2*K^4)
  have v₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d.one (by decide : 2 ≤ 12)) hb
  have v₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d.one (by decide : 8 ≤ 12)) hb
  linarith only [w1,k,b1,b2,v₁,v₂]

end Data
end
end BoussinesqWholePlane.Endpoint
