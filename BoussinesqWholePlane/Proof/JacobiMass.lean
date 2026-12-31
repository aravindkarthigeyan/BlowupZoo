/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiData

/-! # Principal and lower order terms in the acceleration

For Jacobi data `d : Data V E T K` (operator families `F, G, H, C : ℝ → V →L[ℝ] E` between real
Hilbert spaces with `G = F'`, `H = G'` on `[0, T]`, all of norm at most `K` there, and `F t`
bounded below by `‖u‖ ≤ K * ‖F t u‖`), the blended Jacobi expression
`d.blend s t x y z = (1 - s) • z + s • (F(t)* (H t x + 2 • G t y + F t z) - C(t)* (F t x))`
is affine in the acceleration variable `z`. This module splits it into its part linear in `z`,
the mass operator `(1 - s) • z + s • F(t)* (F t z)`, and the remainder
`s • d.value t x y 0`, which depends only on the position `x` and the velocity `y`. The mass
operator is bounded below and the remainder is bounded, so `z` is controlled by the blend, by
`x` and by `y`, pointwise in `t ∈ [0, T]` and uniformly in the homotopy parameter `s ∈ [0, 1]`.

## Main definitions

* `Data.mass`: the mass operator `z ↦ (1 - s) • z + s • F(t)* (F t z)` on `V`.

## Main results

* `Data.principal`: `‖z‖ ≤ K ^ 2 * ‖d.mass s t z‖`.
* `Data.lower_order`: `‖s • d.value t x y 0‖ ≤ 2 * K ^ 2 * (‖x‖ + ‖y‖)`.
* `Data.acceleration`: `‖z‖ ≤ K ^ 2 * ‖d.blend s t x y z‖ + 2 * K ^ 4 * (‖x‖ + ‖y‖)`, the
  pointwise bound used in `Data.estimate` (`Proof/JacobiEstimate.lean`).

This formalizes one step of the companion's subsection "Coercivity and surjectivity" (PDF
page 18): the coefficient `(1 - λ) I + λ F* F` of the acceleration has quadratic form bounded
below by `K⁻²`, whence `‖x(t)‖ ≤ K² B + 2 K⁴ (M + ‖v'(t)‖)`. There the acceleration is called `x`
and the homotopy parameter `λ`; here they are `z` and `s`, and `x`, `y` are position and velocity.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
variable {T K s t : ℝ}

namespace Data
variable (d : Data V E T K)

/-- The mass operator of the blended Jacobi expression at homotopy parameter `s` and time `t`:
`d.mass s t z = (1 - s) • z + s • F(t)* (F t z)`, where `F(t)* : E → V` is the Hilbert space
adjoint of `d.F t : V → E`. It is the part of `d.blend s t x y z` that is linear in the
acceleration variable `z`, interpolating between the identity (`s = 0`) and `F(t)* F(t)`
(`s = 1`). -/
def mass (s t : ℝ) (z : V) := (1-s) • z + s • adjoint (d.F t) (d.F t z)

/-- The mass operator is bounded below: for `s ∈ [0, 1]`, `t ∈ [0, T]` and every `z : V`,
`‖z‖ ≤ K ^ 2 * ‖d.mass s t z‖`. This follows from
`⟪z, d.mass s t z⟫ = (1 - s) * ‖z‖ ^ 2 + s * ‖F t z‖ ^ 2`, the lower bound
`‖z‖ ≤ K * ‖F t z‖` of the data and `1 ≤ K`. -/
lemma principal (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 T) (z : V) :
    ‖z‖ ≤ K^2 * ‖d.mass s t z‖ := by
  have e : ⟪z,d.mass s t z⟫ = (1-s)*‖z‖^2+s*‖d.F t z‖^2 := by
    rw [mass,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have u : ‖z‖^2 ≤ K^2 * ⟪z,d.mass s t z⟫ := by
    rw [e]
    have a := pow_le_pow_left₀ (norm_nonneg _) (d.lower t ht z) 2
    have b := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) d.one) (sq_nonneg ‖z‖)
    linarith only [mul_le_mul_of_nonneg_left a hs.1,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hs.2)]
  by_cases h : z=0
  · rw [h,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  linarith only [u,mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_real_inner_le_norm z (d.mass s t z))) (sq_nonneg K)]

/-- The part of the blended Jacobi expression that does not involve the acceleration is
bounded by position and velocity: for `s ∈ [0, 1]`, `t ∈ [0, T]` and `x y : V`,
`‖s • d.value t x y 0‖ ≤ 2 * K ^ 2 * (‖x‖ + ‖y‖)`, where
`d.value t x y 0 = F(t)* (H t x + 2 • G t y) - C(t)* (F t x)`. Of the data, the proof uses only
the operator norm bounds `‖F t‖, ‖G t‖, ‖H t‖, ‖C t‖ ≤ K` on `[0, T]` and `0 ≤ K`. -/
lemma lower_order (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 T) (x y : V) :
    ‖s • d.value t x y 0‖ ≤ 2*K^2*(‖x‖+‖y‖) := by
  have kp := zero_le_one.trans d.one
  have b (L : V →L[ℝ] E) (u : V) (h : ‖L‖ ≤ K) : ‖L u‖ ≤ K*‖u‖ :=
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have a (L : V →L[ℝ] E) (u : E) (h : ‖L‖ ≤ K) : ‖adjoint L u‖ ≤ K*‖u‖ := by
    apply ((adjoint L).le_opNorm _).trans
    rw [adjoint.norm_map]
    gcongr
  rw [norm_smul,Real.norm_of_nonneg hs.1]
  apply (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
  rw [value,accel,map_zero,add_zero]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (a _ _ (d.bF t ht)) (a _ _ (d.bC t ht))).trans
  have v := b _ y (d.bG t ht)
  have w := b _ x (d.bH t ht)
  have l := b _ x (d.bF t ht)
  have r := (norm_add_le (d.H t x+d.G t y) (d.G t y)).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add w v)) v)
  linarith only [mul_le_mul_of_nonneg_left r kp,mul_le_mul_of_nonneg_left l kp]

/-- Pointwise control of the acceleration variable by the blended Jacobi expression: for
`s ∈ [0, 1]`, `t ∈ [0, T]` and `x y z : V`,
`‖z‖ ≤ K ^ 2 * ‖d.blend s t x y z‖ + 2 * K ^ 4 * (‖x‖ + ‖y‖)`. It combines the identity
`d.mass s t z = d.blend s t x y z - s • d.value t x y 0` with `Data.principal` and
`Data.lower_order`, and is applied in `Data.estimate` at a time where the norm of the
acceleration of a curve is maximal. -/
theorem acceleration (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 T) (x y z : V) :
    ‖z‖ ≤ K^2*‖d.blend s t x y z‖ + 2*K^4*(‖x‖+‖y‖) := by
  have e : d.mass s t z = d.blend s t x y z - s • d.value t x y 0 := by
    simp only [mass,blend,value,accel,map_add,map_zero,smul_add,smul_sub,smul_zero]
    abel
  have g := d.principal hs ht z
  rw [e] at g
  apply g.trans
  have a := (norm_sub_le (d.blend s t x y z) (s • d.value t x y 0)).trans
    (add_le_add le_rfl (d.lower_order hs ht x y))
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg K)]

end Data
end
end BoussinesqWholePlane.Endpoint
