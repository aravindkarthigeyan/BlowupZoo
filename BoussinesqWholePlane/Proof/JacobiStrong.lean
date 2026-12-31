/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiOperator

/-!
# A strong solution of the Jacobi boundary problem with explicit bounds

For Jacobi data `d : Data V E T K` (operator-valued coefficients `F`, `G = F'`, `H = F''`, `C`
from a Hilbert space `V` of allowed variations to a Hilbert space `E`, all of norm at most `K` on
`[0, T]`, with `‖u‖ ≤ K ‖F t u‖`, the one-sided curvature bound
`-‖F t u‖² ≤ T² ⟪F t u, C t u⟫`, `0 < T` and `K ≥ max(1, T, T⁻¹)`), the two-endpoint Jacobi
operator is `v ↦ F* (F v)'' - C* F v`, where `*` is the Hilbert adjoint. In Lean it is
`d.value t (v t) (w t) (f t)` evaluated along a `Curve T v w f`, i.e. a curve `v` with velocity
`w = v'` and acceleration `f = v''` on `[0, T]` and `v 0 = v T = 0`.

This module turns the abstract solvability of `BoussinesqWholePlane.Proof.JacobiOperator` and
the a priori bounds of `JacobiPosition` and `JacobiEstimate` into a classical statement: the
Dirichlet problem `F* (F v)'' - C* F v = g`, `v 0 = v T = 0` has exactly one twice continuously
differentiable solution on `[0, T]` for every continuous right-hand side `g`, with bounds on
`v`, `v'`, `v''` that are explicit powers of `K` times `sup ‖g‖`.

## Main results

* `Data.strong_estimate`: a priori bounds `‖v‖ ≤ 2 K⁴ B`, `‖v'‖ ≤ 148 K¹³ B`, `‖v''‖ ≤ 74 K¹² B`
  on `[0, T]` for a curve whose Jacobi operator has norm at most `B` there.
* `Data.homogeneous`: the homogeneous problem has only the zero solution on `[0, T]`.
* `Data.strong`: existence, the same bounds, and uniqueness on `[0, T]` for a continuous
  right-hand side.

`Data.strong` is Theorem 5.1 (projected Jacobi equation) of Section 5.1, "The Hilbert-space
estimate" (page 17), of the proof companion, with `S = T`, `q = g` and `B` any upper bound for
`sup ‖g‖`.
-/
namespace BoussinesqWholePlane.Endpoint
open Set
noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace V] [CompleteSpace E]
variable {T K B : ℝ} {v w f : ℝ → V}

namespace Data
variable (d : Data V E T K)

/-- A priori bounds for the Jacobi boundary problem. Let `d : Data V E T K` and let `v` be a
curve with velocity `w = v'` and acceleration `f = v''` on `[0, T]` and `v 0 = v T = 0`
(`a : Curve T v w f`). If `0 ≤ B` and the Jacobi operator `F* (F v)'' - C* F v`, i.e.
`d.value t (v t) (w t) (f t)`, has norm at most `B` at every `t ∈ [0, T]`, then at every
`t ∈ [0, T]` one has `‖v t‖ ≤ 2 K⁴ B`, `‖w t‖ ≤ 148 K¹³ B` and `‖f t‖ ≤ 74 K¹² B`. The bounds on
`v` and `v''` are `Data.position` and `Data.estimate` at blend parameter `s = 1`; the bound on
`v'` follows from them by the interpolation inequality `slope` with step `h = T/2`, using
`1 ≤ K`, `T ≤ K` and `1 ≤ K T`. -/
theorem strong_estimate (a : Curve T v w f) (hb : 0 ≤ B)
    (g : ∀ t ∈ Icc 0 T, ‖d.value t (v t) (w t) (f t)‖ ≤ B)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ 2*K^4*B ∧ ‖w t‖ ≤ 148*K^13*B ∧ ‖f t‖ ≤ 74*K^12*B := by
  have h : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have p : ∀ t ∈ Icc 0 T, ‖d.blend 1 t (v t) (w t) (f t)‖ ≤ B := by
    simpa [blend] using g
  have r := d.position a h hb p
  have y := d.estimate a h hb p
  refine ⟨r _ ht,?_,y _ ht⟩
  have s := slope a.dv a.dw r y (half_pos d.time) (by linarith) t ht
  apply le_of_mul_le_mul_left _ d.time
  have k := d.one
  have e := mul_le_mul_of_nonneg_right d.inv (by positivity : 0 ≤ K^12*B)
  have b := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ k (by decide : 4 ≤ 12)) hb
  have c := mul_le_mul_of_nonneg_right d.span (by have := d.time; positivity : 0 ≤ T*K^12*B)
  linarith only [s,e,b,c,show 0 ≤ K^12*B by positivity]

/-- The homogeneous Jacobi boundary problem has only the zero solution: if `a : Curve T v w f`
(so `w = v'`, `f = v''` on `[0, T]` and `v 0 = v T = 0`) and `F* (F v)'' - C* F v`, i.e.
`d.value t (v t) (w t) (f t)`, vanishes at every `t ∈ [0, T]`, then `v t = 0`, `w t = 0` and
`f t = 0` for every `t ∈ [0, T]`. This is `Data.strong_estimate` with `B = 0`; it gives the
uniqueness part of `Data.strong` and the fiberwise uniqueness lemma `unique` in
`Proof/Field.lean`. -/
theorem homogeneous (a : Curve T v w f)
    (g : ∀ t ∈ Icc 0 T, d.value t (v t) (w t) (f t)=0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : v t=0 ∧ w t=0 ∧ f t=0 := by
  have k := d.strong_estimate a le_rfl (fun t h => by rw [g _ h,norm_zero]) _ ht
  simpa using k

/-- Strong solvability of the Jacobi boundary problem. Let `d : Data V E T K` with `V`, `E`
complete, let `g : ℝ → V` be continuous on `[0, T]`, and let `0 ≤ B` with `‖g t‖ ≤ B` on
`[0, T]`. Then there is a curve `v` with velocity `w = v'` and acceleration `f = v''` on
`[0, T]` (all three continuous on `ℝ`) and `v 0 = v T = 0`, solving
`F* (F v)'' - C* F v = g` on `[0, T]`, where `*` is the adjoint; in Lean the left side is
`d.value t (v t) (w t) (f t)`. It satisfies `‖v t‖ ≤ 2 K⁴ B`, `‖w t‖ ≤ 148 K¹³ B` and
`‖f t‖ ≤ 74 K¹² B` on `[0, T]`, with constants depending only on `K` and not on the Hilbert
spaces. Any other such curve `(u, y, z)` solving the same equation agrees with `(v, w, f)` on
`[0, T]`. -/
theorem strong (g : ℝ → V) (c : ContinuousOn g (Icc 0 T))
    (hb : 0 ≤ B) (bg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ B) :
    ∃ v w f : ℝ → V, Curve T v w f ∧
      (∀ t ∈ Icc 0 T, d.value t (v t) (w t) (f t) = g t) ∧
      (∀ t ∈ Icc 0 T, ‖v t‖ ≤ 2*K^4*B ∧ ‖w t‖ ≤ 148*K^13*B ∧ ‖f t‖ ≤ 74*K^12*B) ∧
      ∀ u y z : ℝ → V, Curve T u y z →
        (∀ t ∈ Icc 0 T, d.value t (u t) (y t) (z t) = g t) →
        EqOn u v (Icc 0 T) ∧ EqOn y w (Icc 0 T) ∧ EqOn z f (Icc 0 T) := by
  let b : Path T V := ⟨_,c.domRestrict⟩
  obtain ⟨x,h,_⟩ := d.solve b
  let v := pos d.time x
  let w := vel d.time x
  let f := extend d.time x
  have a : Curve T v w f := realize d.time x
  have e (t) (ht : t ∈ Icc 0 T) : d.value t (v t) (w t) (f t) = g t := by
    unfold f
    rw [extend_eq d.time x _ ht]
    exact h ⟨t,ht⟩
  refine ⟨v,w,f,a,e,d.strong_estimate a hb (fun t ht => by rw [e _ ht]; exact bg _ ht),?_⟩
  intro u y z q j
  have sub : Curve T (u-v) (y-w) (z-f) :=
    ⟨q.cv.sub a.cv,q.cw.sub a.cw,q.cf.sub a.cf,
      fun t ht => (q.dv _ ht).sub (a.dv _ ht),
      fun t ht => (q.dw _ ht).sub (a.dw _ ht),
      by simp [q.left,a.left],by simp [q.right,a.right]⟩
  have zero (t) (ht : t ∈ Icc 0 T) :
      d.value t ((u-v) t) ((y-w) t) ((z-f) t) = 0 := by
    rw [← sub_self (g t)]
    conv_rhs => lhs; rw [← j _ ht]
    conv_rhs => rhs; rw [← e _ ht]
    simp only [Pi.sub_apply,value,accel,map_sub,map_add]
    abel
  have k := d.homogeneous sub zero
  exact ⟨fun t ht => sub_eq_zero.mp (k t ht).1,
    fun t ht => sub_eq_zero.mp (k t ht).2.1, fun t ht => sub_eq_zero.mp (k t ht).2.2⟩

end Data
end
end BoussinesqWholePlane.Endpoint
