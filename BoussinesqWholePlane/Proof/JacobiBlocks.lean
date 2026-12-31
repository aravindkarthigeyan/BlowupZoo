/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.JacobiStrong

/-! # Block form of the quadratic operator

The Jacobi operator of a coefficient package `d : Data V E T K` acts on continuous paths
`x : [0,T] → V` by `x ↦ F*(H v + 2 G v' + F x) - C* F v`, where `v` is the solution of `v'' = x`
with `v(0) = v(T) = 0` and `*` is the pointwise Hilbert adjoint. This module rewrites that operator
as the diagonal value `quadratic d.block d.block` of an expression that is linear in each of two
coefficient blocks, a block being the four coefficient paths `(F, G, H, C)` with the sup norm.
`JacobiPair` and `JacobiNorm` turn `quadratic` into a bounded bilinear map, which `JacobiParam` and
`JacobiGevrey` use to estimate parameter derivatives of the inverse Jacobi operator (companion
p. 19, "Uniform parameter derivatives").

Throughout, `V` and `E` are real inner product spaces (complete from `starPathLinear` on), and
`Path T V` is the space of continuous maps `[0,T] → V` with the sup norm.

## Main definitions

* `lift₁`, `lift₂`: a linear (bilinear) map with an explicit norm bound, as a continuous one.
* `mulPath`: pointwise application of an operator path to a vector path.
* `starPath`: pointwise adjoint of an operator path.
* `Block`: quadruples of operator paths.
* `Data.block`: the block `(F, G, H, C)` of a coefficient package.
* `quadratic`: the two-block expression whose diagonal is the Jacobi operator.

## Main results

* `Data.block_le`: the block of `d : Data V E T K` has norm at most `K`.
* `diagonal`: `quadratic d.time d.block d.block = d.operator`.
-/

namespace BoussinesqWholePlane.Endpoint
open Set ContinuousLinearMap
noncomputable section


variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T K : ℝ}

section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The continuous linear map `X → Y` between real normed spaces with underlying linear map `L`,
obtained from a bound `‖L x‖ ≤ a‖x‖` for all `x` (no sign condition on `a` is required).
This is `LinearMap.mkContinuous` specialized to real normed spaces. -/
def lift₁ (L : X →ₗ[ℝ] Y) (a : ℝ) (h : ∀ x, ‖L x‖ ≤ a*‖x‖) :
    X →L[ℝ] Y := L.mkContinuous a h

/-- The continuous bilinear map `X → Y → Z` between real normed spaces with underlying bilinear
map `L`, obtained from a bound `‖L x y‖ ≤ a‖x‖‖y‖` for all `x`, `y`.
This is `LinearMap.mkContinuous₂` specialized to real normed spaces. -/
def lift₂ (L : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (a : ℝ) (h : ∀ x y, ‖L x y‖ ≤ a*‖x‖*‖y‖) :
    X →L[ℝ] Y →L[ℝ] Z := L.mkContinuous₂ a h

/-- If `0 ≤ a` and `‖L x y‖ ≤ a‖x‖‖y‖` for all `x`, `y`, then the continuous bilinear map
`lift₂ L a h` has operator norm at most `a`.
This is `LinearMap.mkContinuous₂_norm_le` specialized to real normed spaces. -/
lemma lift₂_le (L : X →ₗ[ℝ] Y →ₗ[ℝ] Z) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, ‖L x y‖ ≤ a*‖x‖*‖y‖) : ‖lift₂ L a h‖ ≤ a :=
  L.mkContinuous₂_norm_le ha h

end

/-- Pointwise application as an algebraic bilinear map: a continuous path of operators
`A : [0,T] → (V →L[ℝ] E)` and a continuous path `x : [0,T] → V` are sent to the continuous path
`t ↦ A t (x t)` in `E`. -/
def mulPathLinear : Path T (V →L[ℝ] E) →ₗ[ℝ] Path T V →ₗ[ℝ] Path T E :=
  (LinearMap.mk₂ ℝ
    (fun (A : Path T (V →L[ℝ] E)) (x : Path T V) =>
      (⟨fun t => A t (x t), A.continuous.clm_apply x.continuous⟩ : Path T E))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun A x y => ContinuousMap.ext (fun t => map_add (A t) (x t) (y t)))
    (fun r A x => ContinuousMap.ext (fun t => map_smul (A t) r (x t))))

/-- Pointwise application is bounded in the sup norms: `‖t ↦ A t (x t)‖ ≤ 1·‖A‖·‖x‖` for every
operator path `A` and vector path `x` on `[0,T]`. -/
lemma mulPath_bound (A : Path T (V →L[ℝ] E)) (x : Path T V) :
    ‖mulPathLinear A x‖ ≤ 1*‖A‖*‖x‖ := by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      exact ((A t).le_opNorm _).trans
        (mul_le_mul (A.norm_coe_le_norm t) (x.norm_coe_le_norm t) (norm_nonneg (x t))
          (norm_nonneg A))

/-- Pointwise application `(A, x) ↦ (t ↦ A t (x t))` as a continuous bilinear map from operator
paths and `V`-valued paths on `[0,T]` to `E`-valued paths; it is `mulPathLinear` equipped with the
bound of `mulPath_bound` (constant `1`). -/
def mulPath : Path T (V →L[ℝ] E) →L[ℝ] Path T V →L[ℝ] Path T E :=
  lift₂ (X:=Path T (V →L[ℝ] E)) (Y:=Path T V) (Z:=Path T E)
    (mulPathLinear (T:=T) (V:=V) (E:=E)) 1 (mulPath_bound (T:=T) (V:=V) (E:=E))

variable [CompleteSpace V] [CompleteSpace E]

/-- The pointwise Hilbert adjoint as a linear map on operator paths: a continuous path
`A : [0,T] → (V →L[ℝ] E)` is sent to the continuous path `t ↦ (A t)*` in `E →L[ℝ] V`. Here `V`
and `E` are complete real inner product spaces. -/
def starPathLinear : Path T (V →L[ℝ] E) →ₗ[ℝ] Path T (E →L[ℝ] V) :=
  (show Path T (V →L[ℝ] E) →ₗ[ℝ] Path T (E →L[ℝ] V) from
    { toFun := fun A => ⟨fun t => adjoint (A t),adjoint.continuous.comp A.continuous⟩
      map_add' := fun A B => ContinuousMap.ext (fun t => map_add adjoint (A t) (B t))
      map_smul' := fun r A => ContinuousMap.ext (fun t => by
        change adjoint (r • A t) = r • adjoint (A t)
        rw [map_smulₛₗ]; simp) })

/-- The pointwise adjoint does not increase the sup norm of an operator path:
`‖t ↦ (A t)*‖ ≤ 1·‖A‖`, for `V`, `E` real Hilbert spaces. -/
lemma starPath_bound (A : Path T (V →L[ℝ] E)) :
    ‖starPathLinear A‖ ≤ 1*‖A‖ := by
      rw [one_mul]
      apply (ContinuousMap.norm_le (starPathLinear A) (norm_nonneg A)).mpr
      intro t
      exact (adjoint.norm_map (A t)).le.trans (A.norm_coe_le_norm _)

/-- The pointwise adjoint `A ↦ (t ↦ (A t)*)` as a continuous linear map from paths in
`V →L[ℝ] E` to paths in `E →L[ℝ] V` on `[0,T]`, for `V`, `E` real Hilbert spaces; it is
`starPathLinear` equipped with the bound of `starPath_bound` (constant `1`). -/
def starPath : Path T (V →L[ℝ] E) →L[ℝ] Path T (E →L[ℝ] V) :=
  lift₁ (X:=Path T (V →L[ℝ] E)) (Y:=Path T (E →L[ℝ] V))
    (starPathLinear (T:=T) (V:=V) (E:=E)) 1 (starPath_bound (T:=T) (V:=V) (E:=E))

/-- A coefficient block: four continuous paths `[0,T] → (V →L[ℝ] E)`, indexed by `Fin 4` in the
order `(F, G, H, C)`. The norm is the maximum over the four entries of the sup norm over `[0,T]`
of the operator norm. -/
abbrev Block (T : ℝ) (V E : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin 4 → Path T (V →L[ℝ] E)

/-- The coefficient block of `d : Data V E T K`: the restrictions to `[0,T]` of its four
continuous operator families, in the order `(d.F, d.G, d.H, d.C)`. -/
def Data.block (d : Data V E T K) : Block T V E :=
  ![⟨_, d.cF.continuousOn.domRestrict⟩,⟨_,d.cG.continuousOn.domRestrict⟩,
    ⟨_,d.cH.continuousOn.domRestrict⟩,⟨_,d.cC.continuousOn.domRestrict⟩]

omit [CompleteSpace V] [CompleteSpace E] in
/-- The coefficient block of `d : Data V E T K` has norm at most `K`, because each of
`d.F`, `d.G`, `d.H`, `d.C` has operator norm at most `K` on `[0,T]` and `1 ≤ K`. -/
lemma Data.block_le (d : Data V E T K) : ‖d.block‖ ≤ K := by
  have h := zero_le_one.trans d.one
  apply (pi_norm_le_iff_of_nonneg h).mpr
  intro i
  apply (ContinuousMap.norm_le _ h).mpr
  intro t
  fin_cases i
  · exact d.bF _ t.property
  · exact d.bG _ t.property
  · exact d.bH _ t.property
  · exact d.bC _ t.property

/-- The two-block form of the Jacobi operator. For `0 < T`, real Hilbert spaces `V`, `E` and
blocks `A`, `B`, it is the continuous linear map on paths `x : [0,T] → V` given pointwise in time by
`x ↦ (A 0)* (B 2 v + B 1 v' + (B 1 v' + B 0 x)) - (A 3)* (B 0 v)`,
where `v = position ht x` solves `v'' = x` with `v(0) = v(T) = 0`, `v' = velocity ht x`, and `*` is
the pointwise adjoint. Only the entries `A 0`, `A 3` (adjoint side) and `B 0`, `B 1`, `B 2` are
used; the expression is linear in `A` and in `B` separately. -/
def quadratic (ht : 0 < T) (A B : Block T V E) : Path T V →L[ℝ] Path T V :=
  let f := mulPath (B 0)
  let g := (mulPath (B 1)).comp (velocity ht)
  let h := (mulPath (B 2)).comp (position ht)
  (mulPath (starPath (A 0))).comp (h+g+(g+f)) -
    (mulPath (starPath (A 3))).comp (f.comp (position ht))

/-- On the diagonal the two-block form is the Jacobi operator: for `d : Data V E T K` (with `V`,
`E` real Hilbert spaces), `quadratic d.time d.block d.block = d.operator`. -/
lemma diagonal (d : Data V E T K) : quadratic d.time d.block d.block = d.operator := by
  ext x t
  rfl

end
end BoussinesqWholePlane.Endpoint
