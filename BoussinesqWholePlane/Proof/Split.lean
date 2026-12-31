/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Curvature

/-!
# Rank-one shear of a deformation gradient: pointwise and averaged splitting identities

Finite-dimensional linear algebra on `Vec = Fin 2 → ℝ` and `Mat` (real 2 × 2 matrices). Given a
matrix `F`, vectors `l`, `n` with `n ⬝ᵥ l = 0` and `r = F l`, the module studies the sheared matrix
`F + (c s) r nᵀ` (`r nᵀ` is `vecMulVec r n`, and `c`, `s` are real scalars). It computes its action
on vectors, and splits the covector `(F + (c s) r nᵀ)ᵀ (A + U)` into its component along `l`, which
only sees `r`, and a remainder that is expressed with the unsheared transpose `Fᵀ` alone. The
averaged form removes a term `U` whose pull-back `Fᵀ U` has mean zero.

The module is supplementary: it lies outside the dependency closure of the main theorem
`finite_time_blowup` and is reachable only through `Proof/Overview.lean` (via `Proof/Series.lean`,
which imports it without using its declarations). These are algebraic identities only; the
interpretation of the letters (`F` a deformation gradient, `k` a wave vector as in
`Proof/Curvature.lean`, `U` an oscillatory force) is not part of the statements, and the module
has no entry in the companion's proof map.

## Main definitions

* `output`: the covector `(F + (c s) r nᵀ)ᵀ (A + U)`.

## Main results

* `rank_action`, `backward_pair`: `(u vᵀ) t = (v ⬝ᵥ t) u` and `u ⬝ᵥ Fᵀ v = F u ⬝ᵥ v`.
* `deform`: action of the sheared matrix on `V + w l`.
* `split`: the two-part splitting of `output`.
* `transverse_operator`: the dot product of `r` with `y₂ r + 2 y₁ V - β y e₂ + q k` when
  `r ⬝ᵥ k = 0`.
* `mean_split`: the averaged form of `split`.
-/
namespace BoussinesqWholePlane.Wave
open Matrix
noncomputable section

/-- A rank-one matrix acts by a scalar product: for `u v t : Vec`, `(u vᵀ) t = (v ⬝ᵥ t) u`, where
`u vᵀ` is `vecMulVec u v`. This is `Matrix.vecMulVec_mulVec` specialized to `Fin 2 → ℝ`, with
the scalar written on the left. -/
theorem rank_action (u v t : Vec) :
    vecMulVec u v *ᵥ t = (v ⬝ᵥ t) • u := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- The transpose is the adjoint for the dot product on `ℝ²`: for vectors `u`, `v` and a 2 × 2
matrix `F`, `u ⬝ᵥ (Fᵀ v) = (F u) ⬝ᵥ v`. This is `Matrix.dotProduct_transpose_mulVec` specialized
to `Fin 2 → ℝ`, with the right-hand side commuted. -/
theorem backward_pair (u v : Vec) (F : Mat) :
    u ⬝ᵥ Fᵀ *ᵥ v = F *ᵥ u ⬝ᵥ v := by rw [dotProduct_mulVec,vecMul_transpose]

/-- Action of the sheared matrix. If `F l = r` and `n ⬝ᵥ l = 0`, then for all vectors `V` and reals
`c`, `s`, `w`,
`(F + (c s) r nᵀ) (V + w l) = F V + (w + c s (n ⬝ᵥ V)) r`:
the rank-one term only changes the coefficient of `r`, and it does not see the component `w l`. -/
theorem deform (F : Mat) (n l r V : Vec) (c s w : ℝ) (fl : F *ᵥ l = r) (z : n ⬝ᵥ l = 0) :
    (F + (c*s) • vecMulVec r n) *ᵥ (V+w • l) =
      F *ᵥ V + (w+c*s*(n ⬝ᵥ V)) • r := by
  rw [add_mulVec,smul_mulVec,rank_action,dotProduct_add,dotProduct_smul,z,smul_zero,
    add_zero,mulVec_add,mulVec_smul,fl,smul_smul,add_smul,add_assoc]

/-- The covector `(F + (c s) r nᵀ)ᵀ (A + U)`: the sum of the vectors `A` and `U`, pulled back by the
transpose of the matrix `F` sheared by the rank-one term `(c s) r nᵀ` (`vecMulVec r n`). -/
def output (F : Mat) (n r A U : Vec) (c s : ℝ) :=
  (F+(c*s) • vecMulVec r n)ᵀ *ᵥ (A+U)

/-- Splitting of `E = output F n r A U c s = (F + (c s) r nᵀ)ᵀ (A + U)`. If `F l = r` and
`n ⬝ᵥ l = 0`, then
* `l ⬝ᵥ E = l ⬝ᵥ Fᵀ A + r ⬝ᵥ U`, and
* `E - (c s (l ⬝ᵥ E)) n = Fᵀ A + Fᵀ U`.

So the dot product of `E` with `l` and the remainder after subtracting the multiple
`c s (l ⬝ᵥ E)` of `n` no longer contain the rank-one term: the two components are solved in
different frames. In the intended reading (not part of the statement) `U` contains all
oscillatory contributions, including the new pressure term parallel to the wave vector `k` of
`transverse_operator`. -/
theorem split (F : Mat) (n l r A U : Vec) (c s : ℝ)
    (fl : F *ᵥ l = r) (z : n ⬝ᵥ l = 0) :
    l ⬝ᵥ output F n r A U c s = l ⬝ᵥ Fᵀ *ᵥ A + r ⬝ᵥ U ∧
    output F n r A U c s - (c*s*(l ⬝ᵥ output F n r A U c s)) • n =
      Fᵀ *ᵥ A + Fᵀ *ᵥ U := by
  have e : l ⬝ᵥ output F n r A U c s = r ⬝ᵥ (A+U) := by
    unfold output
    rw [backward_pair,add_mulVec,smul_mulVec,rank_action,z,zero_smul,smul_zero,add_zero,fl]
  refine ⟨by rw [e,backward_pair,fl,dotProduct_add],?_⟩
  rw [e]
  unfold output
  rw [transpose_add,transpose_smul,transpose_vecMulVec,add_mulVec,smul_mulVec,
    rank_action,smul_smul,add_sub_cancel_right,mulVec_add]

/-- Projection onto `r` removes the term along `k`. If `r ⬝ᵥ k = 0`, then for all vectors `V` and
reals `y`, `y₁`, `y₂`, `β`, `q`,
`r ⬝ᵥ (y₂ r + 2 y₁ V - β y e₂ + q k) = (r ⬝ᵥ r) y₂ + 2 (r ⬝ᵥ V) y₁ - β (r ⬝ᵥ e₂) y`,
where `e₂ = (0, 1)`. The term `q k` drops out and the result is a linear combination of `y₂`,
`y₁`, `y` with scalar coefficients. The names suggest a function and its first two derivatives,
but `y`, `y₁`, `y₂` are independent reals in the statement. -/
theorem transverse_operator (r V k : Vec) (y y₁ y₂ β q : ℝ)
    (ort : r ⬝ᵥ k = 0) :
    r ⬝ᵥ (y₂ • r + (2*y₁) • V + (-β*y) • e₂ + q • k) =
      (r ⬝ᵥ r)*y₂ + 2*(r ⬝ᵥ V)*y₁ - β*(r ⬝ᵥ e₂)*y := by
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,ort]
  ring

/-- Mean force identity for any linear average. Let `I` be any index type and `avg` an `ℝ`-linear
map from families `I → Vec` to `Vec` that sends every constant family to its value. Let `F l = r`
and `n ⬝ᵥ l = 0`, let `U : I → Vec` and `s : I → ℝ` be families, `A` a vector and `c` a real
number, and suppose the family `i ↦ Fᵀ (U i)` has average zero (`zero`). Then with
`E i = output F n r A (U i) c (s i)`,
`avg E - avg (fun i => (c s i (l ⬝ᵥ E i)) n) = Fᵀ A`.
This is the average of the second identity of `split`. In the intended reading (not part of the
statement) `zero` says that the oscillating physical contribution has mean zero in parent
labels. -/
theorem mean_split {I : Type*} (avg : (I → Vec) →ₗ[ℝ] Vec)
    (const : ∀ v, avg (fun _ => v) = v) (F : Mat) (n l r A : Vec)
    (U : I → Vec) (c : ℝ) (s : I → ℝ)
    (fl : F *ᵥ l = r) (z : n ⬝ᵥ l = 0)
    (zero : avg (fun i => Fᵀ *ᵥ U i) = 0) :
    let E := fun i => output F n r A (U i) c (s i)
    avg E - avg (fun i => (c*s i*(l ⬝ᵥ E i)) • n) = Fᵀ *ᵥ A := by
  intro E
  have eq : E - (fun i => (c*s i*(l ⬝ᵥ E i)) • n) =
      (fun _ => Fᵀ *ᵥ A) + (fun i => Fᵀ *ᵥ U i) := by
    funext i
    exact (split F n l r A (U i) c (s i) fl z).2
  rw [← map_sub,eq,map_add,const,zero,add_zero]

end
end BoussinesqWholePlane.Wave
