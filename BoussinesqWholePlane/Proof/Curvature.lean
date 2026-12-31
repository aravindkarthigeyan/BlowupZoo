/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Gauge

/-!
# Pressure coefficient of a rank-one wave from the second time derivative

Pointwise linear algebra in real `2 × 2` matrices (`Mat`) and vectors of `ℝ²` (`Vec`) for a
Lagrangian momentum balance of the form `F₂ + L F = e₂ ⊗ b`. In the intended reading `F` is the
deformation gradient, `F₂` its second time derivative, `L` the pressure Hessian, `e₂ = (0, 1)` the
vertical unit vector and `b` a label gradient, so that `e₂ ⊗ b` (`vecMulVec e₂ b`, the matrix
with entries `(e₂)ᵢ bⱼ`) is the buoyancy term. The module shows that a rank-one wave increment
`s c k^⊥ ⊗ n` of `F`, with physical wave vector `k` and label phase gradient `n = Fᵀ k`, keeps
this form, with no remainder in `s`, when `L` is changed by the multiple `s q/|k|² k ⊗ k` of
`k ⊗ k` (and `F₂`, `b` by explicit rank-one terms), and it gives `q` explicitly. Only this
sufficiency is proved, not a converse.

The leading pressure can be read directly from the deformation's second
time derivative. This avoids estimating the Hessian by div–curl.

These are algebraic identities only: the interpretation of the letters as derivatives of fields
is not part of the statements. The module is supplementary: it is imported by `Proof/Split.lean`
and is not in the dependency closure of the main theorems.

## Main definitions

* `rot`: rotation of a plane vector by a quarter turn, `k ↦ k^⊥ = (-k₁, k₀)`.
* `e₂`: the vertical unit vector `(0, 1)`.

## Main results

* `flux_split`: resolution of `B e₂ - 2 c₁ V` in the orthogonal frame `(k^⊥, k)`, as
  `c₂ k^⊥ + (q/|k|²) k`.
* `curvature_update`: the balance `F₂ + L F = e₂ ⊗ b` is preserved, with no remainder in `s`,
  by a rank-one increment transverse to `k`.
* `principal`: the two combined, for the polarization `k^⊥` and amplitude derivatives
  `c, c₁, c₂`.
-/
namespace BoussinesqWholePlane.Wave
open Matrix
noncomputable section

/-- Rotation of a plane vector by a quarter turn counterclockwise: `rot n = (-n₁, n₀)`, written
`n^⊥` in the docstrings of this module. It is orthogonal to `n` and has the same Euclidean
length. -/
def rot (n : Vec) : Vec := ![-n 1,n 0]
/-- The second coordinate vector `(0, 1)` of `ℝ²`: the vertical direction, along which the
buoyancy force acts. -/
def e₂ : Vec := ![0,1]

/-- Every `k : Vec` is orthogonal to its quarter-turn rotation: `k · k^⊥ = 0`. -/
theorem normal_rot (k : Vec) : k ⬝ᵥ rot k = 0 := by
  simp [dotProduct,Fin.sum_univ_two,rot]; ring

/-- Resolution of `B e₂ - 2 c₁ V` in the orthogonal frame `(k^⊥, k)`. Let `k, V` be vectors
with `k · k > 0` and `c₁, c₂, B, q` reals such that
`c₂ (k · k) + 2 c₁ (k^⊥ · V) = B k₀` (the component along `k^⊥`; note `k^⊥ · e₂ = k₀`) and
`q = B k₁ - 2 c₁ (k · V)` (the component along `k`; note `k · e₂ = k₁`). Then
`c₂ k^⊥ + 2 c₁ V + (q / (k · k)) k = B e₂`. -/
theorem flux_split (k V : Vec) (c₁ c₂ B q : ℝ)
    (p : 0 < k ⬝ᵥ k)
    (h : c₂ * (k ⬝ᵥ k) + 2*c₁*(rot k ⬝ᵥ V) = B * k 0)
    (h₁ : q = B * k 1 - 2*c₁*(k ⬝ᵥ V)) :
    c₂ • rot k + (2*c₁) • V + (q / (k ⬝ᵥ k)) • k = B • e₂ := by
  subst q
  simp [dotProduct,Fin.sum_univ_two,rot] at h p
  have D : 0 < k 0^2 + k 1^2 := by linarith
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · simp [rot,e₂,dotProduct,Fin.sum_univ_two]
    field_simp
    linarith [congrArg (fun s => s * k 1) h]
  · simp [rot,e₂,dotProduct,Fin.sum_univ_two]
    field_simp
    linarith [congrArg (fun s => s * k 0) h]

/-- Exact invariance of the balance `F₂ + L F = e₂ ⊗ b` under a rank-one wave. Assume
`F₂ + L F = e₂ ⊗ b` (`base`), `Fᵀ k = n` (`phase`), `k · r = 0` (`ort`) and
`Y + L (c r) + q k = h e₂` (`wave`), for matrices `F, F₂, L`, vectors `k, n, b, r, Y` and reals
`c, q, h`. Then for every real `s`,
`(F₂ + s Y ⊗ n) + (L + s q k ⊗ k) (F + s (c r) ⊗ n) = e₂ ⊗ (b + s h n)`.
The identity is exact: the term quadratic in `s` is a multiple of `k · r` and vanishes. Here
`u ⊗ v` is `vecMulVec u v`; `L` is not assumed symmetric and no determinant condition is used. -/
theorem curvature_update (F F₂ L : Mat) (k n b r Y : Vec) (s c q h : ℝ)
    (base : F₂ + L*F = vecMulVec e₂ b)
    (phase : Fᵀ *ᵥ k = n) (ort : k ⬝ᵥ r = 0)
    (wave : Y + L *ᵥ (c • r) + q • k = h • e₂) :
    (F₂ + s • vecMulVec Y n) + (L + (s*q) • vecMulVec k k) *
        (F + s • vecMulVec (c • r) n) =
      vecMulVec e₂ (b+(s*h) • n) := by
  have z : k ⬝ᵥ (c • r) = 0 := by rw [dotProduct_smul,ort,smul_zero]
  rw [mulVec_transpose] at phase
  have a := congrArg (fun u => s • vecMulVec u n) wave
  simp only [add_vecMulVec,smul_vecMulVec,smul_add,smul_smul] at a
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,
    mul_vecMulVec,Matrix.smul_mul,vecMulVec_mul,phase,Matrix.smul_mul,Matrix.mul_smul,
    vecMulVec_mul_vecMulVec,z,zero_smul,vecMulVec_zero,smul_zero,smul_zero,add_zero,
    vecMulVec_add,vecMulVec_smul,← base,← a]
  abel

/-- The balance `F₂ + L F = e₂ ⊗ b` after a rank-one wave polarized along `k^⊥ = rot k`, with
explicit pressure coefficient. Assume `F₂ + L F = e₂ ⊗ b` (`base`), `Fᵀ k = n` (`phase`),
`k · k > 0`, and `R₂ + L k^⊥ = -β e₂` (`bg`), together with the flux equation
`c₂ (k · k) + 2 c₁ (k^⊥ · V) = B k₀` (`h`) and `q = B k₁ - 2 c₁ (k · V)` (`hq`). Then for every
real `s` and `c`,
`(F₂ + s (c₂ k^⊥ + 2 c₁ V + c R₂) ⊗ n) + (L + s (q / (k · k)) k ⊗ k) (F + s (c k^⊥) ⊗ n)
= e₂ ⊗ (b + s (B - β c) n)`.
Here `k, n, b, R₂, V` are arbitrary vectors and `c₁, c₂, B, β, q` arbitrary reals subject only
to the displayed hypotheses. Intended reading (not part of the statement): `R₂` is the
acceleration of `r = k^⊥` and `V` its velocity, and `c, c₁, c₂` are an amplitude and its first
two time derivatives, so that `c₂ k^⊥ + 2 c₁ V + c R₂` is the Leibniz expansion of the second
derivative of `c k^⊥`; `q / (k · k)` is then the coefficient of the pressure correction
`k ⊗ k`. -/
theorem principal (F F₂ L : Mat) (k n b R₂ V : Vec)
    (s c c₁ c₂ B β q : ℝ)
    (base : F₂ + L*F = vecMulVec e₂ b)
    (phase : Fᵀ *ᵥ k = n)
    (bg : R₂ + L *ᵥ rot k = (-β) • e₂)
    (p : 0 < k ⬝ᵥ k)
    (h : c₂ * (k ⬝ᵥ k) + 2*c₁*(rot k ⬝ᵥ V) = B * k 0)
    (hq : q = B * k 1 - 2*c₁*(k ⬝ᵥ V)) :
    (F₂ + s • vecMulVec (c₂ • rot k + (2*c₁) • V + c • R₂) n) +
      (L + (s*(q / (k ⬝ᵥ k))) • vecMulVec k k) *
        (F + s • vecMulVec (c • rot k) n) =
      vecMulVec e₂ (b+(s*(B-β*c)) • n) := by
  apply curvature_update _ _ _ _ _ _ _ _ _ _ _ _ base phase (normal_rot k)
  have e := flux_split k V c₁ c₂ B q p h hq
  rw [mulVec_smul]
  calc
    _ = (c₂ • rot k + (2*c₁) • V + (q / (k ⬝ᵥ k)) • k) +
        c • (R₂ + L *ᵥ rot k) := by rw [smul_add]; abel
    _ = _ := by rw [e,bg]; module

end
end BoussinesqWholePlane.Wave
