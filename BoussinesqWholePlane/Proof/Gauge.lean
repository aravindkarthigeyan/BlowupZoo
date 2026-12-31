/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Determinant

/-!
# Pressure gauge for the area-restoring correction

Pointwise linear algebra, in `2 × 2` real matrices (`Mat`) and vectors of `ℝ²` (`Vec`), for the
momentum residual of a Lagrangian correction step in which the pressure is updated together with
the displacement. Here `F` stands for the deformation gradient in labels, `E = DZ` for the gradient
of the corrected displacement `Z`, and `F + E` for the new deformation gradient, assumed to have
determinant `1` (the conclusion of `restore_area` in `Proof/Determinant.lean` has this form, but
that theorem is not invoked here; the determinant condition is a hypothesis). A label gradient `w`
is turned into a physical gradient by the inverse transpose, which for determinant `1` is the
cofactor matrix: `w ↦ (F + E).adjugateᵀ w`.

The material pressure is updated by π + g · Z using the **repaired**
displacement Z. The pulled-back gradient increment is independent of g.

These are algebraic identities only: the interpretation of the letters as derivatives of fields
is not part of the statements, and no hypothesis relates `E` to `Z` or `L` to `g`. The types `Mat`
and `Vec` are defined in `Proof/Determinant.lean`. `repaired_residual` is the counterpart of
`newton_identity` (same file) for a pressure update that uses the full corrected displacement, so
that the old pressure gradient `g` drops out. `Proof/Overview.lean` lists it among the
supplementary localization estimates.

## Main results

* `frame_inverse`: for `det F = 1`, `F.adjugateᵀ` is a left inverse of `Fᵀ` on vectors.
* `pressure_gauge`: the physical gradient of the updated pressure is the old gradient `g` plus a
  term that does not involve `g`.
* `repaired_residual`: the momentum residual after the determinant and gauge repair, written in
  terms of `Z - Y`, `C - B` and the product `Eᵀ Q`.
-/
namespace BoussinesqWholePlane
open Matrix

/-- For a real `2 × 2` matrix `F` with `det F = 1` and any vector `v`, `F.adjugateᵀ (Fᵀ v) = v`:
the transposed adjugate (cofactor matrix) is a left inverse of the transpose. With `F` a
deformation gradient this says that pulling a gradient back to labels by `Fᵀ` and pushing it
forward again by the cofactor matrix returns the original gradient. -/
theorem frame_inverse (F : Mat) (h : F.det = 1) (v : Vec) :
    F.adjugateᵀ *ᵥ (Fᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, mul_adjugate, h, one_smul, transpose_one, one_mulVec]

/-- Gauge identity for the pressure update. For real `2 × 2` matrices `F`, `E`, `L` with
`det (F + E) = 1` and vectors `Z`, `g`, `P`,
`(F + E).adjugateᵀ (Fᵀ g + P + Fᵀ (L Z) + Eᵀ g) = g + (F + E).adjugateᵀ (P + Fᵀ (L Z))`,
because the two terms containing `g` combine to `(F + E)ᵀ g`, which `frame_inverse` inverts.

P is Dπ, L the pulled-back Hessian, E = DZ, and g the old physical
pressure gradient in labels. The last two summands inside the parentheses
on the left together represent D(g · Z). -/
theorem pressure_gauge (F E L : Mat) (Z g P : Vec) (h : (F+E).det = 1) :
    (F+E).adjugateᵀ *ᵥ
      (Fᵀ *ᵥ g + P + Fᵀ *ᵥ (L *ᵥ Z) + Eᵀ *ᵥ g) =
    g + (F+E).adjugateᵀ *ᵥ (P + Fᵀ *ᵥ (L *ᵥ Z)) := by
  have h₁ : Fᵀ *ᵥ g + P + Fᵀ *ᵥ (L *ᵥ Z) + Eᵀ *ᵥ g =
      (F+E)ᵀ *ᵥ g + (P + Fᵀ *ᵥ (L *ᵥ Z)) := by
    rw [transpose_add, add_mulVec]
    abel
  rw [h₁, mulVec_add, frame_inverse _ h]

/-- The momentum residual after simultaneous determinant and gauge repair.
A is the old residual, B and C are the accelerations of Y and Z. The
linear pressure increment Q satisfies Fᵀ Q = P + Fᵀ L Y.
Only differences Z−Y, C−B and a product of small quantities remain.

Precisely: for real `2 × 2` matrices `F`, `E`, `L` and vectors `A`, `B`, `C`, `Y`, `Z`, `P`, `Q`,
assume `det (F + E) = 1`, `Fᵀ Q = P + Fᵀ (L Y)` and the linearized equation `A + B + Q = 0`. Then
`A + C + (F + E).adjugateᵀ (P + Fᵀ (L Z)) = C - B + (F + E).adjugateᵀ (Fᵀ (L (Z - Y)) - Eᵀ Q)`.
The pressure term on the left is the summand not containing `g` on the right of `pressure_gauge`;
on the right, `Eᵀ Q` is the product of the two increments `E` and `Q`. -/
theorem repaired_residual (F E L : Mat) (A B C Y Z P Q : Vec)
    (h : (F+E).det = 1)
    (hq : Fᵀ *ᵥ Q = P + Fᵀ *ᵥ (L *ᵥ Y))
    (hl : A + B + Q = 0) :
    A + C + (F+E).adjugateᵀ *ᵥ (P + Fᵀ *ᵥ (L *ᵥ Z)) =
    C - B + (F+E).adjugateᵀ *ᵥ (Fᵀ *ᵥ (L *ᵥ (Z-Y)) - Eᵀ *ᵥ Q) := by
  have h₁ : P + Fᵀ *ᵥ (L *ᵥ Z) =
      (F+E)ᵀ *ᵥ Q + (Fᵀ *ᵥ (L *ᵥ (Z-Y)) - Eᵀ *ᵥ Q) := by
    rw [transpose_add, add_mulVec, hq, mulVec_sub L, mulVec_sub]
    abel
  rw [h₁, mulVec_add, frame_inverse _ h]
  have h₂ : A + C + Q = C - B := by
    calc
      _ = C - B + (A + B + Q) := by abel
      _ = _ := by rw [hl, add_zero]
  rw [← add_assoc, h₂]

end BoussinesqWholePlane
