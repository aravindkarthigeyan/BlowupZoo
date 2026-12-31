/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib
import PDE.Analysis.Topology.Continuity

/-! # The quadratic fixed-point lemma behind the determinant correction

This module solves the quadratic fixed-point equation `z = y + T z z` in a real Banach space
`E`, where `T : E →L[ℝ] E →L[ℝ] E` is a bounded bilinear map and `y` is small. The solution is
obtained by the contraction mapping principle on the closed ball of radius `2‖y‖`, and it
differs from `y` only at second order.

The statement is purely abstract: nothing here refers to the Boussinesq equations. Its only
use in the library is in `restore_area` (`BoussinesqWholePlane.Proof.Determinant`), where `y`
is a perturbation tangent to the constraint `det = 1`, `T z z` is the correction that cancels
the quadratic part `det (D z)` of the determinant, and the fixed point `z` is a perturbation
for which the determinant is exactly `1` again.

## Main results

* `quadratic_repair`: if `‖T‖ * ‖y‖ ≤ 1/8` then there is `z` with `z = y + T z z`,
  `‖z‖ ≤ 2‖y‖` and `‖z - y‖ ≤ 4‖T‖‖y‖²`.
-/
namespace BoussinesqWholePlane
open Metric Set
open scoped NNReal

/-- Quadratic fixed point with a second-order error bound. Let `E` be a real Banach space,
`T : E →L[ℝ] E →L[ℝ] E` a bounded bilinear map (with its operator norm `‖T‖`) and `y : E`
with `‖T‖ * ‖y‖ ≤ 1/8`. Then there exists `z : E` solving `z = y + T z z` such that
`‖z‖ ≤ 2‖y‖` and `‖z - y‖ ≤ 4‖T‖‖y‖²`. The first two properties are the PDEAtlas
theorem `exists_fixedPoint_norm_le_two_mul` for the map `x ↦ y + T x x`; the last bound is added
here; uniqueness of `z` is not asserted. It is the analytic input of `restore_area`, which corrects
a tangent perturbation `y` to one satisfying the determinant constraint exactly. -/
theorem quadratic_repair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E →L[ℝ] E) (y : E) (h : ‖T‖*‖y‖ ≤ 1/8) :
    ∃ z, z = y + T z z ∧ ‖z‖ ≤ 2*‖y‖ ∧ ‖z-y‖ ≤ 4*‖T‖*‖y‖^2 := by
  obtain ⟨z,e,hz⟩ := PDE.Analysis.exists_fixedPoint_norm_le_two_mul (fun x => y+T x x) ‖y‖ ‖T‖
    (norm_nonneg y) (norm_nonneg T) (by linarith)
    (fun x => (norm_add_le _ _).trans
      (add_le_add_right ((T.le_opNorm₂ x x).trans_eq (by ring)) _))
    (fun x w => by
      have s : (y+T x x)-(y+T w w) = T (x-w) x + T w (x-w) := by
        simp only [map_sub,sub_apply]; abel
      rw [s]
      apply (norm_add_le _ _).trans
      apply (add_le_add (T.le_opNorm₂ _ _) (T.le_opNorm₂ _ _)).trans_eq
      ring)
  change y+T z z = z at e
  refine ⟨z,e.symm,hz,?_⟩
  rw [show z-y = T z z from sub_eq_iff_eq_add'.mpr e.symm]
  apply (T.le_opNorm₂ _ _).trans
  calc
    _ ≤ ‖T‖*(2*‖y‖)*(2*‖y‖) := by gcongr
    _ = _ := by ring

end BoussinesqWholePlane
