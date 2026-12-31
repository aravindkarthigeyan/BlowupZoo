/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Piola

/-!
# Algebra of one pressure-free Newton correction in label coordinates

On the label plane `ℝ × ℝ` (scalar fields `S`, pairs of them `V`, with `div`, `grad`, `jac`,
`tangent`, `coflux`, `flux` as in `BoussinesqWholePlane.Proof.Piola`) a map `X` with Jacobian
determinant `J = jac X` is corrected
to `X + Z`, where `Z = DX · W` (`tangent X W`) is the push-forward of a label-space field `W`.
This module records the two exact algebraic identities behind such a step; no estimates are
proved here.

* Area: if `div W = 1 - J`, the new determinant defect `1 - jac (X + Z)` is again a divergence,
  namely of the field `repair X W`, which is quadratic in the pair `(1 - J, W)`. In the coupled
  form `W` is split as `R + W` with `div R = 1 - J` and `W` solenoidal.
* Momentum: for a covector field `H` (representing acceleration minus buoyancy) with increment
  `B`, if the linearized equation `(DX)ᵀ H + (DX)ᵀ B - (DH)ᵀ Z = ∇q` holds, then the updated
  pulled-back covector `(D(X + Z))ᵀ (H + B)` is a gradient plus the quadratic term `(DZ)ᵀ B`.
  Everything is stated modulo gradients, so no pressure is estimated.

The fields `X`, `W`, `R`, `H`, `Z` are assumed smooth where derivatives of sums or products are
expanded (`Good`: both components `C^∞`); the increment `B` and the potential `q` are arbitrary.

## Main definitions

* `repair`: the flux `(1 - jac X) W - flux (DX · W)` whose divergence is the next defect.
* `pair`: the pointwise pairing `H · Z`.
* `pull`: the transpose-Jacobian action `(DX)ᵀ H`.

## Main results

* `area_update`: `div (repair X W) = 1 - jac (X + DX · W)` when `div W = 1 - jac X`.
* `grad_pair`: `∇(H · Z) = (DH)ᵀ Z + (DZ)ᵀ H`.
* `momentum_update`: the momentum identity described above.
* `coupled_update`: both updates for `Z = DX · (R + W)`.
-/
namespace BoussinesqWholePlane.Label
noncomputable section
variable {X Z W R H : V}

/-- Flux of the next determinant defect: the vector field
`(1 - jac X) W - flux (DX · W)`, where `DX · W = tangent X W` and
`flux Z = (Z₁ ∂_y Z₂, -Z₁ ∂_x Z₂)` has divergence `jac Z`. By `area_update`, if
`div W = 1 - jac X` its divergence is the defect `1 - jac (X + DX · W)` of the corrected map. -/
def repair (X W : V) : V :=
  ((1-jac X) * W.1,(1-jac X) * W.2) - flux (tangent X W)

/-- Rewriting of the defect flux with the cofactor field: for all `X`, `W` (no regularity needed)
`repair X W = W - coflux X (DX · W) - flux (DX · W)`, because `coflux X (DX · W) = (jac X) W`. -/
theorem repair_eq (X W : V) :
    repair X W = W - coflux X (tangent X W) - flux (tangent X W) := by
  unfold repair
  rw [coflux_tangent]
  simp only [sub_mul,one_mul]
  rfl

/-- The divergence is additive under subtraction: `div (X - Z) = div X - div Z` for vector
fields `X`, `Z` with smooth components. -/
theorem div_sub (x : Good X) (z : Good Z) : div (X-Z) = div X - div Z := by
  unfold div dx dy
  simp only [Prod.fst_sub,Prod.snd_sub,d_sub _ x.1 z.1,d_sub _ x.2 z.2]
  ring

/-- Determinant update. For smooth `X` and `W` with `div W = 1 - jac X`, the defect of the
corrected map `X + DX · W` is in divergence form: `div (repair X W) = 1 - jac (X + DX · W)`.
The proof combines the Piola expansion of `jac (X + Z)` with `div (flux Z) = jac Z`. -/
theorem area_update (x : Good X) (w : Good W) (lin : div W = 1 - jac X) :
    div (repair X W) = 1 - jac (X + tangent X W) := by
  have z := tangent_reg x w
  have c : Good (coflux X (tangent X W)) :=
    ⟨((d_reg _ x.2).mul z.1).sub ((d_reg _ x.1).mul z.2),
     ((d_reg _ x.1).mul z.2).sub ((d_reg _ x.2).mul z.1)⟩
  have s : Good (W - coflux X (tangent X W)) := ⟨w.1.sub c.1,w.2.sub c.2⟩
  have f : Good (flux (tangent X W)) :=
    ⟨z.1.mul (d_reg _ z.2),(z.1.mul (d_reg _ z.2)).neg⟩
  rw [repair_eq,div_sub s f,div_sub w c,div_flux z,piola x z,lin]
  ring

/-- Pointwise Euclidean pairing of two vector fields: `pair H Z = H₁ Z₁ + H₂ Z₂`, a scalar
field on the label plane. -/
def pair (H Z : V) : S := H.1 * Z.1 + H.2 * Z.2
/-- Pointwise action of the transposed Jacobian matrix of `X` on the field `H`:
`pull X H = (DX)ᵀ H = (∂_x X₁ H₁ + ∂_x X₂ H₂, ∂_y X₁ H₁ + ∂_y X₂ H₂)`. Both fields are evaluated
at the same label; `H` is not composed with `X`. -/
def pull (X H : V) : V := (dx X.1 * H.1 + dx X.2 * H.2, dy X.1 * H.1 + dy X.2 * H.2)

/-- Product rule for the gradient of a pairing: for smooth `H`, `Z`,
`∇(H · Z) = (DH)ᵀ Z + (DZ)ᵀ H`, that is `grad (pair H Z) = pull H Z + pull Z H`. -/
theorem grad_pair (h : Good H) (z : Good Z) :
    grad (pair H Z) = pull H Z + pull Z H := by
  unfold grad pair pull dx dy
  simp only [d_add _ (mul_reg h.1 z.1) (mul_reg h.2 z.2),d_mul _ h.1 z.1,d_mul _ h.2 z.2]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

/-- Momentum update. Let `X`, `H`, `Z` be smooth, and let `B` be a vector field and `q` a scalar
field (no regularity assumed) solving the linearized equation modulo a gradient,
`(DX)ᵀ H + (DX)ᵀ B - (DH)ᵀ Z = ∇q`. Then the updated pulled-back covector satisfies
`(D(X + Z))ᵀ (H + B) = ∇q + ∇(H · Z) + (DZ)ᵀ B`: it is a gradient plus a term quadratic in the
corrections `(Z, B)`. -/
theorem momentum_update (x : Good X) (h : Good H) (z : Good Z) (B : V) (q : S)
    (lin : pull X H + pull X B - pull H Z = grad q) :
    pull (X + Z) (H + B) = grad q + grad (pair H Z) + pull Z B := by
  rw [← lin,grad_pair h z]
  unfold pull dx dy
  simp only [Prod.fst_add,Prod.snd_add,d_add _ x.1 z.1,d_add _ x.2 z.2]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring

/-- Coupled area and momentum update. Let `X`, `H`, `R`, `W` be smooth with `div R = 1 - jac X`
and `div W = 0`, put `Z = DX · (R + W)`, and let `B`, `q` satisfy
`(DX)ᵀ H + (DX)ᵀ B - (DH)ᵀ Z = ∇q`. Then simultaneously
`div (repair X (R + W)) = 1 - jac (X + Z)` and
`(D(X + Z))ᵀ (H + B) = ∇q + ∇(H · Z) + (DZ)ᵀ B`; this is `area_update` and `momentum_update`
applied to the same displacement `Z`. -/
theorem coupled_update (x : Good X) (h : Good H) (r : Good R) (w : Good W)
    (de : div R = 1 - jac X) (sol : div W = 0) (B : V) (q : S)
    (lin : pull X H + pull X B - pull H (tangent X (R+W)) = grad q) :
    let Z := tangent X (R+W)
    div (repair X (R+W)) = 1 - jac (X+Z) ∧
    pull (X+Z) (H+B) = grad q + grad (pair H Z) + pull Z B := by
  have a : Good (R+W) := ⟨r.1.add w.1,r.2.add w.2⟩
  refine ⟨area_update x a ?_,momentum_update x h (tangent_reg x a) B q lin⟩
  rw [← de,← add_zero (div R),← sol]
  unfold div dx dy
  simp only [Prod.fst_add,Prod.snd_add,d_add _ r.1 w.1,d_add _ r.2 w.2]
  ring

end
end BoussinesqWholePlane.Label
