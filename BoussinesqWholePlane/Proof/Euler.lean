/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Tone

/-!
# Physical gradients of one inserted wave and an admissible covector ray

This module carries out the pointwise algebra that turns the material (Lagrangian) quantities of
the construction into physical (Eulerian) ones, and prepares the scalar data of one oscillation.

Conventions. A 2×2 matrix `Quad R` is stored by rows; `pair` is the dot product, `times` the
matrix-vector product, `turn` the transpose, `cof` the adjugate (the inverse when `det = 1`),
`outer u v = u ⊗ v`, and `perp x = (-x₂, x₁)`, written `x^⊥` below. Norms on `ℝ × ℝ` and on
matrices are sup norms (largest absolute entry), while `sq x = x · x` is the squared Euclidean
length. Along a material path with deformation gradient `F = I + D X`, net acceleration
`H = X_tt - θ e₂`, `C = D H` and a material frequency `n`, the companion's notation is
`ℓ = n^⊥`, `k = F⁻ᵀ n`, `w = k^⊥ = F ℓ`, `β = -(∇θ · ℓ)`, `M = F_t F⁻¹` (velocity gradient),
`g = F⁻ᵀ ∇θ` (temperature gradient) and `Q = C F⁻¹` (negative pressure Hessian).

## Main definitions

* `spatial`, `covec`: the matrix `D · adj F` and the covector `(adj F)ᵀ n`.
* `aligned`: symmetry of `C · adj F`.
* `Scene`, `Scene.TrueAt`: the derivatives of a path at one label and time, and the algebraic
  identities they satisfy on an exact solution; `scene`, `atPath`, `Signal.atStar` evaluate fields.
* `Kick`, `Kick.Matches`, `Kick.Update`, `Kick.main`: the amplitudes of one wave at a particle
  and the principal formulas for the updated `F`, `M`, `Q`, `g`.
* `Lower`: a one-sided bound `F ≥ -H` on a quadratic form.
* `Scene.Size`, `Scene.Gap`, `Scene.Close`: sizes and distances of scenes.
* `Admission`, `Admission.ray`, `Admission.beam`: the admission hypotheses for one wave and the
  covector ray `k(t)` they provide at every label.

## Main results

* `Exact.aligned`: `Q` is symmetric on an exact material solution.
* `Kick.principal`, `Resonance.update`, `Ingredients.update`: the principal physical gradients
  `M_* = M + z c' w ⊗ k`, `g_* = g + z h B k`, `Q_* = Q + z α k ⊗ k` of an inserted wave.
* `Kick.Update.velocity`, `Kick.Update.heat`, `Kick.Update.pressure`, `Kick.Update.deformation`,
  `Kick.Update.lower`: the sizes of these changes and the lower bound for `Q_*`.
* `Signal.Arrival.close`, `Signal.admissible_of_lower`: comparison of the inserted exact solution
  with the principal scene, and a criterion for admissibility of a signal.
* `Admission.prepare`: existence of a resonant, controlled beam of covector rays.

Companion: "The material equations" (p. 9), "Why the linearization has a useful sign" (p. 11),
"A covector on the entire time interval" (p. 25), "From the scalar inverse to a vector
displacement" (p. 30), "The principal physical gradients" (p. 33) and "Making the frequency
choice" (p. 35).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section
variable {R : Type*} [CommRing R]

/-- For 2×2 matrices over a commutative ring, stored by rows, `spatial F D = D · adj F`, where
`cof F` is the adjugate. When `det F = 1` this is `D F⁻¹`: if `F` is the deformation gradient and
`D` the derivative of a quantity in the material label, it is the derivative of that quantity in the
physical position. -/
def spatial (F D : Quad R) := product D (cof F)
/-- `covec F n = (adj F)ᵀ n`, which is `F⁻ᵀ n` when `det F = 1`: the physical covector obtained by
transporting the material covector `n` with the deformation gradient `F`. -/
def covec (F : Quad R) (n : Duo R) := times (turn (cof F)) n

/-- For every 2×2 matrix `F` and vector `n` over a commutative ring, `F n^⊥ = (covec F n)^⊥`, where
`perp x = (-x₂, x₁)`. No determinant hypothesis is needed. -/
lemma branch_perp (F : Quad R) (n : Duo R) : times F (perp n) = perp (covec F n) := by
  apply Prod.ext <;> simp only [covec,times,perp,pair,turn,cof] <;> ring

/-- The transpose `turn F` has the same determinant as `F`. -/
lemma det_turn (F : Quad R) : det (turn F) = det F := by simp only [det,turn]; ring
/-- Transpose and adjugate commute: `(adj F)ᵀ = adj (Fᵀ)`; this holds by definition. -/
lemma turn_cof (F : Quad R) : turn (cof F) = cof (turn F) := rfl

/-- If `det F = 1` then `Fᵀ (covec F n) = n`. -/
lemma covec_pull {F : Quad R} (q : det F = 1) (n : Duo R) :
    times (turn F) (covec F n) = n := by rw [covec,turn_cof,times_cof,det_turn,q,one_byScalar]

/-- If `det F = 1` then `covec F (Fᵀ n) = n`. -/
lemma covec_push {F : Quad R} (q : det F = 1) (n : Duo R) :
    covec F (times (turn F) n) = n := by rw [covec,turn_cof,cof_times,det_turn,q,one_byScalar]

/-- If `det F = 1` then `(spatial F D) (F x) = D x`: the matrix `D · adj F` acts on the
pushed-forward vector `F x` as `D` acts on `x`. -/
lemma spatial_apply {F : Quad R} (q : det F = 1) (D : Quad R) (x : Duo R) :
    times (spatial F D) (times F x) = times D x := by
  rw [spatial,times_product,cof_times,q,one_byScalar]

/-- If `det F = 1` then `(covec F x) · (F y) = x · y`: transport preserves the pairing of a covector
with a vector. -/
lemma pull_pair {F : Quad R} (q : det F = 1) (x y : Duo R) :
    pair (covec F x) (times F y) = pair x y := by
  rw [pair_comm, times_pair,covec_pull q,pair_comm]

/-- Adding the rank-one matrix `c (F n^⊥) ⊗ n` to `F` does not change the determinant, for every
scalar `c` in a commutative ring. -/
lemma det_shear (F : Quad R) (n : Duo R) (c : R) :
    det (F + outer (byScalar c (times F (perp n))) n) = det F := by
  simp only [times,perp,pair,det,outer,byScalar,Prod.fst_add,Prod.snd_add]
  ring

/-- The adjugate of the sheared matrix `F + c (F n^⊥) ⊗ n` is `adj F - c n^⊥ ⊗ (covec F n)`. -/
lemma shear_cof (F : Quad R) (n : Duo R) (c : R) :
    cof (F + outer (byScalar c (times F (perp n))) n) =
      cof F - outer (byScalar c (perp n)) (covec F n) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [times,perp,pair,cof,turn,covec,outer,byScalar,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub] <;> ring

/-- The transpose of `x ⊗ y` is `y ⊗ x`. -/
lemma outer_turn (x y : Duo R) : turn (outer x y) = outer y x := by
  apply Prod.ext <;> apply Prod.ext <;> simp only [outer,turn] <;> ring

/-- Covector transport under a shear:
`covec (F + c (F n^⊥) ⊗ n) (x + h n) = covec F x + (h - (x · n^⊥) c) covec F n`, for all scalars
`c`, `h` in a commutative ring. -/
lemma shear_covec (F : Quad R) (n x : Duo R) (c h : R) :
    covec (F + outer (byScalar c (times F (perp n))) n) (x + byScalar h n) =
      covec F x + byScalar (h - pair x (perp n)*c) (covec F n) := by
  rw [covec,shear_cof,turn_sub,sub_times,times_add,times_byScalar,outer_turn,
    times_outer,byScalar_pair,pair_plus,pair_byScalar,perp_pair,mul_zero,add_zero,
    pair_comm (perp n),mul_comm c,sub_byScalar,covec,covec]
  abel

/-- The sheared matrix `F + c (F n^⊥) ⊗ n` transports the shear covector `n` exactly as `F` does:
`covec (F + c (F n^⊥) ⊗ n) n = covec F n`. -/
lemma own_covec (F : Quad R) (n : Duo R) (c : R) :
    covec (F + outer (byScalar c (times F (perp n))) n) n = covec F n := by
  rw [covec,shear_cof,turn_sub,sub_times,outer_turn,
    times_outer,byScalar_pair,perp_pair,mul_zero,zero_byScalar,sub_zero];rfl

end

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section
variable {R : Type*} [CommRing R]

/-- Spatial matrix under a shear:
`spatial (F + c (F n^⊥) ⊗ n) (D + v ⊗ n) = spatial F D + (v - c D n^⊥) ⊗ covec F n`, for all
matrices `F`, `D`, vectors `n`, `v` and scalars `c` in a commutative ring. -/
lemma shear_spatial (F D : Quad R) (n v : Duo R) (c : R) :
    spatial (F + outer (byScalar c (times F (perp n))) n) (D + outer v n) =
      spatial F D + outer (v - byScalar c (times D (perp n))) (covec F n) := by
  have h (x : Duo R) (a : R) := shear_covec F n x c a
  apply Prod.ext
  · have t := h D.1 v.1
    rw [mul_comm _ c] at t
    exact t
  have t := h D.2 v.2
  rw [mul_comm _ c] at t
  exact t

/-- Principal temperature gradient. If `-(x · n^⊥) c = h (b - 1)` then for every `z`,
`covec (F + z c (F n^⊥) ⊗ n) (x + z h n) = covec F x + z h b (covec F n)`: the transported gradient
changes by `z h b` times the covector `covec F n`. -/
lemma heat_identity {F : Quad R} {x n : Duo R} {c h b : R}
    (i : -pair x (perp n)*c = h*(b-1)) (z : R) :
    covec (F + outer (byScalar z (byScalar c (times F (perp n)))) n)
      (x + byScalar (z*h) n) =
      covec F x + byScalar (z*(h*b)) (covec F n) := by
  rw [byScalar_mul,shear_covec]
  have u : z*h - pair x (perp n)*(z*c) = z*(h*b) := by linear_combination z*i
  rw [u]

/-- Principal velocity gradient. Let `J = (F, V, L)` be a matrix jet, `a = (a₀, a₁, a₂)` a scalar
jet and `Y = jetBy a (arm J n^⊥)` the Leibniz jet of `a₀ F n^⊥`. Then for every `z`,
`spatial (F + z Y₀ ⊗ n) (V + z Y₁ ⊗ n) = spatial F V + z a₁ k^⊥ ⊗ k` with `k = covec F n`: only the
term carrying the derivative `a₁` of the amplitude survives. -/
lemma velocity_identity (J : Triple (Quad R)) (a : Triple R) (n : Duo R) (z : R) :
    spatial (J.1 + outer (byScalar z (jetBy a (arm J (perp n))).1) n)
      (J.2.1 + outer (byScalar z (jetBy a (arm J (perp n))).2.1) n) =
    spatial J.1 J.2.1 + outer (byScalar (z*a.2.1) (perp (covec J.1 n))) (covec J.1 n) := by
  rw [jetBy_d]
  change spatial (J.1 + outer (byScalar z (byScalar a.1 (times J.1 (perp n)))) n)
    (J.2.1 + outer (byScalar z (byScalar a.2.1 (times J.1 (perp n)) +
      byScalar a.1 (times J.2.1 (perp n)))) n) = _
  rw [byScalar_mul,shear_spatial,byScalar_add,byScalar_mul,byScalar_mul,
    add_sub_cancel_right,branch_perp]

/-- Principal pressure matrix. If `v - c C n^⊥ = α (covec F n)` then for every `z`,
`spatial (F + z c (F n^⊥) ⊗ n) (C + z v ⊗ n) = spatial F C + z α k ⊗ k` with `k = covec F n`. -/
lemma stress_identity {F C : Quad R} {n v : Duo R} {c α : R}
    (q : v - byScalar c (times C (perp n)) = byScalar α (covec F n)) (z : R) :
    spatial (F + outer (byScalar z (byScalar c (times F (perp n)))) n)
      (C + outer (byScalar z v) n) =
    spatial F C + outer (byScalar (z*α) (covec F n)) (covec F n) := by
  rw [byScalar_mul,shear_spatial,←byScalar_mul,←byScalar_sub,q,byScalar_mul]

/-- `aligned F C` says that the matrix `spatial F C = C · adj F` is symmetric (its two off-diagonal
entries agree). For `F` the deformation gradient and `C` the label gradient of the net acceleration
this is the symmetry `Q = Qᵀ` of the negative pressure Hessian. -/
def aligned (F C : Quad R) := (spatial F C).2.1 = (spatial F C).1.2

/-- If `C · adj F` is symmetric then `Cᵀ F v = Fᵀ C v` for every vector `v`, i.e. `Fᵀ C` is
symmetric. -/
lemma aligned.pair {F C : Quad R} (h : aligned F C) (v : Duo R) :
    times (turn C) (times F v) = times (turn F) (times C v) := by
  simp only [aligned,spatial,cof,product,times,Fiber.pair,turn] at h
  apply Prod.ext <;> simp only [times,Fiber.pair,turn]
  · linear_combination v.2*h
  linear_combination -v.1*h

/-- If `C · adj F` is symmetric and `det F = 1`, then `covec F (Fᵀ v - Cᵀ (c F l)) = v - c C l` for
all vectors `v`, `l` and scalars `c`: applying `F⁻ᵀ` to a traction replaces `Cᵀ F` by `C`. -/
lemma aligned.lift {F C : Quad R} (h : aligned F C) (q : det F = 1)
    {v l : Duo R} {c : R} :
    covec F (times (turn F) v - times (turn C) (byScalar c (times F l))) =
      v - byScalar c (times C l) := by
  rw [times_byScalar,h.pair,←times_byScalar,←times_sub,covec_push q]

end

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

section
variable {R : Type*} [CommRing R]

/-- Physical form of the traction identity. Let `J = (F, V, L)` with `C · adj F` symmetric and
`det F = 1`, and let `Y = jetBy a (arm J n^⊥)`. If the traction `Fᵀ (Y₂ - (0, h)) - Cᵀ Y₀` equals
`α n`, then `Y₂ - (0, h) - a₀ C n^⊥ = α (covec F n)`. -/
lemma traction_lift {J : Triple (Quad R)} {C : Quad R} {n : Duo R} {h α : R}
    {a : Triple R} (e : aligned J.1 C) (p : det J.1 = 1)
    (q : traction J.1 C h (jetBy a (arm J (perp n))) = byScalar α n) :
    (jetBy a (arm J (perp n))).2.2 - (0,h) - byScalar a.1 (times C (perp n)) =
      byScalar α (covec J.1 n) := by
  rw [←e.lift p]
  have y := congrArg (covec J.1) q
  rw [covec,covec,times_byScalar] at y
  exact y

/-- Formula for the signed pressure coefficient. Let `W` be a vector jet with `W₀ = k^⊥` and
`W₂ - g = (0, -b)`, let `a` be a scalar jet with `b a₀ = h (B - 1)`, and suppose
`(jetBy a W)₂ - (0, h) - a₀ g = α k`. Then `-(k · k) α = h B k₂ - 2 a₁ (k · W₁)`; it is the dot
product of the hypothesis with `k`. -/
lemma force_identity {W : Triple (Duo R)} {k g : Duo R} {b α B h : R} {a : Triple R}
    (w : W.1 = perp k) (d : W.2.2 - g = (0,-b)) (i : b*a.1 = h*(B-1))
    (q : (jetBy a W).2.2 - (0,h) - byScalar a.1 g = byScalar α k) :
    -(pair k k*α) = (h*B)*k.2 - 2*a.2.1*pair k W.2.1 := by
  have j := congrArg (pair k) q
  rw [jetBy_dd,pair_minus,pair_minus,pair_plus,pair_plus,pair_byScalar,pair_byScalar,
    pair_byScalar,pair_byScalar,pair_byScalar,w,pair_perp,
    sub_eq_iff_eq_add.mp d,pair_plus] at j
  have m : pair k (0,h) = k.2*h := by simp [pair]
  have s : pair k (0,-b) = k.2*(-b) := by simp [pair]
  rw [m,s] at j
  linear_combination j + k.2*i

/-- If `det F = 1` then `G n^⊥ = (spatial F G) (covec F n)^⊥` for every matrix `G`. -/
lemma covec_velocity {F G : Quad R} {n : Duo R} (h : det F = 1) :
    times G (perp n) = times (spatial F G) (perp (covec F n)) := by
  rw [←branch_perp,spatial_apply h]

/-- If `det F = 1` and `L - C = (0, x)` (first row zero, second row `x`), then
`(F n^⊥) · (L n^⊥) + (-(x · n^⊥)) k₁ = k^⊥ · (spatial F C) k^⊥`, where `k = covec F n`. -/
lemma covec_curvature {F L C : Quad R} {x n : Duo R}
    (h : det F = 1) (d : L-C = (0,x)) :
    pair (times F (perp n)) (times L (perp n)) +
        (-pair x (perp n))*(covec F n).1 =
      pair (perp (covec F n)) (times (spatial F C) (perp (covec F n))) := by
  rw [←branch_perp,spatial_apply h,sub_eq_iff_eq_add.mp d,add_times,pair_plus,branch_perp]
  simp only [times,pair,perp,Prod.fst_zero,Prod.snd_zero]
  ring

/-- If `det F = 1` then `-(x · n^⊥) = -(covec F x) · (covec F n)^⊥`: the pitch of a gradient `x`
against `n^⊥` is the same in material and in physical variables. -/
lemma pitch_spatial {F : Quad R} (x n : Duo R) (h : det F = 1) :
    -pair x (perp n) = -pair (covec F x) (perp (covec F n)) := by
  rw [←branch_perp,pull_pair h]

end

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- Curl of a pulled-back field. For vector fields `x`, `y` that are smooth in the label (`Good`),
with `F = frame ι x = I + D x` and label derivatives taken along `ι e₁`, `ι e₂`, the curl
`rot ι (Fᵀ y)` equals the difference `(D y · adj F)₂₁ - (D y · adj F)₁₂` of the off-diagonal entries
of `spatial F (D y)`. -/
lemma twist (ι : Hom Plane P) (a : Good x) (b : Good y) :
    rot ι (times (turn (frame ι x)) y) =
      (spatial (frame ι x) (D ι y)).2.1 - (spatial (frame ι x) (D ι y)).1.2 := by
  have i : Reg (1 : Field P T) := contDiff_const
  have j : Reg (0 : Field P T) := contDiff_const
  have d (v : P) : column v (1 : Field P T) = 0 := col_const _ _
  have e := column_smooth a.x (ι ex)
  have f' := column_smooth a.x (ι ey)
  have g' := column_smooth a.y (ι ex)
  have h' := column_smooth a.y (ι ey)
  simp only [rot,dx,dy,times,turn,frame,spatial,product,cof,pair,unit,D,grad,
    Prod.fst_add,Prod.snd_add,
    col_add _ (reg_mul (reg_add j f') b.x) (reg_mul (reg_add i h') b.y),
    col_add _ (reg_mul (reg_add i e) b.x) (reg_mul (reg_add j g') b.y),
    col_mul _ (reg_add j f') b.x,col_mul _ (reg_add i h') b.y,
    col_mul _ (reg_add i e) b.x,col_mul _ (reg_add j g') b.y,
    col_add _ j f',col_add _ j g',col_add _ i h',col_add _ i e,
    d,col_zero,col_comm (ι ex) (ι ey) a.x,col_comm (ι ex) (ι ey) a.y]
  ring

/-- Symmetry of the negative pressure Hessian. For an exact material solution `X` with temperature
`θ` (`Exact ι Γ ht θ X`) satisfying the bounds `Stored ι r A θ X`, `BodyEnergy ι r B X` and
`Energy ι r K θ`, the matrix `D (net θ X) · adj (frame ι X.1)` is symmetric. It follows from the
vanishing curl of the pulled-back net acceleration `Fᵀ H` (companion, "Why the linearization has a
useful sign"). -/
lemma Exact.aligned (a : Exact ι Γ ht θ X) (q : Stored ι r A θ X)
    (b : BodyEnergy ι r B X) (c : Energy ι r K θ) :
    Fiber.aligned (frame ι X.1) (D ι (net θ X)) := by
  have z := b.net c
  have t := (z.times q.flow.a.turn).rot a.mom
  change rot ι (times (turn (frame ι X.1)) (net θ X)) = 0 at t
  rw [twist ι b.nice.a z.good] at t
  exact sub_eq_zero.mp t

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- If `J.2.2 - C = (0, x)` (`tangent J C x`), then for every `n` the third component of
`branch J n = (F ℓ, F_t ℓ, F_tt ℓ)`, with `ℓ = n^⊥` as a constant field, satisfies
`F_tt ℓ - C ℓ = (0, -pitch x n)`, where `pitch x n = -(x · ℓ)`. -/
lemma tangent.force (v : tangent J C x) (n : Plane) :
    (branch J n).2.2 - times C (perp (face n)) = (0,-pitch x n) := by
  rw [pitch,neg_neg]
  exact v.axis _

omit [NormedSpace ℝ P] in
/-- Physical form of the traction law of a chord. Assume `Sheet Γ ht J C x`, that `C · adj J.1` is
symmetric, and that the tone `chord J C n h a` has the `Shape` for `J.1`, `C`, `n`. With
`Y = jetBy a (branch J n)` and `ℓ = (face n)^⊥`, one has
`net h Y - a₀ C ℓ = α (covec J.1 (face n))`, where `α` is the force field of the chord and
`net h Y = Y₂ - (0, h)`. -/
lemma chord.pressure (q : Sheet Γ ht J C x) (e' : aligned J.1 C)
    (i : (chord J C n h a).Shape Γ ht J.1 C n) :
    net h (jetBy a (branch J n)) - byScalar a.1 (times C (perp (face n))) =
      byScalar (chord J C n h a).force (covec J.1 (face n)) :=
  traction_lift e' q.area i.law

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {n : Plane}
/-- Derivatives of a material solution or trial path at one label and time: the deformation gradient
`F`, its first and second time derivatives `V`, `L`, the matrix `C` and the temperature gradient
`x`. The physical quantities `M`, `Q`, `g`, `k`, ... below are algebraic functions of these. -/
structure Scene where
  /-- Deformation gradient `F = I + D X`; its rows are the label gradients of the components. -/
  F : Quad ℝ
  /-- First time derivative `F_t` of the deformation gradient. -/
  V : Quad ℝ
  /-- Second time derivative `F_tt` of the deformation gradient. -/
  L : Quad ℝ
  /-- For a material path, the label gradient of the net acceleration `X_tt - θ e₂`. -/
  C : Quad ℝ
  /-- Label gradient of the temperature. -/
  x : Plane

namespace Scene
variable (s : Scene)

/-- The matrix jet `(F, V, L)` of the scene. -/
def J := (s.F,s.V,s.L)
/-- Physical velocity gradient `M = V · adj F`. -/
def M := spatial s.F s.V
/-- The matrix `Q = C · adj F`, the negative pressure Hessian in physical variables; a lower bound
for `Q` is an upper bound for the pressure Hessian. -/
def Q := spatial s.F s.C
/-- Physical temperature gradient `g = (adj F)ᵀ x`. -/
def g := covec s.F s.x
/-- Physical covector `k = (adj F)ᵀ n` of the material frequency `n`. -/
def k (n : Plane) := covec s.F n
/-- Moving direction `w = k^⊥`; it equals `F n^⊥` by `branch_perp`. -/
def w (n : Plane) := perp (s.k n)
/-- Pitch `β = -(x · n^⊥)` of the temperature gradient `x` against the direction `n^⊥`. -/
def b (n : Plane) := -pair s.x (perp n)
/-- Squared Euclidean length `|k|²` of the covector `s.k n`. -/
def size (n : Plane) := sq (s.k n)
/-- The scalar `k · M w`, with `k = s.k n` and `w = s.w n`. -/
def rotation (n : Plane) := pair (s.k n) (times s.M (s.w n))

/-- The pointwise algebraic identities satisfied by the scene of an exact material solution: unit
determinant, the relation between the gradients of acceleration and net acceleration, and symmetry
of `Q`. -/
structure TrueAt (s : Scene) : Prop where
  /-- The deformation gradient has determinant one (incompressibility). -/
  det : Fiber.det s.F = 1
  /-- `L - C = (0, x)`: the gradients of the acceleration and of the net acceleration differ by
  `e₂ ⊗ x`, the gradient of the buoyancy `θ e₂`. -/
  law : s.L-s.C = (0,s.x)
  /-- The matrix `Q = C · adj F` is symmetric. -/
  sym : aligned s.F s.C

variable {s}
/-- In a true scene the pitch can be computed in physical variables: `β = -(g · w)`. -/
lemma TrueAt.bias (a : s.TrueAt) (n : Plane) : s.b n = -pair s.g (s.w n) :=
  pitch_spatial s.x n a.det

/-- In a true scene `V n^⊥ = M w` with `w = s.w n`: the time derivative of the moving direction
`F n^⊥` is the velocity gradient applied to it. -/
lemma TrueAt.turn (a : s.TrueAt) (n : Plane) :
    times s.V (perp n) = times s.M (s.w n) := covec_velocity a.det

/-- In a true scene `(F ℓ) · (L ℓ) + β k₁ = w · Q w`, where `ℓ = n^⊥`, `k = s.k n`, `w = s.w n` and
`β = s.b n`. -/
lemma TrueAt.curve (a : s.TrueAt) (n : Plane) :
    pair (times s.F (perp n)) (times s.L (perp n)) + s.b n * (s.k n).1 =
      pair (s.w n) (times s.Q (s.w n)) := covec_curvature a.det a.law

/-- In a true scene a nonzero material frequency `n` has a nonzero covector `k`. -/
lemma TrueAt.ne (a : s.TrueAt) (h : n≠0) : s.k n ≠ 0 := by
  intro u
  apply h
  rw [←covec_pull a.det n,show covec s.F n = 0 from u,times_zero]

/-- In a true scene `|k|² > 0` for every `n ≠ 0`. -/
lemma TrueAt.pos (a : s.TrueAt) (h : n≠0) : 0<s.size n := pair_pos (a.ne h)

/-- In a true scene the covector of the frequency `Fᵀ y` is `y`. -/
lemma TrueAt.return (a : s.TrueAt) (y : Plane) : s.k (times (Fiber.turn s.F) y) = y :=
  covec_push a.det y

end Scene

section
open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- The scene at label `p` and time `t` of a matrix jet `J = (F, F_t, F_tt)`, a matrix field `C` and
a vector field `x`, obtained by evaluating all entries at `(p, t)`. -/
def scene (J : Tensor P T) (C : Mat P T) (x : Vec P T) (p : P) (t : Time T) : Scene :=
  ⟨entries J.1 p t, entries J.2.1 p t, entries J.2.2 p t, entries C p t, spot x p t⟩
/-- The scene of a material path `X` with temperature `θ`, built from
`frames ι X = (I + D X, D X_t, D X_tt)`, the label gradient of the net acceleration `net θ X` and
the label gradient of `θ`. -/
def atPath (ι : Hom Plane P) (θ : Field P T) (X : Body P T) :=
  scene (frames ι X) (D ι (net θ X)) (grad ι θ)
/-- The scene of the principal coefficients `F_*`, `C_*`, `x_*` of a signal `s` over the path `X`
with carrier `n` (`flowStar`, `netStar`, `heatStar`), at a point of the enlarged label space
`P × ℝ`. -/
def Signal.atStar (s : Signal P T) (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n : Plane) := scene (s.flowStar ι X n) (s.netStar ι θ X n) (s.heatStar ι θ n)

omit [NormedSpace ℝ P] in
/-- For a `Sheet Γ ht J C x` such that `C · adj J.1` is symmetric, the scene of `(J, C, x)` is true
at every label and time. -/
lemma Sheet.trueAt (a : Sheet Γ ht J C x) (b : aligned J.1 C) (p : P) (t : Time T) :
    (scene J C x p t).TrueAt :=
  ⟨congrArg (fun y : Field P T => y p t) a.area,
    congrArg (fun y : Mat P T => entries y p t) a.tangent,
    congrArg (fun y : Field P T => y p t) b⟩

/-- The scene of an exact material solution `X` is true at every label and time, given the bounds
`Stored ι r A θ X`, `BodyEnergy ι r B X`, `Energy ι r K θ` and a time-independent temperature
(`Step ht θ 0`). -/
lemma Exact.trueAt (a : Exact ι Γ ht θ X) (q : Stored ι r A θ X)
    (b : BodyEnergy ι r B X) (c : Energy ι r K θ) (f : Step ht θ 0) (p : P) (t : Time T) :
    (atPath ι θ X p t).TrueAt :=
  (a.sheet b.nice c.smooth f).trueAt (a.aligned q b c) p t

end
end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

/-- The six real amplitudes of one inserted wave at a single label and time (the companion's
particle values): the cutoff `h`, the amplitudes `A`, `B` with the factor `h` already included, the
shear coefficient `c` of the displacement `Y₀ = c w`, its time derivative `r = c'`, and the last
field `α`, the traction coefficient of `Fᵀ H₀ - Cᵀ Y₀ = α n` with `H₀ = Y₀'' - (0, h)`. -/
structure Kick where
  /-- Value of the cutoff amplitude `h` at the particle. -/
  h : ℝ
  /-- Velocity amplitude `h A` (cutoff included); it equals `|k|² c'` for a matching kick. -/
  A : ℝ
  /-- Temperature-gradient amplitude `h B` (cutoff included). -/
  B : ℝ
  /-- Shear coefficient `c`, the solution of the scalar amplitude equation. -/
  c : ℝ
  /-- Time derivative `c'` of the shear coefficient. -/
  r : ℝ
  /-- Traction coefficient `α` in `Fᵀ H₀ - Cᵀ Y₀ = α n`. -/
  α : ℝ

namespace Kick
variable (v : Kick) (s : Scene) (n : Plane)

/-- Signed pressure quantity `q = -|k|² α` (the companion's `q_pr`); the sign of `z q` decides
whether a lower bound on `Q` deteriorates. -/
def q := -(s.size n*v.α)

/-- Compatibility of a kick with a scene `s` and a carrier `n`: the three scalar identities linking
the amplitudes of the wave to the scene. -/
structure Matches (v : Kick) (s : Scene) (n : Plane) : Prop where
  /-- `β c = B - h`, with `β = s.b n` (the companion's `β c = h (B - 1)`). -/
  strain : s.b n*v.c = v.B-v.h
  /-- `|k|² c' = A`. -/
  velocity : s.size n*v.r = v.A
  /-- `q = B k₂ - 2 c' (k · M w)`. -/
  stress : v.q s n = v.B*(s.k n).2 - 2*v.r*s.rotation n

/-- `v.Update s y n z` says that the scene `y` is obtained from the scene `s` by the wave with
amplitudes `v`, carrier `n` and profile derivative `z`: unit determinant and the principal formulas
for the deformation gradient, the velocity gradient, the pressure matrix and the temperature
gradient, where `k = s.k n` and `w = s.w n`. -/
structure Update (v : Kick) (s y : Scene) (n : Plane) (z : ℝ) : Prop where
  /-- The new deformation gradient has determinant one. -/
  det : Fiber.det y.F = 1
  /-- `F_* = F + z c w ⊗ n`. -/
  frame : y.F = s.F + outer (byScalar (z*v.c) (s.w n)) n
  /-- `M_* = M + z c' w ⊗ k`. -/
  M : y.M = s.M + outer (byScalar (z*v.r) (s.w n)) (s.k n)
  /-- `Q_* = Q + z α k ⊗ k`. -/
  Q : y.Q = s.Q + outer (byScalar (z*v.α) (s.k n)) (s.k n)
  /-- `g_* = g + z B k`. -/
  g : y.g = s.g + byScalar (z*v.B) (s.k n)

/-- The principal scene after one wave. With `Y = (Y₀, Y₀', Y₀'')` the Leibniz jet of `a₀ F n^⊥`
built from the scalar jet `a` and the matrix jet of `s`, it is
`(F + z Y₀ ⊗ n, V + z Y₀' ⊗ n, L + z Y₀'' ⊗ n, C + z (Y₀'' - h e₂) ⊗ n, x + z h n)`. -/
def main (s : Scene) (n : Plane) (z h : ℝ) (a : Triple ℝ) : Scene :=
  let Y := jetBy a (arm s.J (perp n))
  ⟨s.F + outer (byScalar z Y.1) n,s.V + outer (byScalar z Y.2.1) n,
    s.L + outer (byScalar z Y.2.2) n,
    s.C + outer (byScalar z (Y.2.2 - (0,h))) n,
    s.x + byScalar (z*h) n⟩

variable {s n v} {a : Triple ℝ} {z α b h A : ℝ}

/-- Principal physical gradients at one point. Let `s` be a true scene, `a` a scalar jet with
`β a₀ = h (b - 1)` and `|k|² a₁ = A`, and suppose the traction
`Fᵀ (Y₂ - (0, h)) - Cᵀ Y₀` of `Y = jetBy a (arm s.J n^⊥)` is `α n`. Then for every `z` the kick
`⟨h, A, h b, a₀, a₁, α⟩` matches `s` and updates `s` to the
principal scene `main s n z h a`. This is the pointwise algebra of the companion sections "From the
scalar inverse to a vector displacement" and "The principal physical gradients". -/
theorem principal (st : s.TrueAt)
    (m : s.b n*a.1 = h*(b-1))
    (i : s.size n*a.2.1 = A)
    (q : traction s.F s.C h (jetBy a (arm s.J (perp n))) = byScalar α n) (z : ℝ) :
    let v : Kick := ⟨h,A,h*b,a.1,a.2.1,α⟩
    v.Matches s n ∧ v.Update s (main s n z h a) n z := by
  have v : (jetBy a (arm s.J (perp n))).2.2 - (0,h) - byScalar a.1 (times s.C (perp n))
      = byScalar α (s.k n) := traction_lift (J:=s.J) st.sym st.det q
  have d : (arm s.J (perp n)).2.2 - times s.C (perp n) = (0,-s.b n) := by
    change times s.L (perp n) - _ = _
    rw [←sub_times,st.law,Scene.b,neg_neg]
    apply Prod.ext <;> simp [times,pair]
  have e : (arm s.J (perp n)).1 = perp (s.k n) := branch_perp s.F n
  have f := force_identity e d m v
  have l : (arm s.J (perp n)).2.1 = times s.M (s.w n) := st.turn n
  rw [l] at f
  refine ⟨⟨?_,i,f⟩,?_,?_,velocity_identity s.J a n z,stress_identity v z,heat_identity m z⟩
  · exact m.trans (by simp only [mul_sub,mul_one])
  · change det (s.F + outer (byScalar z (byScalar a.1 (times s.F (perp n)))) n) = _
    rw [byScalar_mul,det_shear,st.det]
  change s.F + outer (byScalar z (byScalar a.1 (times s.F (perp n)))) n = _
  rw [byScalar_mul,branch_perp]
  rfl

end Kick

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- Values at label `p` and time `t` of the three components of a scalar jet. -/
def takeJet (a : Jet P T) (p : P) (t : Time T) : Triple ℝ :=
  (a.1 p t,a.2.1 p t,a.2.2 p t)

/-- For the signal emitted by the tone `chord (frames ι X) (D (net θ X)) n h a` with profile `u` and
primitive `v`, where the tone satisfies a `Size` bound and `u` is smooth, the principal scene at
`(p, t)`, `p ∈ P × ℝ`, is `Kick.main` of the scene of the path at `(p.1, t)`, with
`z = ∂_z u (p, t)`, cutoff value `h p.1 t` and the values of the jet `a` at `(p.1, t)`. -/
lemma star_main (ι : Hom Plane P) (θ : Field P T) (X : Body P T) (n : Plane)
    (a : Jet P T) (h : Field P T) (u v : Field (P × ℝ) T)
    (j : (chord (frames ι X) (D ι (net θ X)) n h a).Size S ρ r A)
    (l : Reg u) (p : P × ℝ) (t : Time T) :
    ((chord (frames ι X) (D ι (net θ X)) n h a).emit u v).atStar ι θ X n p t =
      Kick.main (atPath ι θ X p.1 t) n (dz u p t) (h p.1 t) (takeJet a p.1 t) := by
  rw [Signal.atStar,j.flow l,j.net l,j.hot l]
  rfl

/-- The kick at label `p` and time `t` produced by a beam `d` and a cutoff `h`: amplitudes
`h · seed` and `h · amp`, the shear coefficient and its time derivative taken from the solved
amplitude jet `d.hit u h`, and `α` the force field of the chord built from that jet. -/
def hitKick (d : Beam ht M H l β) (J : Tensor P T) (C : Mat P T)
    (n : Plane) (u : 0<e) (h : Field P T) (p : P) (t : Time T) : Kick where
  h := h p t
  A := h p t*d.seed p t
  B := h p t*d.amp p t
  c := (d.hit u h).1 p t
  r := (d.hit u h).2.1 p t
  α := (chord J C n h (d.hit u h)).force p t

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- `|k|²` of the scene of `(J, C, x)` at `(p, t)` equals the squared length of `F ℓ`, the first
component of `branch J n`. The resonance hypothesis is not used. -/
lemma Resonance.size_eq (_i : Resonance d J x n) (C : Mat P T) (p : P) (t : Time T) :
    (scene J C x p t).size n = pair (branch J n).1 (branch J n).1 p t := by
  have w := branch_perp (entries J.1 p t) n
  change pair (covec (entries J.1 p t) n) (covec (entries J.1 p t) n) =
    pair (times (entries J.1 p t) (perp n)) (times (entries J.1 p t) (perp n))
  rw [w,perp_sq]

/-- Pointwise principal formulas for a resonant beam. Assume `Resonance d J x n`, `0 < e`, a
time-independent `Γ`-periodic cutoff `h`, `Sheet Γ ht J C x`, symmetry of `C · adj J.1` and `n ≠ 0`.
Then at every label `p`, time `t` and real `ζ`, the kick `hitKick d J C n u h p t` matches the scene
`s` of `(J, C, x)` at `(p, t)` and updates it, with profile derivative `ζ`, to the principal scene
`Kick.main s n ζ (h p t) a`, where `a` is the value at `(p, t)` of the amplitude jet `d.hit u h`. -/
lemma Resonance.update (i : Resonance d J x n) (u : 0<e) (z : Step ht h 0)
    (a : Sheet Γ ht J C x) (l' : aligned J.1 C) (y : n ≠ 0)
    (v : Repeats Γ h) (p : P) (t : Time T) (ζ : ℝ) :
    let s := scene J C x p t
    let w := hitKick d J C n u h p t
    w.Matches s n ∧ w.Update s (Kick.main s n ζ (h p t) (takeJet (d.hit u h) p t)) n ζ := by
  have j := a.trueAt l' p t
  have m := congrArg (fun g : Field P T => g p t) (i.toTracks.bias u z)
  have rt := congrArg (fun g : Field P T => g p t) (i.toTracks.speed u z)
  have r' : (scene J C x p t).size n * (takeJet (d.hit u h) p t).2.1 = h p t*d.seed p t := by
    rw [i.size_eq]
    exact rt
  have law := congrArg (fun v : Vec P T => spot v p t) (i.shape u a y v z).law
  exact Kick.principal (n:=n) (a:=takeJet (d.hit u h) p t) (b:=d.amp p t) (h:=h p t)
    (α:=(hitKick d J C n u h p t).α) j m r' law ζ

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- The kick `hitKick` for the material path `X` with temperature `θ` and the cutoff `e • f`. -/
def launchKick (d : Beam ht M H l β) (ι : Hom Plane P) (θ : Field P T) (X : Body P T)
    (n : Plane) (u : 0<e) (f : Field P T) :=
  hitKick d (frames ι X) (D ι (net θ X)) n u (e • f)

/-- Principal physical gradients of one inserted wave. Assume `Ingredients` for the beam `d`, path
`X`, carrier `n`, cutoff `f` and profile `u`, `v`, and that `X` is exact with the bounds `Stored`,
`BodyEnergy`, `Energy` and a time-independent temperature. Then at every `(p, t)`, `p ∈ P × ℝ`, the
kick `launchKick` at `(p.1, t)` matches the scene of the path and updates it to the principal scene
of the signal `sound d ι θ X n a' f u v`, with `z = ∂_z u (p, t)`. -/
lemma Ingredients.update {a' : 0<e} (gi : Ingredients d ι Γ θ X n a' f u v S r A N)
    (q : Stored ι r A θ X) (a : Exact ι Γ ht θ X) (b : BodyEnergy ι r B X)
    (c : Energy ι r K θ) (z : Step ht θ 0) (p : P × ℝ) (t : Time T) :
    let w := launchKick d ι θ X n a' f p.1 t
    let s := atPath ι θ X p.1 t
    let y := (sound d ι θ X n a' f u v).atStar ι θ X n p t
    w.Matches s n ∧ w.Update s y n (dz u p t) := by
  have d' := gi.res.update a' (gi.steady.scaled e) (a.sheet b.nice c.smooth z) (a.aligned q b c)
    gi.ne (gi.repeats.scale e) p.1 t (dz u p t)
  dsimp only [sound,tone]
  rw [star_main _ _ _ _ _ _ _ _ (gi.size q) gi.profile.shape.smooth]
  exact d'

namespace Resonance
omit [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Under `Resonance d J x n` the covector `k` of the scene of `(J, C, x)` at `(p, t)` is the point
`(x(t), y(t))` of the ray `d.ray p`. -/
lemma covec_eq (i : Resonance d J x n) (C : Mat P T) (p : P) (t : Time T) :
    (scene J C x p t).k n = ((d.ray p).x t,(d.ray p).y t) := by
  have j : spot (branch J n).1 p t = perp ((scene J C x p t).k n) :=
    branch_perp (entries J.1 p t) n
  have y := congrArg (fun v : Field P T => v p t) i.y
  have m := congrArg (fun v : Field P T => v p t) i.x
  apply Prod.ext
  · exact (congrArg Prod.snd j).symm.trans m.symm
  change ((scene J C x p t).k n).2 = (d.ray p).y t
  have l : (branch J n).1.1 p t = -((scene J C x p t).k n).2 := congrArg Prod.fst j
  have r' : (d.ray p).y t = -(branch J n).1.1 p t := y
  rw [r',l,neg_neg]

/-- Under `Resonance d J x n` the pitch `β` of the scene at `(p, t)` is the constant `β p` of the
beam. -/
lemma beta_eq (i : Resonance d J x n) (C : Mat P T) (p : P) (t : Time T) :
    (scene J C x p t).b n = β p := by
  have l := congrArg (fun v : Field P T => v p t) i.fixed.symm
  exact l.trans (mul_one _)

/-- Under `Resonance d J x n`, `|k|²` of the scene at `(p, t)` is the mass `x² + y²` of the ray
`d.ray p` at time `t`. -/
lemma mass_eq (i : Resonance d J x n) (C : Mat P T) (p : P) (t : Time T) :
    (scene J C x p t).size n = (d.ray p).mass t := by
  rw [Scene.size,i.covec_eq]
  rfl

end Resonance

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {F G C D' : Quad ℝ} {x y n : Plane} {z K H A B m e : ℝ}

/-- Transposition preserves the sup norm (largest absolute entry) of a real 2×2 matrix. -/
lemma turn_norm (F : Quad ℝ) : ‖turn F‖ = ‖F‖ := by
  simp only [turn,Prod.norm_def]
  simp only [max_assoc,max_left_comm]

/-- The adjugate of a real 2×2 matrix has the same sup norm as the matrix. -/
lemma cof_norm (F : Quad ℝ) : ‖cof F‖ = ‖F‖ := by
  simp only [cof,Prod.norm_def,norm_neg]
  simp only [max_assoc,max_comm,max_left_comm]

/-- `‖x^⊥‖ = ‖x‖` in the sup norm of the plane. -/
lemma perp_norm (x : Plane) : ‖perp x‖ = ‖x‖ := by
  simp only [perp,Prod.norm_def,norm_neg,max_comm ‖x.2‖]

/-- `‖z x‖ = |z| ‖x‖` for the scalar multiple `byScalar z x` of a plane vector. This is Mathlib's
`norm_smul` with `Real.norm_eq_abs`, specialized to `byScalar` on the plane. -/
lemma scalar_norm (z : ℝ) (x : Plane) : ‖byScalar z x‖ = |z| *‖x‖ := by
  change ‖z • x‖ = _
  rw [norm_smul,Real.norm_eq_abs]

/-- `‖x ⊗ y‖ ≤ ‖x‖ ‖y‖` in the sup norms. -/
lemma outer_norm (x y : Plane) : ‖outer x y‖ ≤ ‖x‖*‖y‖ := by
  change max ‖byScalar x.1 y‖ ‖byScalar x.2 y‖ ≤ _
  rw [scalar_norm,scalar_norm]
  exact max_le (mul_le_mul_of_nonneg_right (abs_fst _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_snd _) (norm_nonneg _))

/-- The squared Euclidean length is at most twice the squared sup norm: `sq x ≤ 2 ‖x‖²`. -/
lemma sq_upper (x : Plane) : sq x ≤ 2*‖x‖^2 := by
  simpa only [sq,pow_two,mul_assoc] using (le_abs_self _).trans (pair_le x x)

/-- The sup norm is at most the Euclidean length: `‖x‖ ≤ √(sq x)`. -/
lemma sqrt_sq_lower (x : Plane) : ‖x‖ ≤ Real.sqrt (sq x) :=
  (Real.le_sqrt (norm_nonneg _) (sq_nonnegative _)).mpr (plane_norm_sq x)

/-- The Euclidean length is at most twice the sup norm: `√(sq x) ≤ 2 ‖x‖`. -/
lemma sqrt_sq_upper (x : Plane) : Real.sqrt (sq x) ≤ 2*‖x‖ :=
  (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_upper x]⟩)

/-- The matrix product satisfies `‖product F G‖ ≤ 2 ‖F‖ ‖G‖` in the sup norm. -/
lemma norm_product (F G : Quad ℝ) : ‖product F G‖ ≤ 2*‖F‖*‖G‖ := by
  change max ‖times (turn G) F.1‖ ‖times (turn G) F.2‖ ≤ _
  have i : ‖F.1‖ ≤ ‖F‖ := le_max_left _ _
  have j : ‖F.2‖ ≤ ‖F‖ := le_max_right _ _
  rw [mul_right_comm]
  exact max_le ((times_le _ _).trans (by rw [turn_norm];gcongr))
    ((times_le _ _).trans (by rw [turn_norm];gcongr))

/-- `‖G · adj F‖ ≤ 2 ‖G‖ ‖F‖` in the sup norm. -/
lemma spatial_norm (F G : Quad ℝ) : ‖spatial F G‖ ≤ 2*‖G‖*‖F‖ :=
  (norm_product _ _).trans (by rw [cof_norm])

/-- `‖covec F x‖ ≤ 2 ‖F‖ ‖x‖` in the sup norms. -/
lemma covec_norm (F : Quad ℝ) (x : Plane) : ‖covec F x‖ ≤ 2*‖F‖*‖x‖ :=
  (times_le _ _).trans (by rw [turn_norm,cof_norm])

/-- If `‖F‖ ≤ A` (sup norm) then `|F x|² ≤ 8 A² |x|²` for the Euclidean lengths. -/
lemma sq_times (a : ‖F‖ ≤ A) (x : Plane) : sq (times F x) ≤ 8*A^2*sq x := by
  have i := (norm_nonneg _).trans a
  apply (sq_upper _).trans
  calc
    _ ≤ 2*(2*A*‖x‖)^2 := by gcongr; exact (times_le _ _).trans (by gcongr)
    _ = 8*A^2*‖x‖^2 := by ring
    _ ≤ _ := by gcongr;exact plane_norm_sq _

/-- If `‖F‖ ≤ A` (sup norm) and `det F = 1` then `|x|² ≤ 8 A² |F x|²`. -/
lemma sq_lift (a : ‖F‖ ≤ A) (q : det F = 1) (x : Plane) :
    sq x ≤ 8*A^2*sq (times F x) := by
  have i := sq_times ((cof_norm F).le.trans a) (times F x)
  rwa [cof_times,q,one_byScalar] at i

/-- If `‖F‖ ≤ A` (sup norm) then `|x · F x| ≤ 4 A |x|²`. -/
lemma pair_times (a : ‖F‖ ≤ A) (x : Plane) :
    |pair x (times F x)| ≤ 4*A*sq x := by
  have i := (norm_nonneg _).trans a
  apply (pair_le _ _).trans
  calc
    _ ≤ 2*‖x‖*(2*A*‖x‖) := by gcongr; exact (times_le _ _).trans (by gcongr)
    _ = 4*A*‖x‖^2 := by ring
    _ ≤ _ := by gcongr;exact plane_norm_sq _

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {F G C D' : Quad ℝ} {x y n : Plane} {z K H A B m e : ℝ}

/-- `Lower H F` is the one-sided bound `-H |v|² ≤ v · F v` for every `v`: the quadratic form of `F`
is bounded below by `-H`. -/
def Lower (H : ℝ) (F : Quad ℝ) := ∀ v, -H*sq v ≤ pair v (times F v)

/-- `Lower H F` implies `Lower K F` whenever `H ≤ K`. -/
lemma Lower.mono (a : Lower H F) (i : H ≤ K) : Lower K F :=
  fun v => (mul_le_mul_of_nonneg_right (neg_le_neg i) (sq_nonnegative v)).trans (a v)

/-- A matrix with `4 ‖F‖ ≤ H` (sup norm) satisfies `Lower H F`. -/
lemma Lower.of_norm (a : 4*‖F‖ ≤ H) : Lower H F := by
  intro v
  calc
    _ = -(H*sq v) := by ring
    _ ≤ -(4*‖F‖*sq v) := neg_le_neg (mul_le_mul_of_nonneg_right a (sq_nonnegative _))
    _ ≤ _ := neg_le.mp ((neg_le_abs _).trans (pair_times le_rfl _))

/-- Lower bounds add: `Lower H F` and `Lower K G` give `Lower (H + K) (F + G)`. -/
lemma Lower.add (a : Lower H F) (b : Lower K G) : Lower (H+K) (F+G) := by
  intro v
  rw [add_times,pair_plus,neg_add,add_mul]
  exact add_le_add (a v) (b v)

/-- If `Lower H F` and `‖G - F‖ ≤ e` then `Lower (H + 4 e) G`. -/
lemma Lower.perturb (a : Lower H F) (h : ‖G-F‖ ≤ e) : Lower (H+4*e) G := by
  have l := a.add (Lower.of_norm (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)))
  rwa [add_sub_cancel] at l

/-- If `C · adj F` satisfies `Lower H`, `det F = 1` and `2 T² H ≤ 1`, then `cushion T F C` holds:
`-|F v|² ≤ 2 T² (F v) · (C v)` for every `v`. -/
lemma Lower.cushion (a : Lower H (spatial F C)) (b : det F = 1)
    {T : ℝ} (k : 2*T^2*H ≤ 1) : Fiber.cushion T F C := by
  intro v
  have j := a (times F v)
  rw [spatial_apply b] at j
  apply le_trans _ (mul_le_mul_of_nonneg_left j (by positivity : 0≤2*T^2))
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonnegative (times F v))]

/-- If `‖F‖ ≤ A` (sup norm), `det F = 1` and `8 A² ≤ K²`, then `lowerAt K F` holds:
`|v|² ≤ K² |F v|²` for every `v`. -/
lemma lower_of_norm (a : ‖F‖ ≤ A) (b : det F = 1) (c : 8*A^2 ≤ K^2) :
    lowerAt K F :=
  fun v => (sq_lift a b v).trans (mul_le_mul_of_nonneg_right c (sq_nonnegative _))

/-- If `0 ≤ H` and `-(|x|² z) ≤ H`, the rank-one matrix `z x ⊗ x` satisfies `Lower H`. -/
lemma Lower.rank (a : 0≤H) (q : -(sq x*z) ≤ H) :
    Lower H (outer (byScalar z x) x) := by
  intro v
  rw [times_outer,pair_byScalar,pair_byScalar]
  have w : (pair v x)^2 ≤ sq x*sq v := by
    simp only [sq,pair]
    nlinarith [sq_nonneg (x.1*v.2-x.2*v.1)]
  rw [pair_comm x v]
  rcases le_total 0 z with t|t
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (sq_nonnegative v))
      (by rw [mul_left_comm];exact mul_nonneg t (mul_self_nonneg _))
  have j := mul_le_mul_of_nonpos_left w t
  nlinarith only [j,mul_le_mul_of_nonneg_right q (sq_nonnegative v)]

/-- Pressure bound after one wave: if `y` is the update of `s` by the kick `v`, `Lower H s.Q` holds,
and `z q ≤ K` with `0 ≤ K` and `q = v.q s n`, then `Lower (H + K) y.Q`. -/
lemma Kick.Update.lower {v : Kick} {s y : Scene} (w : v.Update s y n z)
    (a : Lower H s.Q) (q : z*v.q s n ≤ K) (k : 0≤K) : Lower (H+K) y.Q := by
  rw [w.Q]
  apply a.add (Lower.rank k _)
  change z * -(sq (s.k n)*v.α) ≤ K at q
  linarith only [q]

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {F G C D' : Quad ℝ} {x y n : Plane} {z K H A B m e : ℝ}

/-- If `‖F‖ ≤ K`, `‖x'‖ ≤ K`, `‖G - F‖ ≤ e` and `‖x' - x‖ ≤ e`, then
`‖covec G x' - covec F x‖ ≤ 4 K e` (sup norms). -/
lemma covec_gap {x' : Plane} (a : ‖F‖ ≤ K) (b : ‖x'‖ ≤ K) (c : ‖G-F‖ ≤ e)
    (d : ‖x'-x‖ ≤ e) : ‖covec G x' - covec F x‖ ≤ 4*K*e := by
  have h : covec G x' - covec F x = covec (G-F) x' + covec F (x'-x) := by
    apply Prod.ext <;> simp only [covec,turn,cof,times,pair,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> ring
  have nn := (norm_nonneg _).trans a
  have en := (norm_nonneg _).trans c
  rw [h]
  apply (norm_add_le _ _).trans
  apply (add_le_add (covec_norm _ _) (covec_norm _ _)).trans
  calc
    _ ≤ 2*e*K+2*K*e := by gcongr
    _ = _ := by ring

/-- If `‖F‖ ≤ K`, `‖D'‖ ≤ K`, `‖G - F‖ ≤ e` and `‖D' - C‖ ≤ e`, then
`‖spatial G D' - spatial F C‖ ≤ 4 K e` (sup norms). -/
lemma spatial_gap (a : ‖F‖ ≤ K) (b : ‖D'‖ ≤ K) (c : ‖G-F‖ ≤ e)
    (d : ‖D'-C‖ ≤ e) : ‖spatial G D' - spatial F C‖ ≤ 4*K*e :=
  max_le (covec_gap a ((show ‖D'.1‖ ≤ ‖D'‖ from le_max_left _ _).trans b) c
    ((show ‖D'.1-C.1‖ ≤ ‖D'-C‖ from le_max_left _ _).trans d))
    (covec_gap a ((show ‖D'.2‖ ≤ ‖D'‖ from le_max_right _ _).trans b) c
    ((show ‖D'.2-C.2‖ ≤ ‖D'-C‖ from le_max_right _ _).trans d))

namespace Scene
variable {s u : Scene}

/-- All five entries `F`, `V`, `L`, `C`, `x` of the scene have sup norm at most `A`. -/
structure Size (s : Scene) (A : ℝ) : Prop where
  /-- `‖F‖ ≤ A`. -/
  flow : ‖s.F‖ ≤ A
  /-- `‖V‖ ≤ A`. -/
  vel : ‖s.V‖ ≤ A
  /-- `‖L‖ ≤ A`. -/
  acc : ‖s.L‖ ≤ A
  /-- `‖C‖ ≤ A`. -/
  net : ‖s.C‖ ≤ A
  /-- `‖x‖ ≤ A`. -/
  heat : ‖s.x‖ ≤ A

/-- Each of the five entries `F`, `V`, `L`, `C`, `x` of the scenes `s` and `u` differs by at most
`e` in sup norm. -/
structure Gap (s u : Scene) (e : ℝ) : Prop where
  /-- `‖u.F - s.F‖ ≤ e`. -/
  flow : ‖u.F-s.F‖ ≤ e
  /-- `‖u.V - s.V‖ ≤ e`. -/
  vel : ‖u.V-s.V‖ ≤ e
  /-- `‖u.L - s.L‖ ≤ e`. -/
  acc : ‖u.L-s.L‖ ≤ e
  /-- `‖u.C - s.C‖ ≤ e`. -/
  net : ‖u.C-s.C‖ ≤ e
  /-- `‖u.x - s.x‖ ≤ e`. -/
  heat : ‖u.x-s.x‖ ≤ e

/-- The scenes `s` and `u` are `e`-close in their physical quantities: deformation gradient `F`,
velocity gradient `M`, pressure matrix `Q` and temperature gradient `g` (sup norms). -/
structure Close (s u : Scene) (e : ℝ) : Prop where
  /-- `‖u.F - s.F‖ ≤ e`. -/
  flow : ‖u.F-s.F‖ ≤ e
  /-- `‖u.M - s.M‖ ≤ e`. -/
  velo : ‖u.M-s.M‖ ≤ e
  /-- `‖u.Q - s.Q‖ ≤ e`. -/
  pres : ‖u.Q-s.Q‖ ≤ e
  /-- `‖u.g - s.g‖ ≤ e`. -/
  temp : ‖u.g-s.g‖ ≤ e

/-- A scene of size at most `A` has size at most `K` for `A ≤ K`. -/
lemma Size.mono (a : s.Size A) (q : A ≤ K) : s.Size K :=
  ⟨a.flow.trans q,a.vel.trans q,a.acc.trans q,a.net.trans q,a.heat.trans q⟩

/-- Scenes that are `A`-close are `K`-close for `A ≤ K`. -/
lemma Close.mono (a : s.Close u A) (q : A ≤ K) : s.Close u K :=
  ⟨a.flow.trans q,a.velo.trans q,a.pres.trans q,a.temp.trans q⟩

/-- If the entries of `s` and `u` differ by at most `e` and both scenes have size at most `K`, then
their physical quantities `F`, `M`, `Q`, `g` differ by at most `e + 4 K e`. -/
lemma Gap.close (v : s.Gap u e) (a : s.Size K) (b : u.Size K) :
    s.Close u (e+4*K*e) := by
  have i := (norm_nonneg _).trans v.flow
  have j := (norm_nonneg _).trans a.flow
  refine ⟨v.flow.trans (le_add_of_nonneg_right (by positivity)),?_,?_,?_⟩
  · exact (spatial_gap a.flow b.vel v.flow v.vel).trans (le_add_of_nonneg_left i)
  · exact (spatial_gap a.flow b.net v.flow v.net).trans (le_add_of_nonneg_left i)
  exact (covec_gap a.flow b.heat v.flow v.heat).trans (le_add_of_nonneg_left i)

end Scene

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- A vector field with the bound `Uniform ι r A x` has sup norm at most `A` at every label and
time. -/
lemma Uniform.spot (a : Uniform ι r A x) (p : P) (t : Time T) :
    ‖Fiber.spot x p t‖ ≤ A := max_le (a.x.eval p t) (a.y.eval p t)

/-- Under `Band ι r A J C x` the scene of `(J, C, x)` has size at most `A` at every label and
time. -/
lemma Band.scene (a : Band ι r A J C x) (p : P) (t : Time T) :
    (Fiber.scene J C x p t).Size A :=
  ⟨a.flow.a.entries p t,a.flow.b.entries p t,a.flow.c.entries p t,
    a.net.entries p t,a.heat.spot p t⟩

namespace Signal
variable {u' : Signal P T} {R ε : ℝ} {i : ℕ}
  {a' : u'.Flight ι Γ ht θ X n S ρ r A R K i} {q : Fit r A R K i δ M ε}

/-- Under `Signal.Gap` with bound `B` for a path `Q` on the enlarged label space, the scene of `Q`
(for the embedding `tower ι n δ` and the temperature `u'.temp θ δ`) differs entrywise by at most `B`
from the principal scene of the signal, at every point and time. -/
lemma Gap.scene (a : u'.Gap ι n δ θ X r B Q) (p : P × ℝ) (t : Time T) :
    (u'.atStar ι θ X n p t).Gap (atPath (tower ι n δ) (u'.temp θ δ) Q p t) B :=
  ⟨a.flow.a.entries p t,a.flow.b.entries p t,a.flow.c.entries p t,
    a.net.entries p t,a.heat.spot p t⟩

/-- The bound `e + 4 (principal A + e) e`, with `e = discrepancy r R A K M δ i`, on the distance
between the physical quantities of the inserted exact solution and the principal ones. -/
def impact (r R A K M δ : ℝ) (i : ℕ) :=
  let e := discrepancy r R A K M δ i
  e+4*(principal A+e)*e

/-- For an exact solution `Q` produced by the insertion theorem (`Arrival a' q Q`), its scene is
`impact`-close in `F`, `M`, `Q` and `g` to the principal scene of the signal, at every point and
time. -/
lemma Arrival.close (g : Arrival a' q Q) (p : P × ℝ) (t : Time T) :
    (u'.atStar ι θ X n p t).Close (atPath (tower ι n δ) (u'.temp θ δ) Q p t)
      (impact r R A K M δ i) := by
  have b := g.gap.scene p t
  have e := (norm_nonneg _).trans b.flow
  exact b.close (((a'.star δ).scene p t).mono (le_add_of_nonneg_right e)) (g.stored.scene p t)

/-- Sufficient conditions for `Signal.Admissible ι θ X n K`: `2 ≤ K`, `0 < T`, `4 T ≤ K`, `1 ≤ K T`,
`2 (2 T)² H ≤ 1`, a `Star` bound `A` with `8 A² ≤ (K/4)²`, and at every point and time the principal
scene has `det F_* = 1` and `Lower H Q_*`. -/
lemma admissible_of_lower (j : 2≤K) (ht : 0<T) (k : 4*T≤K) (l : 1≤K*T)
    (q : 2*(2*T)^2*H ≤ 1) (b : u'.Star ι n δ θ X r A) (m : 8*A^2 ≤ (K/2/2)^2)
    (d : ∀ p t, det (u'.atStar ι θ X n p t).F = 1)
    (w : ∀ p t, Lower H (u'.atStar ι θ X n p t).Q) :
    u'.Admissible ι θ X n K :=
  ⟨j,ht,k,l,fun p t => lower_of_norm (b.scene p t).flow (d p t) m,
    fun p t => (w p t).cushion (d p t) q⟩

end Signal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace Kick
variable {v : Kick} {s y : Scene} {n : Plane} {z : ℝ}

/-- Gradient amplitude `|B| √(|k|²)` of the kick, the companion's `|h| d`. -/
def strength (v : Kick) (s : Scene) (n : Plane) :=
  |v.B| * Real.sqrt (s.size n)

/-- For a matching kick, `‖z c' w ⊗ k‖ ≤ |z| |A|` for every `z`. -/
lemma Matches.speed (m : v.Matches s n) (z : ℝ) :
    ‖outer (byScalar (z*v.r) (s.w n)) (s.k n)‖ ≤ |z| * |v.A| := by
  apply (outer_norm _ _).trans
  rw [scalar_norm,Scene.w,perp_norm,←m.velocity,abs_mul,abs_mul,
    Scene.size,abs_of_nonneg (sq_nonnegative _)]
  calc
    _ = |z| * (‖s.k n‖^2 * |v.r|) := by ring
    _ ≤ _ := by gcongr;exact plane_norm_sq _

/-- For a matching kick, `|2 c' (k · M w)| ≤ 8 |A| ‖M‖`. -/
lemma Matches.rotation (m : v.Matches s n) :
    |2*v.r*s.rotation n| ≤ 8*|v.A| *‖s.M‖ := by
  have b := (pair_le (s.k n) (times s.M (s.w n))).trans
    (mul_le_mul_of_nonneg_left (times_le s.M (s.w n)) (by positivity))
  rw [Scene.w,perp_norm] at b
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    ←m.velocity,abs_mul,Scene.size,abs_of_nonneg (sq_nonnegative _)]
  calc
    _ ≤ 2*|v.r| *(2*‖s.k n‖*(2*‖s.M‖*‖s.k n‖)) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 8*(‖s.k n‖^2*|v.r|)*‖s.M‖ := by ring
    _ ≤ _ := by gcongr;exact plane_norm_sq _

/-- For a matching kick, `|q| ≤ strength + 8 |A| ‖M‖`. -/
lemma Matches.q_le (m : v.Matches s n) :
    |v.q s n| ≤ v.strength s n + 8*|v.A| *‖s.M‖ := by
  rw [m.stress]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((abs_snd _).trans (sqrt_sq_lower _))
    (abs_nonneg v.B)) m.rotation

/-- `‖z α k ⊗ k‖ ≤ |z| |q|` for every kick, scene, carrier and `z`. -/
lemma stress (v : Kick) (s : Scene) (n : Plane) (z : ℝ) :
    ‖outer (byScalar (z*v.α) (s.k n)) (s.k n)‖ ≤ |z| * |v.q s n| := by
  apply (outer_norm _ _).trans
  rw [scalar_norm,q,abs_neg,abs_mul,abs_mul,
    Scene.size,abs_of_nonneg (sq_nonnegative _)]
  calc
    _ = |z| * (‖s.k n‖^2 * |v.α|) := by ring
    _ ≤ _ := by gcongr;exact plane_norm_sq _

/-- Under an update by a matching kick the velocity gradient changes by at most `|z| |A|`. -/
lemma Update.velocity (a : v.Update s y n z) (b : v.Matches s n) :
    ‖y.M-s.M‖ ≤ |z| * |v.A| := by
  rw [a.M,add_sub_cancel_left]
  exact b.speed z

/-- Under an update the pressure matrix `Q` changes by at most `|z| |q|`. -/
lemma Update.pressure (a : v.Update s y n z) :
    ‖y.Q-s.Q‖ ≤ |z| * |v.q s n| := by
  rw [a.Q,add_sub_cancel_left]
  exact v.stress s n z

/-- Under an update the temperature gradient changes by at most `|z|` times the strength. -/
lemma Update.heat (a : v.Update s y n z) :
    ‖y.g-s.g‖ ≤ |z| * v.strength s n := by
  rw [a.g,add_sub_cancel_left,scalar_norm,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sqrt_sq_lower _) (abs_nonneg v.B)) (abs_nonneg z)

/-- Under an update by a matching kick, if the pitch satisfies `1 ≤ β`, the deformation gradient
changes by at most `|z| (strength + |h| ‖k‖) ‖n‖`. -/
lemma Update.deformation (a : v.Update s y n z) (b : v.Matches s n) (p : 1 ≤ s.b n) :
    ‖y.F-s.F‖ ≤ |z| * (v.strength s n + |v.h| *‖s.k n‖)*‖n‖ := by
  rw [a.frame,add_sub_cancel_left]
  apply (outer_norm _ _).trans
  rw [scalar_norm,Scene.w,perp_norm,abs_mul,mul_assoc |z|]
  have t : |v.c| ≤ |v.B| + |v.h| := by
    have i := abs_sub (v.B) (v.h)
    rw [←b.strain,abs_mul] at i
    exact (le_mul_of_one_le_left (abs_nonneg _) (p.trans (le_abs_self _))).trans i
  have d := mul_le_mul_of_nonneg_right t (norm_nonneg (s.k n))
  rw [add_mul] at d
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact d.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sqrt_sq_lower _) (abs_nonneg _)) _)

end Kick

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- Initial pitch at label `p`: the value at the starting time of `pitch x n = -(x · n^⊥)`. -/
def inclination (ht : 0<T) (x : Vec P T) (n : Plane) (p : P) := pitch x n p (start ht)

/-- Admission hypotheses for one wave over the data `(J, C, x)` on `[0, T]` (the hypotheses of the
companion's one-sided comparison): a sheet with symmetric `Q`, a bound on the initial velocity
gradient, a lower bound for `Q` at all times, and a smallness budget. -/
structure Admission (Γ : Set P) (ht : 0<T) (J : Tensor P T) (C : Mat P T) (x : Vec P T)
    (M H : ℝ) : Prop where
  /-- The data form a `Sheet`. -/
  sheet : Sheet Γ ht J C x
  /-- `C · adj F` is symmetric. -/
  symmetry : aligned J.1 C
  /-- At the starting time the velocity gradient of the scene has sup norm at most `M/4`, at
  every label. -/
  speed : ∀ p, 4*‖(scene J C x p (start ht)).M‖ ≤ M
  /-- `Q ≥ -H` as a quadratic form at every label and time. -/
  pres : ∀ p t, Lower H (scene J C x p t).Q
  /-- The velocity constant is nonnegative. -/
  speed_nn : 0 ≤ M
  /-- The pressure constant is nonnegative. -/
  pres_nn : 0 ≤ H
  /-- The budget `M T + H T² ≤ 1/2`. -/
  budget : M*T + H*T^2 ≤ 1/2

namespace Admission

omit [NormedSpace ℝ P]
variable (a' : Admission Γ ht J C x M H)

include a'
/-- Under `Admission` the scene of `(J, C, x)` is true at every label and time. -/
lemma trueAt (p : P) (t : Time T) : (scene J C x p t).TrueAt :=
  a'.sheet.trueAt a'.symmetry p t

/-- Under `Admission`, at the starting time and at every label, `-M |F ℓ|² ≤ (F ℓ) · (F_t ℓ)` for
`ℓ = n^⊥`. -/
lemma rest (p : P) (n : Plane) :
    -M*sq (times (scene J C x p (start ht)).F (perp n)) ≤
    pair (times (scene J C x p (start ht)).F (perp n))
         (times (scene J C x p (start ht)).V (perp n)) := by
  have q := a'.trueAt p (start ht)
  rw [←spatial_apply q.det (scene J C x p (start ht)).V (perp n)]
  exact Lower.of_norm (a'.speed p) _

/-- Under `Admission`, at every label and time, `-H |F ℓ|² ≤ (F ℓ) · (F_tt ℓ) + β (F ℓ)₂`, where
`ℓ = n^⊥` and `β = inclination ht x n p` is the initial pitch. -/
lemma curve (p : P) (n : Plane) (t : Time T) :
    -H*sq (times (scene J C x p t).F (perp n)) ≤
      pair (times (scene J C x p t).F (perp n)) (times (scene J C x p t).L (perp n)) +
      inclination ht x n p * (times (scene J C x p t).F (perp n)).2 := by
  have q := (a'.trueAt p t).curve n
  have b : inclination ht x n p = (scene J C x p t).b n :=
    by
      have j := (Moves.face (P:=P) ht n).quiet
      have k := ((a'.sheet.still.x.prod j.x).add (a'.sheet.still.y.prod j.y)).neg
      rw [add_zero,neg_zero] at k
      exact (k.time p t).symm
  rw [b,show (times (scene J C x p t).F (perp n)).2 = ((scene J C x p t).k n).1 from
    congrArg Prod.snd (branch_perp _ _),q,branch_perp]
  exact a'.pres p t _

/-- Under `Admission`, if `n ≠ 0` then `|F ℓ|² > 0` at every label and time, `ℓ = n^⊥`. -/
lemma mass_pos (p : P) (i : n≠0) (t : Time T) :
    0 < sq (times (scene J C x p t).F (perp n)) := by
  rw [branch_perp,sq,perp_sq]
  exact (a'.trueAt p t).pos i

end Admission

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

namespace Admission
omit [NormedSpace ℝ P]
variable (a' : Admission Γ ht J C x M H) (i : n≠0)

/-- The covector ray of label `p` for a carrier `n ≠ 0`: the path `k = (x, y)` with `x = (F ℓ)₂`,
`y = -(F ℓ)₁`, so that `k^⊥ = F ℓ`, `ℓ = n^⊥`, together with its first and second time derivatives
and the `Ray` conditions (nonvanishing, initial rest bound, curvature bound) for the constants `M`,
`H` and the pitch `inclination ht x n p`. See the companion section "A covector on the entire time
interval". -/
def ray (a' : Admission Γ ht J C x M H) (i : n≠0) (p : P) :
    Ray ht M H (inclination ht x n p) where
  x := (branch J n).1.2 p
  y := -(branch J n).1.1 p
  v := (branch J n).2.1.2 p
  w := -(branch J n).2.1.1 p
  r := (branch J n).2.2.2 p
  s := -(branch J n).2.2.1 p
  dx := (a'.sheet.change.branch n).pos.y p
  dy := (a'.sheet.change.branch n).pos.x.neg p
  dv := (a'.sheet.change.branch n).vel.y p
  dw := (a'.sheet.change.branch n).vel.x.neg p
  start_nn := a'.speed_nn
  load := a'.pres_nn
  budget := a'.budget
  nz := by
    intro t
    have j : 0 < sq (spot (branch J n).1 p t) := a'.mass_pos p i t
    simp only [_root_.neg_apply,pow_two,neg_mul_neg,add_comm ((branch J n).1.2 p t * _)]
    exact j
  resting := by
    have j : -M*sq (spot (branch J n).1 p (start ht)) ≤
        pair (spot (branch J n).1 p (start ht)) (spot (branch J n).2.1 p (start ht)) := a'.rest p n
    simp only [_root_.neg_apply,pow_two,neg_mul_neg,
      add_comm ((branch J n).1.2 p (start ht) * _)]
    exact j
  curvature := by
    intro t
    have j : -H*sq (spot (branch J n).1 p t) ≤
        pair (spot (branch J n).1 p t) (spot (branch J n).2.2 p t) +
        inclination ht x n p * (branch J n).1.2 p t := a'.curve p n t
    simp only [_root_.neg_apply,pow_two,neg_mul_neg,
      add_comm ((branch J n).1.2 p t * _)]
    exact j

/-- The mass `x² + y²` of the ray equals `|k|²` of the scene of `(J, C, x)` at the same label and
time. -/
lemma ray_mass (p : P) (t : Time T) :
    (a'.ray i p).mass t = (scene J C x p t).size n := by
  have j : perp (scene J C x p t |>.k n) = spot (branch J n).1 p t :=
    (branch_perp _ _).symm
  rw [Scene.size,sq,←perp_sq,j,Ray.mass_sq]
  change ((branch J n).1.2 p t)^2 + (-(branch J n).1.1 p t)^2 = _
  simp only [pow_two,neg_mul_neg,add_comm ((branch J n).1.2 p t * _)]
  rfl

/-- The rate `2 (x v + y w)` of the ray is the middle component of `pitchJet J x n` at label `p`. -/
lemma ray_rate (p : P) :
    (a'.ray i p).rate = (pitchJet J x n).2.1 p := by
  let u := (branch J n).1
  let v := (branch J n).2.1
  change v.2 p*u.2 p+u.2 p*v.2 p + (-v.1 p * -u.1 p + -u.1 p * -v.1 p) =
    (v.1 p*u.1 p+v.2 p*u.2 p)+(u.1 p*v.1 p+u.2 p*v.2 p)
  ring

/-- The potential `β x` of the ray is `pitch x n · (F ℓ)₂` at label `p`; here the pitch is constant
in time. -/
lemma ray_potential (p : P) :
    (a'.ray i p).potential = pitch x n p*(branch J n).1.2 p := by
  apply ContinuousMap.ext
  intro t
  have j : pitch x n p t = inclination ht x n p := by
    have q := (Moves.face (P:=P) ht n).quiet
    have k := ((a'.sheet.still.x.prod q.x).add (a'.sheet.still.y.prod q.y)).neg
    rw [add_zero,neg_zero] at k
    exact k.time p t
  rw [_root_.mul_apply,j]
  rfl

end Admission

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

/-- `wing A = 2 A²`, the bound for `F ℓ` and for the pitch when the data and `n` are bounded by
`A`. -/
def wing (A : ℝ) := 2*A*A
/-- `arc A = 4 (wing A)²`, the bound for the coefficient jet `pitchJet`. -/
def arc (A : ℝ) := 4*wing A*wing A
/-- `reverseCost A = 1 + 8 A³`, a constant `L` for which `1 ≤ L |k|²` in a true scene of size at
most `A` when `n ≠ 0` and `|(n · n)⁻¹| ≤ A` (`Scene.Size.reverse`). -/
def reverseCost (A : ℝ) := 1+8*A^2*A
/-- `rayPrice T A = 1 + T + arc A + reverseCost A + 4 wing A · reverseCost A`, the size constant of
the rays built from data bounded by `A` on `[0, T]`. -/
def rayPrice (T A : ℝ) := 1 + T + arc A + reverseCost A + 4*wing A*reverseCost A

/-- Under `Band ι r A J C x` and `‖n‖ ≤ A`, the jet `branch J n = (F ℓ, F_t ℓ, F_tt ℓ)` has the
bound `BodySup ι r (wing A)`. -/
lemma Band.branch (q : Band ι r A J C x) (b : ‖n‖ ≤ A) :
    BodySup ι r (wing A) (Fiber.branch J n) :=
  q.flow.arm (Uniform.face ι T q.heat.x.sup.rad b).perp

/-- Under `Band ι r A J C x` and `‖n‖ ≤ A`, the pitch `-(x · ℓ)` has the bound
`Mult ι r (wing A)`. -/
lemma Band.pitch (q : Band ι r A J C x) (b : ‖n‖ ≤ A) :
    Mult ι r (wing A) (Fiber.pitch x n) :=
  (q.heat.pair (Uniform.face ι T q.heat.x.sup.rad b).perp).neg

/-- Under `Band ι r A J C x` and `‖n‖ ≤ A`, the coefficient jet `pitchJet J x n` has the bound
`JetSup ι r (arc A)`. -/
lemma Band.pitchJet (q : Band ι r A J C x) (b : ‖n‖ ≤ A) :
    JetSup ι r (arc A) (Fiber.pitchJet J x n) := by
  have i := q.branch b
  have h := q.pitch b
  have p := h.sup.nn
  refine ⟨(h.mul i.a.y).neg.mono ?_,((i.b.pair i.a).add (i.a.pair i.b)).mono ?_,
    (i.a.pair i.a).mono ?_⟩ <;> unfold arc <;> nlinarith [sq_nonneg (wing A)]

/-- For a true scene of size at most `A`, a frequency `n ≠ 0` and `|(n · n)⁻¹| ≤ A`, one has
`1 ≤ reverseCost A · |k|²`. -/
lemma Scene.Size.reverse {s : Scene} (q : s.Size A) (j : s.TrueAt) (i : n≠0)
    (e : |(pair n n)⁻¹| ≤ A) : 1 ≤ reverseCost A*s.size n := by
  have o := (norm_nonneg _).trans q.flow
  have k := pair_pos i
  rw [abs_of_pos (inv_pos.mpr k),inv_le_iff_one_le_mul₀ k] at e
  have u := sq_lift ((turn_norm (cof s.F)).le.trans ((cof_norm _).le.trans q.flow))
    (show det (turn (cof s.F)) = 1 from by
      rw [det_turn,←j.det]
      simp only [det,cof]
      ring) n
  let v := s.size n
  have w : pair n n ≤ 8*A^2*v := u
  apply e.trans
  apply (mul_le_mul_of_nonneg_left w o).trans
  change _ ≤ reverseCost A*v
  unfold reverseCost
  linarith only [show 0 ≤ v from sq_nonnegative _]

/-- If `1 ≤ L`, `0 ≤ Y` and `1 ≤ L Y` then `1 ≤ L √Y`. -/
lemma root_reverse {Y L : ℝ} (m : 1 ≤ L) (b : 0≤Y) (p : 1 ≤ L*Y) :
    1 ≤ L*Real.sqrt Y := by
  have c : 0≤L := le_trans zero_le_one m
  have v := mul_le_mul_of_nonneg_left p c
  have w := Real.sq_sqrt b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,w]
  nlinarith

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

namespace Admission
variable (a' : Admission Γ ht J C x M H) (i : n≠0)
  (q : Band ι r A J C x) (b' : ‖n‖ ≤ A) (o : |(pair n n)⁻¹| ≤ A)

include q b' o in
/-- Under `Admission`, `Band ι r A J C x`, `n ≠ 0`, `‖n‖ ≤ A` and `|(n · n)⁻¹| ≤ A`, every ray
`a'.ray i p` satisfies `Ray.Size` with the constant `rayPrice T A`. -/
lemma ray_size (p : P) : (a'.ray i p).Size (rayPrice T A) := by
  have z := (norm_nonneg _).trans b'
  have w : 0 ≤ wing A := by unfold wing; positivity
  have r' : 1 ≤ reverseCost A := by unfold reverseCost;exact le_add_of_nonneg_right (by positivity)
  have f : 0 ≤ arc A := by unfold arc; positivity
  have y : 0 ≤ 4*wing A*reverseCost A := by
    have : 0 ≤ reverseCost A := by linarith
    positivity
  have c : arc A ≤ rayPrice T A := by unfold rayPrice;linarith
  have l : reverseCost A ≤ rayPrice T A := by unfold rayPrice;linarith
  have j (t : Time T) : 1 ≤ reverseCost A*(a'.ray i p).mass t := by
    rw [a'.ray_mass]
    exact (q.scene p t).reverse (a'.trueAt p t) i o
  refine ⟨r'.trans l,by unfold rayPrice;linarith,fun t => (j t).trans
    (mul_le_mul_of_nonneg_right l ((a'.ray i p).pos t).le),?_,?_,?_⟩
  · intro t
    rw [a'.ray_rate]
    exact ((q.pitchJet b').b.eval p t).trans c
  · intro t
    rw [a'.ray_potential]
    have g := (q.pitchJet b').a.eval p t
    change ‖-(pitch x n p*(branch J n).1.2 p) t‖ ≤ _ at g
    rw [norm_neg] at g
    exact g.trans c
  intro s t
  have m := root_reverse r' ((a'.ray i p).pos s).le (j s)
  have k : Real.sqrt ((a'.ray i p).mass t) ≤ 2*wing A := by
    rw [a'.ray_mass]
    refine (sqrt_sq_upper _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ)≤2))
    exact (covec_norm _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (q.scene p t).flow (by norm_num)) b' (norm_nonneg _)
      (by positivity))
  calc
    _ ≤ 4*wing A*1 := by linarith
    _ ≤ 4*wing A*(reverseCost A*Real.sqrt ((a'.ray i p).mass s)) :=
      mul_le_mul_of_nonneg_left m (by positivity)
    _ = 4*wing A*reverseCost A*Real.sqrt ((a'.ray i p).mass s) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold rayPrice;linarith) (by positivity)

/-- The beam formed by the covector rays of all labels, with size constant `rayPrice T A` and pitch
function `inclination ht x n`. -/
def beam (a' : Admission Γ ht J C x M H) (i : n≠0) (q : Band ι r A J C x)
    (b : ‖n‖ ≤ A) (o : |(pair n n)⁻¹| ≤ A) :
    Beam ht M H (rayPrice T A) (inclination ht x n) :=
  ⟨a'.ray i,a'.ray_size i q b o⟩

/-- Under `Admission`, `Band ι r A J C x`, `n ≠ 0`, `‖n‖ ≤ A` and `|(n · n)⁻¹| ≤ A`, the beam
`a'.beam i q b' o` is resonant with `(J, x, n)`: its rays and their two time derivatives are, up
to the rotation `perp`, the components of `branch J n`, and its bias is `pitch x n`. -/
lemma resonance : Resonance (a'.beam i q b' o) J x n := by
  refine ⟨⟨rfl,rfl,rfl,rfl,?_⟩,rfl,rfl⟩
  funext p
  apply ContinuousMap.ext
  intro t
  change inclination ht x n p*1 = pitch x n p t
  rw [mul_one]
  have j := (Moves.face (P:=P) ht n).quiet
  have k := ((a'.sheet.still.x.prod j.x).add (a'.sheet.still.y.prod j.y)).neg
  rw [add_zero,neg_zero] at k
  exact (k.time p t).symm

end Admission

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T K A B r s : ℝ} {ht : 0<T} {ι : Hom Plane P}

variable {Γ : Set P} {f g h k : Field P T} {x y z w : Vec P T} {F G L C : Mat P T}
variable {a b : Jet P T} {X Y Z U V W : Body P T} {J : Tensor P T} {θ : Field P T}
variable {E : Vec P T} {e M N : ℝ}
variable {S : Set P} {ρ ν : Clock T}
variable {φ : Hom Plane ℝ} {σ : Submodule ℝ HV} {t : Time T}
  {u v w' z' : Field (P × ℝ) T} {i j : Jet (P × ℝ) T} {ξ η : Vec (P × ℝ) T}
  {U₁ U₂ : Body (P × ℝ) T}
variable {n : Plane} {δ : ℝ}
variable {Q : Body (P × ℝ) T} {π' : Field (P × ℝ) T}
variable {H l : ℝ} {β : P → ℝ} {d : Beam ht M H l β}

open Transverse.Positive

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For a resonant beam the coefficient jet `d.coeff = (-potential, rate, mass)` equals
`pitchJet J x n`. -/
lemma Resonance.pitchJet (i : Resonance d J x n) : d.coeff = Fiber.pitchJet J x n :=
  i.toTracks.coeff

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- For a resonant beam `d.source = -(pitchJet J x n).1`. -/
lemma Resonance.source (i : Resonance d J x n) :
    d.source = - (Fiber.pitchJet J x n).1 := by
  rw [←i.pitchJet]
  change _ = - (-d.source)
  rw [neg_neg]

/-- For a resonant beam with `Band ι r A J C x`, `‖n‖ ≤ A`, `0 < s ≤ r` and the smallness condition
`3 · Transverse.price T (constant l) · (3 (s/r) arc A) ≤ 1/2`, the beam satisfies
`Control s (arc A) (s/r · arc A)`. -/
lemma Resonance.control (i : Resonance d J x n)
    (q : Band ι r A J C x) (b : ‖n‖ ≤ A) (m : 0<s) (z : s≤r)
    (u : 3*Transverse.price T (constant l)*(3*(s/r*arc A)) ≤ 1/2) :
    d.Control s (arc A) (s/r*arc A) := by
  have v := q.pitchJet b
  refine ⟨?_,?_,u⟩
  · rw [i.source]
    exact (v.a.neg.shrink m z).sup
  rw [i.pitchJet]
  exact ⟨v.a.sup.high.shrink m z,v.b.sup.high.shrink m z,v.c.sup.high.shrink m z⟩

omit [NormedSpace ℝ P] in
/-- For a resonant beam over a `Sheet Γ ht J C x`, the amplitude field `d.amp` is `Γ`-periodic. -/
lemma Resonance.periods (i : Resonance d J x n) (a : Sheet Γ ht J C x) :
    Repeats Γ d.amp := by
  apply d.amp_repeats
  rw [i.pitchJet]
  exact a.rep.pitchJet a.repX n

/-- Existence of the scalar data for one wave. Under `Admission`, `Band ι r A J C x`, `n ≠ 0`,
`‖n‖ ≤ A`, `|(n · n)⁻¹| ≤ A`, `0 < s ≤ r` and the smallness condition
`3 · Transverse.price T (constant (rayPrice T A)) · (3 (s/r) arc A) ≤ 1/2`, there is a beam with
size constant `rayPrice T A` and pitch `inclination ht x n` that is resonant with `(J, x, n)` and
satisfies `Control s (arc A) (s/r · arc A)`. -/
lemma Admission.prepare (a' : Admission Γ ht J C x M H) (i : n≠0)
    (q : Band ι r A J C x) (b : ‖n‖ ≤ A) (o : |(pair n n)⁻¹| ≤ A)
    (m : 0<s) (z : s≤r)
    (u : 3*Transverse.price T (constant (rayPrice T A))*(3*(s/r*arc A)) ≤ 1/2) :
    ∃ d : Beam ht M H (rayPrice T A) (inclination ht x n),
      Resonance d J x n ∧ d.Control s (arc A) (s/r*arc A) := by
  have p := a'.resonance i q b o
  exact ⟨_,p,p.control q b m z u⟩

end
end BoussinesqWholePlane.Fiber
