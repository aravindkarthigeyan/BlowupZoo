/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Temporal

/-!
# Acceleration from the mass operator and joint smoothness in time

For a material flow on the plane satisfying the exact equations (`Exact`), with displacement `X`,
velocity `V = X_t`, acceleration `W = X_tt`, deformation gradient `F = I + DX` and temperature `θ`
constant in time, this module solves the momentum equation for the acceleration and deduces that
all fields are jointly smooth in `(t, y)` on `(0,T) × ℝ²`. It is applied to the limiting flow in
`Atlas.lean`.

Differentiating `det F = 1` twice in time gives `div ((adj F) W + G) = 0` with `G = 2 𝒥(V)`
(`free_div`), so the `L²` representative of `(adj F) W + G` on every translated plane is
solenoidal (`free_test`, `test_free`). With `A_F : 𝒱 → L²(ℝ²;ℝ²)` multiplication by `F` on the
solenoidal space `𝒱 = free` and `M_F = A_F* A_F` the mass operator, which is invertible when
`det F = 1` (`full.unit`), the momentum equation `A_F* (W - θ e₂) = 0` yields
`W = A_F M_F⁻¹ A_F* (θ e₂ + F G) - F G` (`accel_eq`). The right side is a smooth function of
`F`, `G`, `θ` (`compute_smooth`), so an induction on the order of time differentiability
(`acceleration`, `all_levels`) gives joint `C^∞` regularity on `(0,T) × ℝ²` (`jointly`).

Conventions: `2 × 2` matrices are stored by rows, `cof` is the adjugate and `turn` the transpose;
the seven scalar fields `d₁ d₂ v₁ v₂ a₁ a₂ temp` (`Piece`) are the components of `X`, `V`, `W`
and `θ`; `f x` is the field itself and `u x p` the pair of time paths of its translate
`z ↦ f x (p + z)`, as an `L²` class and as a bounded continuous function (`Matches u f`).

## Main definitions

* `trace2`, `divergenceField`: `tr ((adj F) G)` and the field `(adj F) W + 2 𝒥(V)`.
* `dual`, `mass`, `full`, `compute`: `A_F*`, `M_F`, the condition `det F = 1` and the right side
  of the acceleration formula.
* `fluxV`, `testV`: the `L²` representatives of `𝒥(V)` and of `(adj F) W + 2 𝒥(V)`.
* `Fits`: the `L²` translates of one of the seven fields have joint time regularity of order `n`.

## Main results

* `trace_zero`, `free_div`, `free_test`, `pressure_test`: the differentiated area constraint and
  the passage between `L²` membership in `free`, `freeᗮ` and pointwise divergence and curl.
* `full.unit`, `full.recover`, `compute_smooth`: invertibility of the mass operator, the abstract
  acceleration formula and its smooth dependence on the data.
* `accel_eq`, `curl_zero`: the acceleration formula for the flow, and `rot (Fᵀ (W - θ e₂)) = 0`.
* `acceleration`, `all_levels`, `jointly`: the induction on time regularity and joint smoothness.

Companion: "Acceleration from a coercive operator" (p. 67) and "An induction on time regularity"
(p. 68).
-/

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}

/-- `trace2 F G = tr (G · adj F) = tr ((adj F) G)` for matrix fields `F`, `G` on the plane: the
trace of `spatial F G`, the sum of its two diagonal entries. With `F` the deformation gradient and
`G = F_t` this is the first time derivative of `det F`. -/
def trace2 (F G : Mat Plane T) : Scalar T :=
  (spatial F G).1.1 + (spatial F G).2.2

/-- Time derivative of the trace: if `G` is the time derivative of `F` and `L` that of `G`, entry by
entry in the integral sense of `Step`, then `tr ((adj F) G)` has time derivative
`tr ((adj F) L) + 2 det G`. -/
lemma trace_evolves {F G L : Mat Plane T} (a : Evolves ht F G) (b : Evolves ht G L) :
    Step ht (trace2 F G) (trace2 F L + det G + det G) := by
  have i := ((b.x.x.mul a.y.y).add (b.x.y.mul a.y.x.neg)).add
    ((b.y.x.mul a.x.y.neg).add (b.y.y.mul a.x.x))
  have e : ((L.1.1*F.2.2+G.1.1*G.2.2)+(L.1.2*(-F.2.1)+G.1.2*(-G.2.1)))+
      ((L.2.1*(-F.1.2)+G.2.1*(-G.1.2))+(L.2.2*F.1.1+G.2.2*G.1.1)) =
      trace2 F L + det G + det G := by
    simp only [trace2,spatial,product,cof,turn,det,times,pair]
    ring
  have k : trace2 F G = G.1.1 * F.2.2 + G.1.2 * -F.2.1 +
      (G.2.1 * -F.1.2 + G.2.2 * F.1.1) := by
    simp only [trace2,spatial,product,cof,turn,times,pair]
    ring
  rw [e,←k] at i
  exact i

/-- The vector field `(adj F) W + 2 𝒥(V)` built from a triple `X = (X, V, W)` on the plane, where
`F = I + DX` is the deformation gradient, `adj F` its adjugate (`cof`) and
`𝒥(V) = (V₁ ∂₂V₂, -(V₁ ∂₁V₂))` the quadratic flux (`flux`), whose divergence is `det DV`. -/
def divergenceField (X : Body Plane T) : Vec Plane T :=
  times (cof (frame idP X.1)) X.2.2 + flux idP X.2.1 + flux idP X.2.1

variable {X : Body Plane T}

/-- If all six components of the triple `X` are `C^∞` maps from the plane to `C([0,T],ℝ)`, then so
are both components of `divergenceField X`. -/
lemma niceField (k : Nice X) : Good (divergenceField X) :=
  ((((k.a.frame idP).cof.times k.c).add (k.b.flux idP)).add (k.b.flux idP))

/-- First derivative of the area constraint: if `X = (X, V, W)` is a smooth triple of time
derivatives (`Motion`, `Nice`) and `det (I + DX) = 1`, then `tr ((adj F) DV) = 0` with
`F = I + DX`. -/
lemma trace_zero (h : Motion ht X) (k : Nice X) (e : area idP X.1 = 1) :
    trace2 (frame idP X.1) (D idP X.2.1) = 0 := by
  have i := (h.pos.frame k.a k.b idP).det
  unfold area at e
  rw [e] at i
  exact i.unique (Step.one ht)

/-- Twice differentiating the area constraint gives an exact divergence law: if `X = (X, V, W)` is
a smooth triple of time derivatives (`Motion`, `Nice`) on the plane with `det (I + DX) = 1`, then
`div ((adj F) W + 2 𝒥(V)) = 0` with `F = I + DX`, that is `div (divergenceField X) = 0`. -/
lemma free_div (h : Motion ht X) (k : Nice X) (e : area idP X.1 = 1) :
    div idP (divergenceField X) = 0 := by
  have q := trace_evolves (h.pos.frame k.a k.b idP) (h.vel.D k.b k.c idP)
  rw [trace_zero h k e] at q
  have d : div idP (times (cof (frame idP X.1)) X.2.2) =
      trace2 (frame idP X.1) (D idP X.2.2) := by
    have a := piola idP k.a k.c
    simp only [area,frame_add idP k.a k.c] at a
    simp only [trace2,spatial,product,cof,turn,det,times,pair,Prod.fst_add,Prod.snd_add] at a ⊢
    linear_combination -a
  have g := (k.a.frame idP).cof.times k.c
  have f := k.b.flux idP
  rw [divergenceField,div_add _ (g.add f) f,div_add _ g f,d,div_flux _ k.b]
  exact q.unique (Step.zero ht)

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}

variable {x : Vec Plane T} {v : Plane → HV} {t : Time T}

/-- From pointwise to weak divergence-free. Fix a time `t`. Let `x` be a vector field on the plane
with `C^∞` components, and `v : ℝ² → L²(ℝ²;ℝ²)` a `C^∞` map such that `v p` is the class of the
translate `z ↦ x (p + z) t` for every `p`. If `div x = 0`, then `v p` lies in the solenoidal
subspace `free` for every `p`. The integration by parts against gradients uses derivatives of `v`
in the translation parameter. -/
lemma free_test (k : Good x) (h : ContDiff ℝ ∞ v)
    (e : ∀ p, Realizes idP x p t (v p)) (d : div idP x = 0) (p : Plane) :
    v p ∈ free := by
  have a : Represents idP (⇑left ∘ v) (⇑(timeEval t) ∘ x.1) := fun q => (e q).fst
  have b : Represents idP (⇑right ∘ v) (⇑(timeEval t) ∘ x.2) := fun q => (e q).snd
  have i := left.contDiff.comp h
  have j := right.contDiff.comp h
  have c := Representatives_col a (i.differentiable (by simp))
    (((timeEval t).contDiff.comp k.x).differentiable (by simp)) (idP ex)
  have f := Representatives_col b (j.differentiable (by simp))
    (((timeEval t).contDiff.comp k.y).differentiable (by simp)) (idP ey)
  rw [column_map k.x] at c
  rw [column_map k.y] at f
  have w : column (idP ex) (⇑left ∘ v) p + column (idP ey) (⇑right ∘ v) p = 0 := by
    apply Lp.ext
    apply (Lp.coeFn_add _ _).trans
    apply ((c p).add (f p)).trans
    apply EventuallyEq.trans _ (Lp.coeFn_zero ℝ 2 volume).symm
    exact Eventually.of_forall fun z => congrArg (fun y : Scalar T => y (p+idP z) t) d
  apply check_free
  intro u y z m n
  have l := congrArg (fun r : H => ⟪r,u⟫) w
  rw [inner_add_left,inner_zero_left] at l
  change ⟪(⇑left ∘ v) p,y⟫+⟪(⇑right ∘ v) p,z⟫ = 0
  linarith only [l,(a.orbit.along i p ex).integrate m,(b.orbit.along j p ey).integrate n]

/-- From `L²` gradients to pointwise curl-free. Fix a time `t`. Let `x` be a vector field on the
plane with `C^∞` components, and `v : ℝ² → L²(ℝ²;ℝ²)` a `C^∞` map such that `v p` is the class of
the translate `z ↦ x (p + z) t` for every `p`. If every translate of `x` at every time is
realized by an element of `freeᗮ` (`Located idP freeᗮ x`), then `∂₁x₂ - ∂₂x₁ = 0` at `(p, t)` for
every `p`. -/
lemma pressure_test (k : Good x) (h : ContDiff ℝ ∞ v)
    (e : ∀ p, Realizes idP x p t (v p)) (d : Located idP freeᗮ x) (p : Plane) :
    rot idP x p t = 0 := by
  have a : Represents idP (⇑left ∘ v) (⇑(timeEval t) ∘ x.1) := fun q => (e q).fst
  have b : Represents idP (⇑right ∘ v) (⇑(timeEval t) ∘ x.2) := fun q => (e q).snd
  have w : vector ((⇑left ∘ v) p) ((⇑right ∘ v) p) ∈ freeᗮ := d.member (e p)
  have l := curl (p:=p) a b (left.contDiff.comp h) (right.contDiff.comp h)
    ((timeEval t).contDiff.comp k.x) ((timeEval t).contDiff.comp k.y) w
  rw [column_map k.x,column_map k.y] at l
  exact l

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}

/-- The operator `A_F* : L²(ℝ²;ℝ²) → 𝒱`, `y ↦ P (Fᵀ y)`, for a matrix `F` of bounded continuous
coefficients: multiplication by the transpose followed by the orthogonal projection `P` onto the
solenoidal subspace `𝒱 = free`. It is the Hilbert adjoint of `restrictSol F` (`dual_eq`). -/
def dual (F : Quad Coeff) := free.orthogonalProjectionOnto.comp (op (turn F))
/-- The mass operator `M_F = A_F* A_F : 𝒱 → 𝒱` on the solenoidal space, where
`A_F = restrictSol F` is multiplication by `F` and `A_F* = dual F`; it satisfies
`⟪M_F u, u⟫ = ‖F u‖²`. -/
def mass (F : Quad Coeff) := (dual F).comp (restrictSol F)
/-- The coefficient matrix `F` has determinant `1` at every point of the plane. -/
def full (F : Quad Coeff) := ∀ z, det (val F z) = 1
variable {F : Quad Coeff}

/-- If `det F = 1` everywhere, then multiplication by the adjugate inverts multiplication by `F` on
the left: `(adj F) (F x) = x` for every `x ∈ L²(ℝ²;ℝ²)`. -/
lemma full.left (h : full F) (x : HV) : op (cof F) (op F x) = x := by
  apply pos_ext
  filter_upwards [matrix_eq (cof F) (op F x),matrix_eq F x] with z a b
  change pos (matrix _ _) z = _
  rw [a]
  change times (cof (val F z)) (pos (matrix F x) z) = _
  rw [b,cof_times,h z]
  simp [byScalar]

/-- If `det F = 1` everywhere, then `F ((adj F) x) = x` for every `x ∈ L²(ℝ²;ℝ²)`. -/
lemma full.right (h : full F) (x : HV) : op F (op (cof F) x) = x := by
  apply pos_ext
  filter_upwards [matrix_eq F (op (cof F) x),matrix_eq (cof F) x] with z a b
  change pos (matrix _ _) z = _
  rw [a]
  change times (val F z) (pos (matrix (cof F) x) z) = _
  rw [b]
  change times (val F z) (times (cof (val F z)) (pos x z)) = _
  rw [times_cof,h z]
  simp [byScalar]

/-- `dual F` is the Hilbert adjoint of `restrictSol F`, multiplication by `F` on the solenoidal
space. -/
lemma dual_eq (F : Quad Coeff) : dual F = adjoint (restrictSol F) :=
  ContinuousLinearMap.ext fun y => (restrictSol_adj F y).symm

/-- If `det F = 1` everywhere, the mass operator `M_F` is invertible in the algebra of bounded
operators on the solenoidal space. It is coercive: `⟪M_F u, u⟫ = ‖F u‖² ≥ ‖u‖² / r²` with
`r = 1 + ‖op (cof F)‖`, because `u = (adj F) (F u)`. -/
lemma full.unit (h : full F) : IsUnit (mass F) := by
  let r := 1+‖op (cof F)‖
  have p : 0 < r := by dsimp [r]; positivity
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c:=⟨(r^2)⁻¹,by positivity⟩)
    (by change (0:ℝ) < (r^2)⁻¹; positivity)
  intro x
  have e : ‖x‖ ≤ r * ‖restrictSol F x‖ :=
    calc
      ‖x‖ = ‖op (cof F) (op F x.val)‖ := by rw [h.left];rfl
      _ ≤ ‖op (cof F)‖ * ‖op F x.val‖ := (op (cof F)).le_opNorm _
      _ ≤ r * ‖restrictSol F x‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  change ‖x‖ ^ 2 * (r^2)⁻¹ ≤ ‖⟪dual F (restrictSol F x),x⟫‖
  rw [dual_eq,adjoint_inner_left,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),
    ←div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) e _

/-- The right side of the acceleration formula: `compute F G b = A_F M_F⁻¹ A_F* (b + F G) - F G`
for a coefficient matrix `F` and `G, b ∈ L²(ℝ²;ℝ²)`, where `A_F = restrictSol F`,
`A_F* = dual F`, `M_F = mass F`. The inverse is `Ring.inverse`, which is `0` when `M_F` is not
invertible. In the application `G = 2 𝒥(V)` and `b = (0, θ)`. -/
def compute (F : Quad Coeff) (G b : HV) : HV :=
  restrictSol F (Ring.inverse (mass F) (dual F (b + op F G))) - op F G

/-- Abstract acceleration formula. Let `det F = 1` everywhere and `a, G, b ∈ L²(ℝ²;ℝ²)`. If
`(adj F) a + G` is solenoidal and `Fᵀ (a - b)` is orthogonal to the solenoidal fields, then
`a = A_F M_F⁻¹ A_F* (b + F G) - F G`, that is `compute F G b = a`. -/
theorem full.recover (h : full F) {a G b : HV}
    (u : op (cof F) a + G ∈ free) (w : op (turn F) (a-b) ∈ freeᗮ) :
    compute F G b = a := by
  let x : Sol := ⟨_,u⟩
  have e : restrictSol F x = a + op F G := by
    change op F (op (cof F) a + G) = _
    rw [map_add,h.right]
  have d : dual F (a-b) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr w
  rw [map_sub,sub_eq_zero] at d
  have i : mass F x = dual F (b + op F G) := by
    change dual F (restrictSol F x) = _
    rw [e,map_add,d,map_add]
  have j : Ring.inverse (mass F) (mass F x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ h.unit) x
  rw [compute,← i,j,e,add_sub_cancel_right]

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}

/-- The map `F ↦ dual F`, from coefficient matrices to bounded operators `L²(ℝ²;ℝ²) → 𝒱`, is
`C^∞` (it is continuous and linear in `F`). -/
lemma dual_smooth : ContDiff ℝ ∞ dual := by
  unfold dual turn
  fun_prop

/-- The map `F ↦ mass F`, from coefficient matrices to bounded operators on the solenoidal space,
is `C^∞` (it is a continuous quadratic map). -/
lemma mass_smooth : ContDiff ℝ ∞ mass :=
  dual_smooth.clm_comp restrictSol.contDiff

/-- On a real Banach space `E`, operator inversion `Ring.inverse` on the bounded operators
`E → E` is `C^∞` at every invertible operator `A`. This is `contDiffAt_ringInverse` specialized
to the algebra of bounded operators on `E`, with an `IsUnit` hypothesis. -/
lemma inv_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Hom E E) (h : IsUnit A) : ContDiffAt ℝ ∞ Ring.inverse A :=
  contDiffAt_ringInverse ℝ h.unit

/-- The map `(F, G, b) ↦ compute F G b` is `C^∞` at every point `(F, G, b)` at which `det F = 1`
everywhere on the plane, since there the mass operator is invertible. -/
lemma compute_smooth (z : Quad Coeff × HV × HV) (h : full z.1) :
    ContDiffAt ℝ ∞ (fun y : Quad Coeff × HV × HV => compute y.1 y.2.1 y.2.2) z := by
  have a : ContDiffAt ℝ ∞ Ring.inverse (mass z.1) := inv_reg _ h.unit
  have i := a.comp z (mass_smooth.comp contDiff_fst).contDiffAt
  have j : ContDiffAt ℝ ∞ (fun y : Quad Coeff × HV × HV => op y.1 y.2.1) z := by fun_prop
  exact ((restrictSol.contDiff.comp contDiff_fst).contDiffAt.clm_apply
    (i.clm_apply ((dual_smooth.comp contDiff_fst).contDiffAt.clm_apply
      ((contDiffAt_snd.snd).add j)))).sub j

/-- The `L²` representative of the quadratic flux `𝒥(V) = (V₁ ∂₂V₂, -(V₁ ∂₁V₂))` of the velocity at
the base point `p` and time `t`, read off from the family `u`: the `L²` entry `(u v₁ p).1 t`
multiplied by the second entry of `gradC u v₂ p t`, and minus its product with the first entry.
When `u` matches `f` these are the translates of `V₁`, `∂₂V₂` and `∂₁V₂` (`realizes_flux`). -/
def fluxV (u : Piece → Converge.View T) (p : Plane) (t : Time T) : HV :=
  vector (multiply (gradC u v₂ p t).2 ((u v₁ p).1 t))
    (-(multiply (gradC u v₂ p t).1 ((u v₁ p).1 t)))

variable {u : Piece → Converge.View T} {f : Piece → Scalar T}

/-- `Fits ht n u x` says that the `L²` translates of the piece `x` have joint regularity of order
`n`: the family `(t, p) ↦ (u x p).1 t ∈ L²(ℝ²)` is `Regular ht n`, that is, it is `C^∞` in `p` for
each `t ∈ [0,T]`, and each of its iterated directional derivatives in `p` is jointly `C^n` in
`(t, p)` on `(0,T) × ℝ²`. -/
def Fits (ht : 0<T) (n : ℕ) (u : Piece → Converge.View T) (x : Piece) :=
  Regular ht n (row (square (u x)))

/-- Order zero holds for every piece: if `u` matches `f` (each `u x` is `C^∞` and depicts `f x`),
then `Fits ht 0 u x`. -/
lemma Fits.base (ht : 0<T) (m : Matches u f) (x : Piece) : Fits ht 0 u x :=
  row_zero ht (toH.contDiff.comp (m x).1)

/-- If `u` matches `f` and the `L²` translates of the piece `x` have joint regularity of order
`n`, then so do its bounded continuous translates `(t, p) ↦ (u x p).2 t`, with values in the
bounded continuous functions under the sup norm. -/
lemma Fits.sup {x : Piece} (i : Fits ht n u x) (m : Matches u f) :
    Regular ht n (row (Temporal.sup (u x))) :=
  Regular.sup i (m x).2 (m x).1

/-- If `u` matches `f` and the piece `x` has joint regularity of order `n`, then so does the
gradient of its bounded continuous translates, `(t, p) ↦ gradC u x p t`, the pair of translates of
`∂₁ (f x)` and `∂₂ (f x)`. -/
lemma Fits.grad {x : Piece} (i : Fits ht n u x) (m : Matches u f) :
    Regular ht n (fun t p => gradC u x p t) := by
  have e (v : Plane) : Regular ht n (fun t p => (column v (u x) p).2 t) := by
    have a := (i.sup m).col v
    rw [Temporal.sup,row_col (toC.contDiff.comp (m x).1),column_map (m x).1] at a
    exact a
  exact (e ex).pair (e ey)

/-- If `u` matches `f` and both displacement components `d₁`, `d₂` have joint regularity of order
`n`, then so does the coefficient matrix `(t, p) ↦ frameC u p t` of translates of the deformation
gradient `F = I + DX`. -/
lemma Fits.frame (a : Fits ht n u d₁) (b : Fits ht n u d₂) (m : Matches u f) :
    Regular ht n (fun t p => frameC u p t) :=
  ((a.grad m).pair (b.grad m)).comp (g:=fun x => unit+x) (contDiff_const.add contDiff_id)

/-- If `u` matches `f` and both velocity components `v₁`, `v₂` have joint regularity of order `n`,
then so does the `L²` flux `(t, p) ↦ fluxV u p t`. -/
lemma Fits.flux (a : Fits ht n u v₁) (b : Fits ht n u v₂) (m : Matches u f) :
    Regular ht n (fun t p => fluxV u p t) :=
  (Regular.pair (b.grad m) a).comp
    (g:=fun z : Duo Coeff × H => pack (multiply z.1.2 z.2,-(multiply z.1.1 z.2))) (by fun_prop)

/-- If the pieces `x` and `y` have joint regularity of order `n`, then so does the `L²` vector field
`(t, p) ↦ hvec u x y p t ∈ L²(ℝ²;ℝ²)` with components `(u x p).1 t` and `(u y p).1 t`. -/
lemma Fits.vector {x y : Piece} (a : Fits ht n u x) (b : Fits ht n u y) :
    Regular ht n (fun t p => hvec u x y p t) :=
  (Regular.pair a b).map pack

/-- Gain of one time derivative: if `u` matches `f`, the field `f y` is the time derivative of
`f x` (`Step`), and both pieces `x` and `y` have joint regularity of order `n`, then `x` has joint
regularity of order `n + 1`. -/
lemma Fits.step {x y : Piece} (a : Fits ht n u x) (b : Fits ht n u y) (m : Matches u f)
    (h : Step ht (f x) (f y)) : Fits ht (n+1) u x :=
  gain (toH.contDiff.comp (m x).1) (toH.contDiff.comp (m y).1)
    (square_step (m y).1 (m x).2 (m y).2 h) a b

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}
variable {u : Piece → Converge.View T} {f : Piece → Scalar T}
variable (m : Matches u f) (e : Exact idP {0} ht (f temp) (body f))

/-- The `L²` representative of `(adj F) W + 2 𝒥(V)` at the base point `p` and time `t`: the adjugate
of the coefficient matrix `frameC u p t` applied to the acceleration translate `hvec u a₁ a₂ p t`,
plus twice `fluxV u p t`. When `u` matches `f` it realizes `divergenceField (body f)`
(`realizes_test`). -/
def testV (u : Piece → Converge.View T) (p : Plane) (t : Time T) : HV :=
  op (cof (frameC u p t)) (hvec u a₁ a₂ p t) + fluxV u p t + fluxV u p t

include m

/-- If `u` matches `f`, then every field `f x` is a `C^∞` map from the plane to `C([0,T],ℝ)`. -/
lemma regular_field (x : Piece) : Reg (f x) := (m x).2.smooth (m x).1

/-- If `u` matches `f`, then all six components of the triple `body f = (X, V, W)` are `C^∞` maps
from the plane to `C([0,T],ℝ)`. -/
lemma regular_body : Nice (body f) :=
  ⟨⟨regular_field m d₁,regular_field m d₂⟩,⟨regular_field m v₁,regular_field m v₂⟩,
    ⟨regular_field m a₁,regular_field m a₂⟩⟩

/-- If `u` matches `f`, then `fluxV u p t` is the `L²` class of the translate `z ↦ 𝒥(V)(p + z, t)`
of the quadratic flux of the velocity `V = (f v₁, f v₂)`. -/
lemma realizes_flux (p : Plane) (t : Time T) :
    Realizes idP (flux idP (body f).2.1) p t (fluxV u p t) := by
  have w (x : Plane) :
      ⇑(act ((column x (u v₂) p).2 t) ((u v₁ p).1 t)) =ᵐ[volume] fun z =>
        (f v₁ (p+idP z) t * column x (f v₂) (p+idP z) t) := by
    apply (act_of_eq _ ((m v₁).2.square t p)).trans
    exact Eventually.of_forall fun z =>
      (congrArg (fun a => a * f v₁ (p+idP z) t) (m.derivative p t v₂ x z)).trans (mul_comm _ _)
  exact Realizes.mk (w ey) ((Lp.coeFn_neg _).trans (w ex).neg)

/-- If `u` matches `f`, then `testV u p t` is the `L²` class of the translate at `(p, t)` of the
field `divergenceField (body f) = (adj F) W + 2 𝒥(V)`. -/
lemma realizes_test (p : Plane) (t : Time T) :
    Realizes idP (divergenceField (body f)) p t (testV u p t) := by
  have a : Realizes idP (times (cof (frame idP (body f).1)) (body f).2.2) p t
      (op (cof (frameC u p t)) (hvec u a₁ a₂ p t)) :=
    (m.pair p t a₁ a₂).op (fun z => congrArg cof (m.frame p t z))
  exact (a.add (realizes_flux m p t)).add (realizes_flux m p t)

include e

/-- If `u` matches `f` and `body f` solves the exact material equations with temperature `f temp`,
then the coefficient matrix `frameC u p t` has determinant `1` at every point, for all `p` and
`t`. -/
lemma frame_full (p : Plane) (t : Time T) : full (frameC u p t) := by
  intro z
  rw [m.frame]
  exact congrArg (fun g : Scalar T => g (p+z) t) e.area

/-- If `u` matches `f` and `body f` solves the exact material equations with temperature `f temp`,
then `testV u p t`, the `L²` translate of `(adj F) W + 2 𝒥(V)`, is solenoidal for all `p` and
`t`. -/
lemma test_free (p : Plane) (t : Time T) : testV u p t ∈ free := by
  have b := Fits.base ht m
  have a := (b d₁).frame (b d₂) m
  have j := (b v₁).flux (b v₂) m
  have k := (b a₁).vector (b a₂)
  have c : ContDiff ℝ ∞ (fun p => testV u p t) :=
    ((((a.pair k).pair j).comp
      (g:=fun x : (Quad Coeff × HV) × HV => op (cof x.1.1) x.1.2 + x.2 + x.2)
      (by unfold cof; fun_prop))).space t
  exact free_test (niceField (regular_body m)) c (fun q => realizes_test m q t)
    (free_div e.path (regular_body m) e.area) p

/-- The acceleration formula for the flow. If `u` matches `f` and `body f = (X, V, W)` solves the
exact material equations with temperature `θ = f temp`, then for every base point `p` and time `t`
the `L²` translate of the acceleration is `A_F M_F⁻¹ A_F* (θ e₂ + F G) - F G`, where `F` is the
translated deformation gradient `frameC u p t`, `G = 2 𝒥(V)` is twice `fluxV u p t`, and `θ e₂` is
the translate of the buoyancy `(0, θ)`. -/
theorem accel_eq (p : Plane) (t : Time T) :
    compute (frameC u p t) (fluxV u p t + fluxV u p t) (vector 0 ((u temp p).1 t)) =
      hvec u a₁ a₂ p t := by
  apply (frame_full m e p t).recover _ (e.mom.member (m.pull p t))
  rw [←add_assoc]
  exact test_free m e p t

/-- If `u` matches `f` and `body f = (X, V, W)` solves the exact material equations with temperature
`θ = f temp`, then the pulled back force `Fᵀ (W - (0, θ))` has vanishing scalar curl,
`∂₁ (·)₂ - ∂₂ (·)₁ = 0`, at every point of the plane and every time in `[0,T]`. -/
lemma curl_zero : rot idP (pull idP (f temp) (body f)) = 0 := by
  have b := Fits.base ht m
  have a := (b d₁).frame (b d₂) m
  have k := (b a₁).vector (b a₂)
  have i := regular_body m
  funext p
  apply ContinuousMap.ext
  intro t
  have c : ContDiff ℝ ∞ (fun p => Converge.projected u p t) :=
    (((a.pair k).pair (b temp)).comp
      (g:=fun x : (Quad Coeff × HV) × H => op (turn x.1.1) (x.1.2-pack (0,x.2)))
      (by unfold turn; fun_prop)).space t
  exact pressure_test ((i.a.frame idP).turn.times (i.net (regular_field m temp)))
    c (fun q => m.pull q t) e.mom p

end Temporal

end
end BoussinesqWholePlane.Fiber

namespace BoussinesqWholePlane.Fiber
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Endpoint
namespace Temporal
open Converge Piece
variable {T : ℝ} {ht : 0<T} {n : ℕ}
variable {u : Piece → Converge.View T} {f : Piece → Scalar T}
variable (m : Matches u f) (e : Exact idP {0} ht (f temp) (body f))

include m e
/-- Inductive step for the acceleration. Let `u` match `f` and let `body f` solve the exact
material equations with temperature `f temp`. If the displacement, the velocity and the
temperature (pieces `d₁ d₂ v₁ v₂ temp`) have joint regularity of order `n`, then so do both
acceleration components `a₁`, `a₂`, by the formula `accel_eq` and the smoothness of `compute`. -/
lemma acceleration (d : Fits ht n u d₁) (r : Fits ht n u d₂) (v : Fits ht n u v₁)
    (k : Fits ht n u v₂) (a : Fits ht n u temp) :
    Fits ht n u a₁ ∧ Fits ht n u a₂ := by
  have j := d.frame r m
  have c := v.flux k m
  have l := c.comp (g:=fun x => x+x) (contDiff_id.add contDiff_id)
  have w : Regular ht n (fun t p => vector 0 ((u temp p).1 t)) :=
    Regular.comp a (g:=fun x => pack (0,x)) (by fun_prop)
  have i : Regular ht n (fun t p => hvec u a₁ a₂ p t) := by
    apply ((j.pair (l.pair w)).compAt (g:=fun z : Quad Coeff × HV × HV => compute z.1 z.2.1 z.2.2)
      (fun t p => compute_smooth _ (frame_full m e p t))).congr
    exact fun t p => accel_eq m e p t
  exact ⟨i.map left,i.map right⟩

variable (a : Step ht (f temp) 0)
include a

/-- Differentiating the material paths and solving the instantaneous projected
equation gives arbitrary joint regularity, including that of the L² translates: if `u` matches
`f`, `body f` solves the exact material equations with temperature `f temp`, and the temperature
is constant in time (`Step ht (f temp) 0`), then every piece `x` satisfies `Fits ht n u x` for
every `n`. -/
theorem all_levels (n : ℕ) : ∀ x, Fits ht n u x := by
  induction n with
  | zero => exact Fits.base ht m
  | succ n ih =>
    have d := (ih d₁).step (ih v₁) m e.path.pos.x
    have r := (ih d₂).step (ih v₂) m e.path.pos.y
    have v := (ih v₁).step (ih a₁) m e.path.vel.x
    have k := (ih v₂).step (ih a₂) m e.path.vel.y
    have y : Fits ht (n+1) u temp := row_constant ht _ (toH.contDiff.comp (m temp).1)
      (square_steady (m temp).2 a)
    obtain ⟨l,g⟩ := acceleration m e d r v k y
    intro x
    cases x
    · exact d
    · exact r
    · exact v
    · exact k
    · exact l
    · exact g
    · exact y

/-- Joint smoothness. If `u` matches `f`, `body f` solves the exact material equations with
temperature `f temp`, and the temperature is constant in time, then each of the seven fields is
jointly smooth: `(t, p) ↦ f x p t` (with `t` clamped to `[0,T]`) is `C^∞` on `(0,T) × ℝ²`. -/
theorem jointly (x : Piece) : ContDiffOn ℝ ∞ (realTime ht (row (f x))) (cylinder T) := by
  apply contDiffOn_infty.mpr
  exact fun n => (Regular.scalar (all_levels m e a n x) (m x).2 (m x).1).joint

end Temporal

end
end BoussinesqWholePlane.Fiber
