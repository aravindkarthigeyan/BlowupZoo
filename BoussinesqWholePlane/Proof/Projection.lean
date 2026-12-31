/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Hilbert

/-! # Estimating the projection of a compact curl

The orthogonal projection of `L²(ℝ²; ℝ²)` onto the closure of the space `streams` of rotated
gradients `(∂_y u, -∂_x u)` is controlled, for a continuous vector field `(p, q)` supported in the
box `Q = [-1,1]²`, by the `L²(Q)` norm of its scalar curl `∂_x q - ∂_y p`. The proof integrates by
parts against a stream function `u` (the boundary terms vanish because `p` vanishes on the sides
`y = ±1` and `q` on the sides `x = ±1` of `Q`), applies the duality estimate `dual_box` for the
mean-zero function `∂_x q - ∂_y p` (constant `8`, derived from the Poincaré inequality on `Q`),
and concludes with the abstract Hilbert-space lemma `projection_bound`.

Throughout, `σ` is Lebesgue measure restricted to `I = [-1,1]`, so `σ.prod σ` is Lebesgue measure
restricted to `Q`, while integrals written without a measure are over the whole plane.

## Main definitions

* `project`: the orthogonal projection of `VectorL2` onto the closure of `streams`.
* `CurlData p q a b`: a continuous field `(p, q)` vanishing outside `Q`, with `p = 0` on `y = ±1`
  and `q = 0` on `x = ±1`, and with continuous cross derivatives `a = ∂_x q` and `b = ∂_y p`.

## Main results

* `CurlData.pairing`: integration by parts, `∫_Q (a - b) u = ∫ (p ∂_y u - q ∂_x u)`.
* `scalar_pair`: the `L²` inner product of two classes is the integral of the product of any
  representatives.
* `compact_curl_projection`: `‖project F‖² ≤ 8 ∫_Q (a - b)²` for `F` represented by `(p, q)`.
-/

namespace BoussinesqWholePlane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
noncomputable section

/-- The orthogonal projection of `VectorL2 = L²(ℝ²; ℝ²)` onto the closure of the subspace
`streams`, whose elements are the square-integrable fields `(∂_y u, -∂_x u)` with `u` a function
on the plane having continuous partial derivatives (see `Gradient`). It is a continuous linear
map of `VectorL2` to itself. -/
def project : VectorL2 →L[ℝ] VectorL2 := streams.topologicalClosure.starProjection

/-- `CurlData p q a b` packages a continuous vector field `(p, q)` on the plane, supported in the
box `Q = [-1,1]²`, together with its two cross derivatives `a = ∂_x q` and `b = ∂_y p`, so that
`a - b` is the scalar curl of `(p, q)`. Only these two partial derivatives are assumed to exist;
they are continuous, `p` vanishes on the lines `y = ±1` and `q` on the lines `x = ±1`. -/
structure CurlData (p q a b : ℝ × ℝ → ℝ) : Prop where
  /-- The first component `p` is continuous on the plane. -/
  hp : Continuous p
  /-- The second component `q` is continuous on the plane. -/
  hq : Continuous q
  /-- The function `a` (the derivative `∂_x q`) is continuous on the plane. -/
  ha : Continuous a
  /-- The function `b` (the derivative `∂_y p`) is continuous on the plane. -/
  hb : Continuous b
  /-- At every point `(x, y)` of the plane, `q` is differentiable in its first variable with
  derivative `a (x, y)`. -/
  dx : ∀ x y, HasDerivAt (fun t => q (t,y)) (a (x,y)) x
  /-- At every point `(x, y)` of the plane, `p` is differentiable in its second variable with
  derivative `b (x, y)`. -/
  dy : ∀ x y, HasDerivAt (fun t => p (x,t)) (b (x,y)) y
  /-- `p` vanishes on the two horizontal lines `y = -1` and `y = 1` (for every real `x`). -/
  px : ∀ x, p (x,-1) = 0 ∧ p (x,1) = 0
  /-- `q` vanishes on the two vertical lines `x = -1` and `x = 1` (for every real `y`). -/
  qy : ∀ y, q (-1,y) = 0 ∧ q (1,y) = 0
  /-- Both `p` and `q` vanish outside the closed box `Q = [-1,1]²`. -/
  supp : ∀ z ∉ Q, p z = 0 ∧ q z = 0

variable {p q a b u v w : ℝ × ℝ → ℝ}

/-- Integration by parts for a compactly supported curl: if `h : CurlData p q a b` and `u` has
continuous partial derivatives `v = ∂_x u`, `w = ∂_y u` on the plane (`Gradient u v w`), then
`∫_Q (a - b) u = ∫ p w + ∫ q (-v)`, where the left side is over the box `Q = [-1,1]²` and the
right side over the whole plane. Thus the curl `a - b` tested against `u` equals the `L²`
pairing of `(p, q)` with the rotated gradient `(∂_y u, -∂_x u)`. -/
theorem CurlData.pairing (h : CurlData p q a b) (g : Gradient u v w) :
    (∫ z, (a z-b z)*u z ∂σ.prod σ) = (∫ z, p z*w z) + ∫ z, q z*(-v z) := by
  have e := curl_mean (p:=p*u) (q:=q*u)
    (a:=fun z => a z*u z+q z*v z) (b:=fun z => b z*u z+p z*w z)
    ((h.ha.mul g.base).add (h.hq.mul g.first)) ((h.hb.mul g.base).add (h.hp.mul g.second))
    (fun x y => (h.dx x y).mul (g.dx x y)) (fun x y => (h.dy x y).mul (g.dy x y))
    (fun x => by simp [(h.px x).1,(h.px x).2]) (fun y => by simp [(h.qy y).1,(h.qy y).2])
  have e' : (∫ z, (a z-b z)*u z - (p z*w z + q z*(-v z)) ∂σ.prod σ) = 0 := by
    rw [← e]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring)
  have i₁ : Integrable (fun z => (a z-b z)*u z) (σ.prod σ) :=
    box_int ((h.ha.sub h.hb).mul g.base)
  have i₂ : Integrable (fun z => p z*w z) (σ.prod σ) := box_int (h.hp.mul g.second)
  have i₃ : Integrable (fun z => q z*(-v z)) (σ.prod σ) := box_int (h.hq.mul g.first.neg)
  rw [integral_sub i₁ (show Integrable (fun z => p z*w z + q z*(-v z)) (σ.prod σ) from
    i₂.add i₃), integral_add i₂ i₃,sub_eq_zero] at e'
  rw [e',box_eq,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f:=fun z => p z*w z) (by intro z hz; rw [(h.supp z hz).1,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (f:=fun z => q z*(-v z)) (by intro z hz; rw [(h.supp z hz).2,zero_mul])]

/-- The inner product of two elements `x`, `y` of `ScalarL2 = L²(ℝ²)` equals `∫ p q` over the
plane, for any functions `p`, `q` agreeing almost everywhere with `x`, `y` respectively. -/
theorem scalar_pair {x y : ScalarL2} (h : ⇑x =ᵐ[volume] p) (k : ⇑y =ᵐ[volume] q) :
    ⟪x,y⟫ = ∫ z, p z*q z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,k] with z hz hq
  rw [Real.inner_apply,hz,hq]

/-- Projection estimate for a compactly supported curl: if `h : CurlData p q a b` (so `(p, q)`
is continuous, supported in `Q = [-1,1]²`, with `a = ∂_x q` and `b = ∂_y p`) and `F : VectorL2`
has components almost everywhere equal to `p` and `q`, then the projection of `F` onto the
closure of `streams` satisfies `‖project F‖² ≤ 8 ∫_Q (a - b)²`, the integral being over `Q` only.
So the component of `F` in the closed span of rotated gradients is small when the curl `a - b` is
small in `L²(Q)`. Used in the proof of `material_curl_bound`. -/
theorem compact_curl_projection (h : CurlData p q a b) (F : VectorL2)
    (hp : ⇑F.fst =ᵐ[volume] p) (hq : ⇑F.snd =ᵐ[volume] q) :
    ‖project F‖^2 ≤ 8 * ∫ z, (a z-b z)^2 ∂σ.prod σ := by
  let C := 8 * ∫ z, (a z-b z)^2 ∂σ.prod σ
  have main (Y : VectorL2) (hy : Y ∈ streams) : ⟪F,Y⟫^2 ≤ C * ‖Y‖^2 := by
    obtain ⟨u,v,w,g,k,l⟩ := hy
    have t := dual_box g (r:=fun z => a z-b z) (h.ha.sub h.hb)
      (curl_mean h.ha h.hb h.dx h.dy h.px h.qy)
    rw [h.pairing g] at t
    rw [WithLp.prod_inner_apply]
    change (⟪F.fst,Y.fst⟫ + ⟪F.snd,Y.snd⟫)^2 ≤ _
    rw [scalar_pair hp k, scalar_pair hq l,WithLp.prod_norm_sq_eq_of_L2]
    obtain ⟨iv,ev⟩ := scalar_components l
    obtain ⟨iw,ew⟩ := scalar_components k
    simp only [neg_sq] at iv ev
    rw [ev,ew]
    apply t.trans
    rw [box_eq]
    unfold C
    rw [box_eq]
    have hv : (∫ z in Q, v z^2) ≤ ∫ z, v z^2 :=
      setIntegral_le_integral iv (Eventually.of_forall fun _ => sq_nonneg _)
    have hw : (∫ z in Q, w z^2) ≤ ∫ z, w z^2 :=
      setIntegral_le_integral iw (Eventually.of_forall fun _ => sq_nonneg _)
    have nn : 0 ≤ ∫ z in Q, (a z-b z)^2 := integral_nonneg fun _ => sq_nonneg _
    linarith [mul_le_mul_of_nonneg_left (add_le_add hv hw) nn]
  rcases projection_bound streams F C main with z|z
  · unfold project
    rw [z,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  · exact z

end
end BoussinesqWholePlane
