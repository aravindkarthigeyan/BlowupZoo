/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Origin

/-!
# Orthogonality of planar solenoidal fields and pressure gradients

This module proves the two-dimensional orthogonality lemma used in the uniqueness argument:
if `(u, v) : ℝ² → ℝ²` is `C¹`, divergence free and has square-integrable components, and
`p : ℝ² → ℝ` is `C¹` with `u ∂ₓp + v ∂ᵧp` integrable, then `∫ (u ∂ₓp + v ∂ᵧp) = 0`.
No bound and no decay of the pressure `p` itself is required.

The proof has three steps. For compactly supported `p` the identity is integration by parts.
For bounded `p` one inserts the cutoff `χ(r x)` and lets `r ↓ 0`: the error terms pair the
`L²` functions `p u`, `p v` with `r (∂ⱼχ)(r x)`, which has constant `L²` norm in two dimensions
and tends to zero pointwise, hence tends to zero weakly. For general `p` one applies the bounded
case to `sin (r p) / r`, whose gradient is `cos (r p) ∇p`, and lets `r ↓ 0` by dominated
convergence. Throughout, `r` runs along the sequence `small n = 1 / (n + 1)`.

All integrals are Bochner integrals over `Plane = ℝ × ℝ` with Lebesgue measure.

## Main definitions

* `Sq f`: `f` is continuous and `f²` is integrable.
* `rescale r f`: the function `x ↦ r f (r x)`, whose `L²` norm on the plane equals that of `f`.
* `dx`, `dy`, `transport u v p`: the partial derivatives and the pairing `u ∂ₓp + v ∂ᵧp`.
* `Free u v`: a `C¹`, square-integrable, divergence-free planar vector field `(u, v)`.
* `clipped r p`: the bounded truncation `sin (r p) / r` of `p`.

## Main results

* `weak_zero`: a sequence of `Sq` functions with bounded `L²` norms tending pointwise to zero
  pairs to zero against every `Sq` function.
* `Free.compact`, `Free.bounded_pressure`, `Free.orthogonal`: the orthogonality identity for
  compactly supported, bounded, and arbitrary `C¹` pressures respectively.

This formalizes the subsection "A two-dimensional orthogonality lemma" of the companion
(`uniqueness.tex`, page 80 of the PDF).
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {f g h p u v : Plane → ℝ} {a : Plane} {ε M r : ℝ}

/-- `Sq f` says that `f : ℝ² → ℝ` is continuous and square integrable: `f²` is integrable for
Lebesgue measure on the plane. This is the form in which membership in `C ∩ L²` is used here. -/
structure Sq (f : Plane → ℝ) : Prop where
  /-- `f` is continuous on the plane. -/
  cont : Continuous f
  /-- `x ↦ f(x)²` is Lebesgue integrable on the plane. -/
  int : Integrable (fun x => (f x)^2) volume

/-- Young's inequality for real numbers: `2|ab| ≤ a² + b²`. This is Mathlib's
`two_mul_le_add_sq` applied to `|a|` and `|b|`. -/
lemma young (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  simpa only [abs_mul, sq_abs, mul_assoc] using two_mul_le_add_sq |a| |b|

/-- Scaled Young inequality: for `ε > 0` and real `a`, `b`, `2|ab| ≤ a²/ε + ε b²`. -/
lemma young_scaled (q : 0<ε) (a b : ℝ) : 2*|a*b| ≤ (a^2)/ε+ε*b^2 := by
  have h := two_mul_le_add_mul_sq (a:=|a|) (b:=|b|) (inv_pos.mpr q)
  rwa [sq_abs,sq_abs,inv_inv,mul_assoc,← abs_mul,inv_mul_eq_div] at h

/-- Domination criterion: a continuous `f : ℝ² → ℝ` with `|f(x)| ≤ g(x)` for every `x`, where `g`
is integrable on the plane, is itself integrable. -/
lemma int_of_bound (i : Integrable g volume) (c : Continuous f) (b : ∀ x, |f x| ≤ g x) :
    Integrable f volume :=
  i.mono' c.aestronglyMeasurable (Eventually.of_forall fun x => b x)

namespace Sq

/-- The zero function on the plane is continuous and square integrable. -/
lemma zero : Sq (fun _ => 0) := by
  exact ⟨continuous_const,by simp⟩

/-- If `f` and `g` are continuous and square integrable on the plane, then the product `f g` is
integrable. This is Mathlib's `MemLp.integrable_mul` with both exponents equal to `2`. -/
lemma product (i : Sq f) (j : Sq g) : Integrable (fun x => f x * g x) volume :=
  ((memLp_two_iff_integrable_sq i.cont.aestronglyMeasurable).mpr i.int).integrable_mul
    ((memLp_two_iff_integrable_sq j.cont.aestronglyMeasurable).mpr j.int)

/-- The sum of two continuous square-integrable functions on the plane is continuous and square
integrable (using `(f+g)² ≤ 2(f² + g²)`). -/
lemma add (i : Sq f) (j : Sq g) : Sq (fun x => f x+g x) := by
  refine ⟨i.cont.add j.cont,int_of_bound ((i.int.add j.int).const_mul 2)
    ((i.cont.add j.cont).pow 2) fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f x-g x)]

/-- If `f` is continuous and square integrable on the plane, so is `-f`. -/
lemma neg (i : Sq f) : Sq (fun x => -f x) :=
  ⟨i.cont.neg,by simp only [even_two.neg_pow];exact i.int⟩

/-- The difference of two continuous square-integrable functions on the plane is continuous and
square integrable. -/
lemma sub (i : Sq f) (j : Sq g) : Sq (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using i.add j.neg

/-- If `f` is continuous and square integrable on the plane, so is `c f` for every real
constant `c`. -/
lemma scale (i : Sq f) (c : ℝ) : Sq (fun x => c*f x) :=
  ⟨continuous_const.mul i.cont,by simp only [mul_pow];exact i.int.const_mul _⟩

/-- If `f` is continuous and square integrable on the plane and `h` is continuous with
`|h(x)| ≤ M` for every `x`, then the product `h f` is continuous and square integrable. -/
lemma bounded (i : Sq f) (d : Continuous h) (b : ∀ x, |h x| ≤ M) :
    Sq (fun x => h x*f x) := by
  refine ⟨d.mul i.cont,int_of_bound (i.int.const_mul (M^2))
    ((d.mul i.cont).pow 2) fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _),mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b x) 2

end Sq

/-- The sequence `small n = 1/(n+1)` of positive reals decreasing to zero, used as the scaling
and truncation parameter `r ↓ 0` in this file. -/
def small (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

/-- Each term `small n = 1/(n+1)` is strictly positive. -/
lemma small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

/-- The sequence `small n = 1/(n+1)` tends to `0` as `n → ∞`. This is Mathlib's
`tendsto_one_div_add_atTop_nhds_zero_nat` over `ℝ`. -/
lemma small_zero : Tendsto small atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ => one_div _

/-- Let `f` and every `wₙ` be continuous and square integrable on the plane, with `wₙ(x) → 0`
for every `x`, and let `ε > 0`. Then `∫ max(|f wₙ| - ε wₙ², 0) → 0` as `n → ∞`. The integrand
is dominated by `f²/ε` (scaled Young inequality), so this is dominated convergence; no bound
on the `L²` norms of `wₙ` is needed. This is the residual term in the proof of `weak_zero`. -/
lemma residual {w : ℕ → Plane → ℝ} (i : Sq f) (u : ∀ n, Sq (w n))
    (q : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 0)) (e : 0<ε) :
    Tendsto (fun n => ∫ x, max (|f x*w n x| - ε*(w n x)^2) 0) atTop (𝓝 0) := by
  have a (n : ℕ) : Continuous (fun x => max (|f x*w n x| - ε*(w n x)^2) 0) :=
    (((i.cont.mul (u n).cont).abs).sub (continuous_const.mul ((u n).cont.pow 2))).max
      continuous_const
  conv_rhs => rw [←integral_zero Plane ℝ (μ:=volume)]
  apply tendsto_integral_of_dominated_convergence (f:=fun _ => (0:ℝ)) (fun x => (f x)^2/ε)
    (fun n => (a n).aestronglyMeasurable) (i.int.div_const ε)
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [young_scaled e (f x) (w n x),abs_nonneg (f x*w n x)])
      (div_nonneg (sq_nonneg _) e.le)
  · refine Eventually.of_forall fun x => ?_
    have b := ((((q x).const_mul (f x)).abs).sub (((q x).pow 2).const_mul ε)).max
      (tendsto_const_nhds (x:=(0:ℝ)))
    simpa using b

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {f g h p u v : Plane → ℝ} {a : Plane} {ε M r : ℝ}

/-- Weak convergence to zero in `L²(ℝ²)` from pointwise convergence and a norm bound: let `f` and
every `wₙ` be continuous and square integrable on the plane, with `wₙ(x) → 0` for every `x` and
`∫ wₙ² ≤ M` for every `n`. Then `∫ f wₙ → 0` as `n → ∞`. The proof splits
`|f wₙ| ≤ ε wₙ² + max(|f wₙ| - ε wₙ², 0)` and applies `residual`. -/
lemma weak_zero {w : ℕ → Plane → ℝ} (i : Sq f) (u : ∀ n, Sq (w n))
    (q : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 0))
    (a : ∀ n, ∫ x, (w n x)^2 ≤ M) :
    Tendsto (fun n => ∫ x, f x*w n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ b
  have y := add_pos_of_nonneg_of_pos (abs_nonneg M) zero_lt_one
  let ε := δ/2/(|M|+1)
  have e : 0 < ε := div_pos (half_pos b) y
  have j : ε*M < δ/2 := by
    nth_rw 1 [show δ/2 = ε*(|M|+1) from (div_mul_cancel₀ _ y.ne').symm]
    exact mul_lt_mul_of_pos_left ((le_abs_self M).trans_lt (lt_add_one _)) e
  filter_upwards [(residual i u q e).eventually (gt_mem_nhds (half_pos b))] with n H
  change (∫ x, max (|f x*w n x| - ε*(w n x)^2) 0) < δ/2 at H
  rw [Real.dist_eq,sub_zero]
  have l := (u n).int.const_mul ε
  have m := i.product (u n)
  have k : Integrable (fun x => max (|f x*w n x|-ε*(w n x)^2) 0) volume :=
    (m.abs.sub l).pos_part
  apply abs_integral_le_integral_abs.trans_lt
  apply (integral_mono m.abs (k.add l) (fun x => ?_)).trans_lt
  · simp only [Pi.add_apply,integral_add k l,integral_const_mul]
    linarith only [H,j,mul_le_mul_of_nonneg_left (a n) e.le]
  · exact sub_le_iff_le_add.mp (le_max_left _ _)

/-- The `L²(ℝ²)`-norm preserving dilation `rescale r f : x ↦ r · f(r x)` of a function `f` on the
plane (the factor `r` is the square root of the Jacobian `r²` in two dimensions). -/
def rescale (r : ℝ) (f : Plane → ℝ) (x : Plane) := r*f (r • x)

/-- Two-dimensional scaling invariance: for `r > 0` and any `f : ℝ² → ℝ`,
`∫ (r f(r x))² dx = ∫ f(x)² dx`. No integrability is assumed (both sides are Bochner
integrals, zero when the integrand is not integrable). -/
lemma rescale_int (a : 0<r) (f : Plane → ℝ) :
    (∫ x, (rescale r f x)^2) = ∫ x, (f x)^2 := by
  have d : Module.finrank ℝ Plane = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2
    rw [Module.finrank_prod]
    simp
  simp only [rescale,mul_pow]
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun x => (f x)^2) r (hR:=a.le),d,smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ a.ne'),one_mul]

/-- If `g` is continuous with compact support on the plane and `r > 0`, then the dilation
`x ↦ r g(r x)` is continuous and square integrable. -/
lemma rescale_sq (d : Continuous g) (k : HasCompactSupport g) (l : 0<r) :
    Sq (rescale r g) := by
  have b : Continuous (rescale r g) :=
    by unfold rescale;fun_prop
  have u : HasCompactSupport (rescale r g) :=
    (k.comp_smul l.ne').mul_left (f:=fun _ => r)
  refine ⟨b,(b.pow 2).integrable_of_hasCompactSupport ?_⟩
  simp only [pow_two]
  exact u.mul_right (f':=rescale r g)

/-- If `f` is continuous and square integrable on the plane and `g` is continuous with compact
support, then `∫ f(x) · rₙ g(rₙ x) dx → 0` as `n → ∞`, where `rₙ = small n = 1/(n+1)`: the
dilations of `g` have constant `L²` norm and tend to zero pointwise, so `weak_zero` applies. -/
lemma rescale_pair (h : Sq f) (c : Continuous g) (k : HasCompactSupport g) :
    Tendsto (fun n => ∫ x, f x * rescale (small n) g x) atTop (𝓝 0) := by
  apply weak_zero (M:=∫ x, (g x)^2) h
  · exact fun n => rescale_sq c k (small_pos n)
  · intro x
    have y := small_zero.mul ((c.tendsto _).comp (small_zero.smul_const x))
    simpa only [rescale,Function.comp_apply,zero_mul] using y
  exact fun n => (rescale_int (small_pos n) g).le

/-- Dominated convergence with bounded multipliers: if `f` is integrable on the plane and `wₙ` are
continuous functions with `|wₙ(x)| ≤ 1` for all `n`, `x` and `wₙ(x) → 1` for every `x`, then
`∫ wₙ f → ∫ f` as `n → ∞`. -/
lemma bounded_convergence (i : Integrable f volume)
    {w : ℕ → Plane → ℝ} (c : ∀ n, Continuous (w n))
    (b : ∀ n x, |w n x|≤1) (k : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, w n x*f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => (c n).aestronglyMeasurable.mul i.aestronglyMeasurable) i.abs
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (b n x)
  exact Eventually.of_forall fun x => by simpa using (k x).mul_const (f x)

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {f g h p u v : Plane → ℝ} {a : Plane} {ε M r : ℝ}

/-- The partial derivative `∂ₓf(x)` of `f : ℝ² → ℝ`: the Fréchet derivative of `f` at `x` applied
to `ex = (1, 0)`. -/
def dx (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x ex
/-- The partial derivative `∂ᵧf(x)` of `f : ℝ² → ℝ`: the Fréchet derivative of `f` at `x` applied
to `ey = (0, 1)`. -/
def dy (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x ey
/-- The pointwise pairing `transport u v p x = u(x) ∂ₓp(x) + v(x) ∂ᵧp(x)` of the planar vector
field `(u, v)` with the gradient of `p`, i.e. `(u, v) · ∇p`. -/
def transport (u v p : Plane → ℝ) (x : Plane) := u x*dx p x + v x*dy p x

/-- `Free u v` says that the planar vector field `(u, v)` is a `C¹`, square-integrable,
divergence-free field: both components are `C¹` with integrable squares, and
`∂ₓu + ∂ᵧv = 0` at every point. This is the class of velocity fields in the orthogonality
lemma `Free.orthogonal`. -/
structure Free (u v : Plane → ℝ) : Prop where
  /-- The first component `u` is continuous with `u²` integrable. -/
  sqU : Sq u
  /-- The second component `v` is continuous with `v²` integrable. -/
  sqV : Sq v
  /-- The first component `u` is continuously differentiable. -/
  regU : ContDiff ℝ 1 u
  /-- The second component `v` is continuously differentiable. -/
  regV : ContDiff ℝ 1 v
  /-- The field is divergence free: `∂ₓu(x) + ∂ᵧv(x) = 0` at every point `x` of the plane. -/
  div : ∀ x, dx u x+dy v x=0

/-- If `f : ℝ² → ℝ` is `C¹`, then for each fixed vector `a` the directional derivative
`x ↦ Df(x) a` is continuous. This is Mathlib's `ContDiff.continuous_fderiv` applied to the
constant vector `a`. -/
lemma cont_col (i : ContDiff ℝ 1 f) (a : Plane) :
    Continuous (fun x => fderiv ℝ f x a) :=
  (i.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Integration by parts on the plane in a fixed direction `a`: if `f` and `g` are `C¹` and `g`
has compact support, then `f · D g a` and `D f a · g` are both integrable and
`∫ f · D g a = -∫ D f a · g`. -/
lemma compact_pair (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) (k : HasCompactSupport g)
    (a : Plane) :
    Integrable (fun x => f x*fderiv ℝ g x a) volume ∧
    Integrable (fun x => fderiv ℝ f x a*g x) volume ∧
    (∫ x, f x*fderiv ℝ g x a) = -(∫ x, fderiv ℝ f x a*g x) := by
  have w : Integrable (fun x => f x*fderiv ℝ g x a) volume :=
    (i.continuous.mul (cont_col j a)).integrable_of_hasCompactSupport
      ((k.fderiv_apply ℝ a).mul_left (f:=f))
  have y : Integrable (fun x => fderiv ℝ f x a*g x) volume :=
    ((cont_col i a).mul j.continuous).integrable_of_hasCompactSupport
      (k.mul_left (f:=fun x => fderiv ℝ f x a))
  exact ⟨w,y,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable y w
    ((i.continuous.mul j.continuous).integrable_of_hasCompactSupport (k.mul_left (f:=f)))
    (fun x _ => (i.differentiable one_ne_zero) x) (fun x _ => (j.differentiable one_ne_zero) x)⟩

/-- Orthogonality for compactly supported pressures: if `(u, v)` is a `C¹`, square-integrable,
divergence-free field (`Free u v`) and `p` is `C¹` with compact support, then
`∫ (u ∂ₓp + v ∂ᵧp) = 0`. This is integration by parts together with `∂ₓu + ∂ᵧv = 0`. -/
lemma Free.compact (i : Free u v) (j : ContDiff ℝ 1 p) (k : HasCompactSupport p) :
    (∫ x, transport u v p x) = 0 := by
  obtain ⟨a,b,c⟩ := compact_pair i.regU j k ex
  obtain ⟨d,e,l⟩ := compact_pair i.regV j k ey
  simp only [transport,dx,dy]
  rw [integral_add a d,c,l,← neg_add,← integral_add b e]
  have z (x : Plane) : fderiv ℝ u x ex*p x+fderiv ℝ v x ey*p x=0 := by
    rw [←add_mul,show fderiv ℝ u x ex+fderiv ℝ v x ey=0 from i.div x,zero_mul]
  simp only [z,integral_zero,neg_zero]

/-- Product and chain rule for a dilated cutoff: for `C¹` functions `f`, `g` on the plane, a real
`r` and a direction `a`, the derivative of `y ↦ f(r y) g(y)` at `x` in direction `a` equals
`f(r x) · D g(x) a + g(x) · r (D f a)(r x)`, the last factor being `rescale r (D f a)` at `x`. -/
lemma cut_derivative (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) (r : ℝ) (a x : Plane) :
    fderiv ℝ (fun y => f (r • y)*g y) x a =
      f (r • x)*fderiv ℝ g x a + g x*rescale r (fun y => fderiv ℝ f y a) x := by
  have d : HasFDerivAt (fun x : Plane => r • x) (r • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id _).const_smul r
  have h := (((i.differentiable one_ne_zero) _).hasFDerivAt.comp x d).mul
    (((j.differentiable one_ne_zero) x).hasFDerivAt)
  change fderiv ℝ ((f ∘ fun x => r • x) * g) x a = _
  rw [h.fderiv]
  simp only [add_apply,smul_apply,
    smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    map_smul,rescale,Function.comp_apply]

/-- Pointwise form of the cutoff computation: for `C¹` functions `f`, `g`, a real `r` and
arbitrary `u`, `v`, the pairing of `(u, v)` with the gradient of `y ↦ f(r y) g(y)` at `x` is
`f(r x) (u ∂ₓg + v ∂ᵧg)(x) + g(x) u(x) · r (∂ₓf)(r x) + g(x) v(x) · r (∂ᵧf)(r x)`. -/
lemma cut_identity (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) (r : ℝ)
    (u v : Plane → ℝ) (x : Plane) :
    transport u v (fun y => f (r • y)*g y) x =
      f (r • x)*transport u v g x +
      (g x*u x*rescale r (dx f) x+g x*v x*rescale r (dy f) x) := by
  simp only [transport,dx,dy,cut_derivative i j,rescale]
  ring

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

variable {f g h p u v : Plane → ℝ} {a : Plane} {ε M r : ℝ}

/-- Orthogonality for bounded pressures: if `(u, v)` is a `C¹`, square-integrable,
divergence-free field (`Free u v`), `p` is `C¹` with `|p(x)| ≤ M` for every `x`, and
`u ∂ₓp + v ∂ᵧp` is integrable, then `∫ (u ∂ₓp + v ∂ᵧp) = 0`. The proof applies `Free.compact`
to `χ(rₙ x) p(x)` for a compactly supported `C¹` cutoff `0 ≤ χ ≤ 1` with `χ(0) = 1` and
`rₙ = 1/(n+1)`, and removes the cutoff with `bounded_convergence` and `rescale_pair`. -/
lemma Free.bounded_pressure (i : Free u v) (d : ContDiff ℝ 1 p)
    (b : ∀ x, |p x| ≤ M) (o : Integrable (transport u v p) volume) :
    (∫ x, transport u v p x) = 0 := by
  obtain ⟨f,_,k,h,l,w⟩ := exists_contDiff_tsupport_subset (x:=(0:Plane))
    (n:=1) (univ_mem : (univ : Set Plane) ∈ 𝓝 (0:Plane))
  have m (x : Plane) : |f x|≤1 := by
    have a := l (mem_range_self x)
    exact (abs_of_nonneg a.1).le.trans a.2
  have z (n : ℕ) : ContDiff ℝ 1 (fun x : Plane => f (small n • x)) :=
    by fun_prop
  have q := bounded_convergence o (fun n => (z n).continuous) (fun n x => m _)
    (fun x => by simpa only [Function.comp_def,zero_smul,w] using
      (h.continuous.tendsto _).comp (small_zero.smul_const x))
  have x := i.sqU.bounded d.continuous b
  have y := i.sqV.bounded d.continuous b
  have a := rescale_pair x (cont_col h ex) (k.fderiv_apply ℝ ex)
  have c := rescale_pair y (cont_col h ey) (k.fderiv_apply ℝ ey)
  have j := q.add (a.add c)
  rw [add_zero,add_zero] at j
  apply tendsto_nhds_unique_of_eventuallyEq j tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  have e := i.compact ((z n).mul d) ((k.comp_smul (small_pos n).ne').mul_right (f':=p))
  have i₀ := o.bdd_mul (z n).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖f (small n • x)‖ ≤ 1 from m _)
  have i₁ := x.product (rescale_sq (cont_col h ex) (k.fderiv_apply ℝ ex) (small_pos n))
  have i₂ := y.product (rescale_sq (cont_col h ey) (k.fderiv_apply ℝ ey) (small_pos n))
  dsimp only
  rw [←integral_add i₁ i₂]
  apply (integral_add i₀ (i₁.add i₂)).symm.trans
  apply Eq.trans _ e
  exact integral_congr_ae (Eventually.of_forall fun x => (cut_identity h d (small n) u v x).symm)

/-- The bounded truncation `clipped r p : x ↦ sin(r p(x))/r` of a function `p` on the plane. For
`r > 0` it is bounded by `1/r` in absolute value, and its gradient is `cos(r p) ∇p` (`dclip`). -/
def clipped (r : ℝ) (p : Plane → ℝ) (x : Plane) := Real.sin (r*p x)/r

/-- Derivative of the truncation: if `p` is `C¹` and `r > 0`, then the derivative of
`sin(r p)/r` at `x` in direction `a` is `cos(r p(x)) · D p(x) a`. -/
lemma dclip (d : ContDiff ℝ 1 p) (h : 0<r) (x a : Plane) :
    fderiv ℝ (clipped r p) x a = Real.cos (r*p x) * fderiv ℝ p x a := by
  have k := (((d.differentiable one_ne_zero x).hasFDerivAt.const_mul r).sin).mul_const r⁻¹
  change fderiv ℝ (fun y => Real.sin (r*p y)/r) x a = _
  simp only [div_eq_mul_inv]
  rw [k.fderiv]
  simp only [smul_apply,smul_eq_mul]
  field_simp

/-- The two-dimensional orthogonality lemma: if `(u, v)` is a `C¹`, square-integrable,
divergence-free vector field on the plane (`Free u v`), `p` is `C¹`, and `u ∂ₓp + v ∂ᵧp` is
integrable, then `∫ (u ∂ₓp + v ∂ᵧp) = 0`. No bound on `p` is assumed: the proof applies
`Free.bounded_pressure` to `sin(rₙ p)/rₙ` with `rₙ = 1/(n+1)`, whose pairing is
`cos(rₙ p)(u ∂ₓp + v ∂ᵧp)`, and passes to the limit by dominated convergence. It is applied
in `Proof.CompareFlow` (`adv_cancel`, with `p` the pointwise square of the transported triple)
and in `Proof.Power` (`work`, with `p` a time-integrated pressure). -/
lemma Free.orthogonal (i : Free u v) (d : ContDiff ℝ 1 p)
    (o : Integrable (transport u v p) volume) :
    (∫ x, transport u v p x) = 0 := by
  let A (n : ℕ) (x : Plane) := Real.cos (small n*p x)
  have c (n : ℕ) : Continuous (A n) := by unfold A; fun_prop
  have l (x : Plane) : Tendsto (fun n => A n x) atTop (𝓝 1) := by
    simpa only [Function.comp_def,zero_mul,Real.cos_zero,A] using
      (Real.continuous_cos.tendsto _).comp (small_zero.mul_const (p x))
  have q := bounded_convergence o c (fun n x => Real.abs_cos_le_one _) l
  apply tendsto_nhds_unique_of_eventuallyEq q tendsto_const_nhds
  refine Eventually.of_forall fun n => ?_
  have j := small_pos n
  have k : ContDiff ℝ 1 (clipped (small n) p) :=
    ((contDiff_const.mul d).sin).div_const _
  have b (x : Plane) : |clipped (small n) p x| ≤ 1/(small n) := by
    rw [clipped,abs_div,abs_of_pos j]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) j.le
  have e : (fun x => A n x * transport u v p x) = transport u v (clipped (small n) p) := by
    funext x
    simp only [transport,dx,dy,dclip d j,A]
    ring
  change (∫ x, A n x * transport u v p x) = 0
  rw [e]
  apply i.bounded_pressure k b
  rw [←e]
  exact o.bdd_mul (c n).aestronglyMeasurable
    (Eventually.of_forall fun x => show ‖A n x‖ ≤ 1 from Real.abs_cos_le_one _)

end
end BoussinesqWholePlane.Fiber.Uniqueness
