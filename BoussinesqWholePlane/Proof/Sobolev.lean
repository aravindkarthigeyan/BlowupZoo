/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Maximal

/-!
# Smooth time curves with values in physical `L²`

For each of the five physical fields `u`, `v`, `θ`, `∂ₓp`, `∂ᵧp` of the constructed solution,
this module proves that `t ↦ f (t, ·)` is a `C^∞` curve with values in `L²(ℝ²)` (Lebesgue measure
on the physical plane), and that the same holds for every iterated space-time derivative tensor
and every iterated spatial derivative tensor of `f`. The difficulty is that the `L²` information
of the construction lives in label (Lagrangian) coordinates, while the particle map depends on
time.

The argument is the one of the companion subsection "Smooth time curves with values in physical
`L²`" (§15.5, p. 73; the pressure gradient is treated in §15.4, p. 72). For a scalar field `f`
with time
derivative `g`, and their `L²` classes `F`, `G`, the fundamental theorem of calculus, the
Cauchy-Schwarz inequality and Fubini give, with `σ(r) = a + r(b-a)`,
`‖F b - F a - (b-a) Q‖ ≤ |b-a| sup_{0≤r≤1} ‖G (σ r) - Q‖`.
With `Q = 0` this gives continuity of `F`, and with `Q = G a` it gives `F' = G`. Induction over
the order of the time derivative gives a smooth curve; fixed continuous linear maps between
coefficient spaces then assemble the scalar directional derivatives into derivative tensors.
The local `L²` bound comes from the unit Jacobian of the particle map.

Conventions: space-time is `ST = ℝ × Plane` with time first; `column d f` is the derivative of
`f` in the fixed space-time direction `d`, so `column (1,0) f = ∂ₜf`, `column (0,ex) f = ∂ₓf` and
`column (0,ey) f = ∂ᵧf`; `move p f z = f (z + p)`.

## Main definitions

* `link`: the affine parametrization `r ↦ a + r(b-a)` of the segment from `a` to `b`.
* `HasValues`, `PairOfFields`: a curve of `L²` classes represented at each time by a function,
  and such a pair `(F, f)`, `(G, g)` with `g = ∂ₜf`.
* `Space`, `pack`, `Curve`: the space `L²(ℝ²; E)`, the curve of time slices of a field, and the
  statement that this curve is `C^∞` on a set of times and represented by the field there.
* `tower`, `Track`: the same for the `n`-th nested Fréchet derivative of a smooth field.
* `spatial`: the `n`-th derivative tensor in the space variables only.
* `Throughout`: `Pullback s b f` for every `0 < b < s.expiry`.
* `interval`: the time interval `(-a, T)` of the shifted solution.
* `Uniform`: bounds for the energy and the amplitude that are uniform on an open time interval.
* `physical`: the set of the five physical fields of `flow s`.

## Main results

* `PairOfFields.limit`, `PairOfFields.first_cont`, `PairOfFields.derivative`: the increment
  estimate and its two consequences.
* `curve`, `pull_track`: a field satisfying `Pullback s T` gives a smooth `L²` curve on `(0,T)`,
  and so does each of its nested derivatives.
* `Track.full`, `Track.space`: passage to the derivative tensors.
* `press_x`, `press_y`, `uniform_px`, `uniform_py`: the two entries of the pressure gradient.
* `five`: the uniform bounds and the smooth `L²` curves for each element of `physical s`.
* `BoussinesqWholePlane.sobolev_blowup`: the blowup theorem with these `L²` statements.
-/

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

/-- Cauchy-Schwarz form of the fundamental theorem of calculus on the unit interval: if `u` has
derivative `k r` at every `r ∈ [0,1]` and `k` is continuous on `[0,1]`, then
`(u 1 - u 0)² ≤ ∫₀¹ (k r)² dr`. -/
lemma scalar_step {u k : ℝ → ℝ}
    (a : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt u (k r) r)
    (b : ContinuousOn k (Icc 0 1)) :
    (u 1 - u 0)^2 ≤ ∫ r in Icc (0:ℝ) 1, (k r)^2 := by
  let d := u 1 - u 0
  have i : (∫ r in Icc (0:ℝ) 1, k r) = d := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rw [uIcc_of_le zero_le_one];exact a)
      (b.intervalIntegrable_of_Icc zero_le_one)
  have v := sq_integral_mul (μ:=volume.restrict (Icc (0:ℝ) 1)) (f:=fun _ => 1) (g:=k)
    continuous_const.integrableOn_Icc ((continuousOn_const.mul b).integrableOn_Icc)
    ((b.pow 2).integrableOn_Icc)
  simp only [one_mul,one_pow] at v
  rw [i,setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul,
    one_mul] at v
  exact v

/-- Fubini step for a function `w` on space-time that is continuous on `[0,1] × ℝ²`: if for every
`t ∈ [0,1]` the function `x ↦ w (t,x)²` is integrable over the plane with integral at most `K`,
then `x ↦ ∫₀¹ w (t,x)² dt` is integrable over the plane and its integral is at most `K`. -/
lemma total_step {w : ST → ℝ}
    (k : ContinuousOn w (Icc (0:ℝ) 1 ×ˢ (univ : Set Plane)))
    (i : ∀ t ∈ Icc (0:ℝ) 1, Integrable (fun x : Plane => (w (t,x))^2) volume)
    (m : ∀ t ∈ Icc (0:ℝ) 1, (∫ x : Plane, (w (t,x))^2) ≤ K) :
    Integrable (fun x : Plane => ∫ t in Icc (0:ℝ) 1, (w (t,x))^2) volume ∧
    (∫ x : Plane, ∫ t in Icc (0:ℝ) 1, (w (t,x))^2) ≤ K := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 1)
  have q : Integrable (fun z => w z ^ 2) (μ.prod (volume : Measure Plane)) := by
    have r : AEStronglyMeasurable (fun z => w z ^ 2) (μ.prod (volume : Measure Plane)) := by
      unfold μ
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (k.pow 2).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [integrable_prod_iff r]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] using i
    apply (integrableOn_const (C:=K) measure_Icc_lt_top.ne).mono' r.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t b
    have pos : 0 ≤ ∫ x : Plane, (w (t,x))^2 := integral_nonneg (fun _ => sq_nonneg _)
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs,abs_of_nonneg pos] using m t b
  refine ⟨q.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f:=fun t (x : Plane) => (w (t,x))^2) q]
  apply le_trans (setIntegral_mono_on q.integral_prod_left
    (integrableOn_const (C:=K) measure_Icc_lt_top.ne) measurableSet_Icc m)
  rw [setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

variable {F G : ℝ → H} {q : Plane → ℝ} {Q : H}

/-- The affine parametrization of the segment from `a` to `b`: `link a b r = a + r (b - a)`, so
that `r = 0` gives `a` and `r = 1` gives `b`. -/
def link (a b r : ℝ) : ℝ := a+r*(b-a)

/-- The segment starts at `a`: `link a b 0 = a`. -/
lemma link_first (a b : ℝ) : link a b 0 = a := by simp [link]
/-- The segment ends at `b`: `link a b 1 = b`. -/
lemma link_last (a b : ℝ) : link a b 1 = b := by unfold link;ring

/-- Pointwise increment estimate at a fixed point `x` of the plane, for any reals `a`, `b` (in
either order) and any function `q`: if for every `r ∈ [0,1]` the function `t ↦ f (t,x)` has
derivative `g (σ r, x)` at `σ r = link a b r`, and `r ↦ g (σ r, x)` is continuous on `[0,1]`, then
`(f (b,x) - f (a,x) - (b-a) q x)² ≤ ∫₀¹ ((b-a) (g (σ r, x) - q x))² dr`. -/
lemma on_line (x : Plane) (q : Plane → ℝ)
    (d : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => f (t,x)) (g (link a b r,x)) (link a b r))
    (i : ContinuousOn (fun r => g (link a b r,x)) (Icc (0:ℝ) 1)) :
    (f (b,x) - f (a,x) - (b-a)*q x)^2 ≤
      ∫ r in Icc (0:ℝ) 1, ((b-a)*(g (link a b r,x) - q x))^2 := by
  let u := fun r => f (link a b r,x) - link a b r * q x
  have y (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt u ((b-a)*(g (link a b r,x) - q x)) r := by
    have e : HasDerivAt (link a b) (b-a) r := by
      have d' := ((hasDerivAt_id' r).mul_const (b-a)).const_add a
      rw [one_mul] at d'
      exact d'
    have w := ((d r h).comp r e).sub (e.mul_const (q x))
    convert w using 1
    · rfl
    ring
  have k := scalar_step y (continuousOn_const.mul (i.sub continuousOn_const))
  rw [show f (b,x) - f (a,x) - (b-a)*q x = u 1 - u 0 by
    simp only [u,link_last,link_first];ring]
  exact k

/-- `HasValues T F f` says that the curve `F` of classes in `L²(ℝ²)` is represented by the
function `f` on space-time at every time of `(0,T)`: for `t ∈ (0,T)`, `F t` equals
`x ↦ f (t,x)` Lebesgue-almost everywhere. Nothing is required for other times. -/
def HasValues (T : ℝ) (F : ℝ → H) (f : ST → ℝ) :=
  ∀ t ∈ Ioo 0 T, ⇑(F t) =ᵐ[volume] fun x => f (t,x)

/-- `PairOfFields T F G f g` packages a scalar field `f` on space-time, a field `g` that is its
pointwise time derivative, and curves `F`, `G` in `L²(ℝ²)` that they represent, all for times in
`(0,T)`. This is the hypothesis of the increment estimate `PairOfFields.limit`. -/
structure PairOfFields (T : ℝ) (F G : ℝ → H) (f g : ST → ℝ) : Prop where
  /-- For `t ∈ (0,T)`, `F t` equals `x ↦ f (t,x)` almost everywhere. -/
  first : HasValues T F f
  /-- For `t ∈ (0,T)`, `G t` equals `x ↦ g (t,x)` almost everywhere. -/
  second : HasValues T G g
  /-- `g` is continuous, as a function on space-time, at every point `(t,x)` with `t ∈ (0,T)`. -/
  c : ∀ z : ST, z.1 ∈ Ioo 0 T → ContinuousAt g z
  /-- For `t ∈ (0,T)` and every `x`, the function `t ↦ f (t,x)` has derivative `g (t,x)` at
  `t`. -/
  d : ∀ t ∈ Ioo 0 T, ∀ x : Plane, HasDerivAt (fun t => f (t,x)) (g (t,x)) t

/-- Increment estimate in `L²`. Let `PairOfFields T F G f g`, let the segment `σ r = link a b r`,
`r ∈ [0,1]`, lie in `(0,T)`, let `Q ∈ L²(ℝ²)` be represented almost everywhere by a continuous
function `q`, and let `‖G (σ r) - Q‖ ≤ M` for all `r ∈ [0,1]`. Then
`‖F b - F a - (b-a) • Q‖ ≤ |b-a| * M`. It is applied with `Q = 0` for continuity and with
`Q = G a` for differentiability of `F`. -/
lemma PairOfFields.limit (h : PairOfFields T F G f g)
    (i : ∀ r ∈ Icc (0:ℝ) 1, link a b r ∈ Ioo 0 T)
    (j : ⇑Q =ᵐ[volume] q) (c : Continuous q)
    (m : ∀ r ∈ Icc (0:ℝ) 1, ‖G (link a b r)-Q‖ ≤ M) :
    ‖F b - F a - (b-a) • Q‖ ≤ ‖b-a‖ * M := by
  let w : ST → ℝ := fun z => (b-a)*(g (link a b z.1,z.2)-q z.2)
  have l : Continuous (link a b) := by unfold link; fun_prop
  have cw : ContinuousOn w (Icc (0:ℝ) 1 ×ˢ (univ : Set Plane)) := by
    have cn : Continuous (fun z : ST => (link a b z.1,z.2)) :=
      (l.comp continuous_fst).prodMk continuous_snd
    exact fun z k => (continuousAt_const.mul
      (((h.c _ (i _ k.1)).comp (f:=fun z : ST => (link a b z.1,z.2)) cn.continuousAt).sub
        (c.comp continuous_snd).continuousAt)).continuousWithinAt
  have eq (r : ℝ) (k : r ∈ Icc (0:ℝ) 1) :
      ⇑((b-a) • (G (link a b r)-Q)) =ᵐ[volume] fun x => w (r,x) := by
    apply (Lp.coeFn_smul _ _).trans
    exact ((Lp.coeFn_sub _ _).trans ((h.second _ (i _ k)).sub j)).const_smul (b-a)
  have nn : 0 ≤ M := (norm_nonneg _).trans (m 0 (left_mem_Icc.mpr zero_le_one))
  have bd (r : ℝ) (k : r ∈ Icc (0:ℝ) 1) :
      (∫ x : Plane, (w (r,x))^2) ≤ (‖b-a‖*M)^2 := by
    rw [← (scalar_components (eq r k)).2,norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (m r k) (norm_nonneg _)) 2
  obtain ⟨b₁,b₂⟩ := total_step cw (fun _ k => (scalar_components (eq _ k)).1) bd
  have A : a ∈ Ioo 0 T := by simpa only [link_first] using i 0 (left_mem_Icc.mpr zero_le_one)
  have B : b ∈ Ioo 0 T := by simpa only [link_last] using i 1 (right_mem_Icc.mpr zero_le_one)
  have r : ⇑(F b-F a-(b-a) • Q) =ᵐ[volume] fun x => f (b,x)-f (a,x)-(b-a)*q x :=
    (Lp.coeFn_sub _ _).trans (((Lp.coeFn_sub _ _).trans ((h.first _ B).sub (h.first _ A))).sub
      ((Lp.coeFn_smul _ _).trans (j.const_smul (b-a))))
  apply le_of_sq_le_sq _ (by positivity)
  rw [(scalar_components r).2]
  apply (integral_mono (scalar_components r).1 b₁ _).trans b₂
  intro x
  refine on_line x q (fun _ k => h.d _ (i _ k) x) ?_
  exact fun r k => ((h.c _ (i _ k)).comp (f:=fun r => (link a b r,x))
    (l.continuousAt.prodMk continuousAt_const)).continuousWithinAt

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

variable {F G : ℝ → H}

/-- If a property `P` of real numbers holds on a neighbourhood of `a`, then for all `b` close
enough to `a` it holds on the whole segment between them: `P (link a b r)` for every
`r ∈ [0,1]`. -/
lemma near_link {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 a, P r) :
    ∀ᶠ b in 𝓝 a, ∀ r ∈ Icc (0:ℝ) 1, P (link a b r) := by
  have k := Eventually.segment_of_prod_nhds (r:=fun _ : ℝ => P) tendsto_const_nhds tendsto_id
    (h.prod_inr (𝓝 a))
  filter_upwards [k] with b k r i
  exact k _ (by rw [segment_eq_image']; exact ⟨r,i,rfl⟩)

/-- If `PairOfFields T F G f g`, `a ∈ (0,T)` and `‖G t‖ ≤ M` for all `t` in a neighbourhood of
`a`, then the `L²`-valued curve `F` is continuous at `a`. -/
lemma PairOfFields.first_cont (h : PairOfFields T F G f g) (i : a ∈ Ioo 0 T)
    (m : ∀ᶠ t in 𝓝 a, ‖G t‖ ≤ M) : ContinuousAt F a := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have e : Tendsto (fun t => ‖t-a‖ * M) (𝓝 a) (𝓝 0) := by
    have u := ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).norm.mul_const M
    rw [sub_self,norm_zero,zero_mul] at u
    exact u
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ e
  filter_upwards [near_link (isOpen_Ioo.eventually_mem i),near_link m] with b j k
  have q := h.limit j (Lp.coeFn_zero ℝ 2 volume) continuous_zero
    (fun r l => show ‖G (link a b r) - 0‖ ≤ M by rw [sub_zero]; exact k r l)
  simpa only [smul_zero,sub_zero] using q

/-- If `PairOfFields T F G f g`, `a ∈ (0,T)` and the `L²`-valued curve `G` is continuous at `a`,
then `F` is differentiable at `a` in `L²(ℝ²)` with derivative `G a`. -/
lemma PairOfFields.derivative (h : PairOfFields T F G f g) (i : a ∈ Ioo 0 T)
    (c : ContinuousAt G a) : HasDerivAt F (G a) a := by
  rw [hasDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε e
  have m : ∀ᶠ t in 𝓝 a, ‖G t-G a‖ ≤ ε := by
    filter_upwards [c.eventually (ball_mem_nhds _ e)] with t k
    exact le_of_lt (by rw [←dist_eq_norm];exact k)
  filter_upwards [near_link (isOpen_Ioo.eventually_mem i),near_link m] with b j k
  have d : Continuous (fun x => g (a,x)) := continuous_iff_continuousAt.mpr fun x =>
    (h.c (a,x) i).comp (f:=fun y => (a,y)) (continuousAt_const.prodMk continuousAt_id)
  exact (h.limit j (h.second a i) d k).trans_eq (mul_comm _ _)

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : ST → E} {v : ST → F} {J : Set ℝ} {n : ℕ}

/-- `Space E` is `L²(ℝ²; E)`: the space of classes of square-integrable functions from the plane,
with Lebesgue measure, to the normed group `E`. -/
abbrev Space (E : Type) [NormedAddCommGroup E] := Lp E 2 (volume : Measure Plane)

open Classical in
/-- The time slice of a field `u : ST → E` as an element of `L²(ℝ²; E)`: `pack u t` is the class
of `x ↦ u (t,x)` if this function is in `L²`, and `0` otherwise. -/
def pack (u : ST → E) (t : ℝ) : Space E :=
  if m : MemLp (fun x : Plane => u (t,x)) 2 volume then
    m.toLp _ else 0

omit [NormedSpace ℝ E] in
/-- If `x ↦ u (t,x)` is in `L²(ℝ²; E)`, then `pack u t` equals this function almost
everywhere. -/
lemma pack_eq (m : MemLp (fun x : Plane => u (t,x)) 2 volume) :
    ⇑(pack u t) =ᵐ[volume] fun x => u (t,x) := by
  simp only [pack,m,↓reduceDIte]
  exact m.coeFn_toLp

/-- `Curve J u` says that the field `u : ST → E` (values in a real normed space `E`) defines a
`C^∞` curve of time slices in `L²(ℝ²; E)` on the set of times `J`: the map `pack u` is `C^∞` on
`J`, and at every time of `J` its value is represented by `x ↦ u (t,x)`. -/
structure Curve (J : Set ℝ) (u : ST → E) : Prop where
  /-- The map `t ↦ pack u t` into `L²(ℝ²; E)` is `C^∞` on `J`. -/
  c : ContDiffOn ℝ ∞ (pack u) J
  /-- For `t ∈ J`, `pack u t` equals `x ↦ u (t,x)` almost everywhere (so this slice is in
  `L²`). -/
  rep : ∀ t ∈ J, ⇑(pack u t) =ᵐ[volume] fun x => u (t,x)

/-- If some curve `F` in `L²(ℝ²; E)` is `C^∞` on `J` and `F t` equals `x ↦ u (t,x)` almost
everywhere for every `t ∈ J`, then `Curve J u`. -/
lemma curve_of {F : ℝ → Space E} (h : ContDiffOn ℝ ∞ F J)
    (m : ∀ t ∈ J, ⇑(F t) =ᵐ[volume] fun x => u (t,x)) : Curve J u := by
  have q (t : ℝ) (b : t ∈ J) := pack_eq ((Lp.memLp (F t)).ae_eq (m t b))
  refine ⟨h.congr (fun t b => ?_),q⟩
  exact Lp.ext ((q t b).trans (m t b).symm)

namespace Curve

/-- If `Curve J u` and `u z = w z` at every space-time point `z` whose time lies in `J`, then
`Curve J w`. -/
lemma congr {w : ST → E} (a : Curve J u) (h : ∀ z : ST, z.1 ∈ J → u z = w z) :
    Curve J w :=
  curve_of a.c fun t b => (a.rep t b).trans (Eventually.of_forall fun x => h (t,x) b)

/-- If `Curve J u` and `Curve J w`, then `Curve J (u + w)` (pointwise sum). -/
lemma add {w : ST → E} (a : Curve J u) (b : Curve J w) : Curve J (u+w) :=
  curve_of (a.c.add b.c) fun t h => (Lp.coeFn_add _ _).trans ((a.rep t h).add (b.rep t h))

/-- If `Curve J u` and `L : E → F` is a continuous linear map between real normed spaces, then
`Curve J (L ∘ u)`: composition with `L` acts as a continuous linear map on `L²`. -/
lemma map (a : Curve J u) (L : Hom E F) : Curve J (⇑L ∘ u) := by
  refine curve_of ((L.compLpL 2 (volume : Measure Plane)).contDiff.comp_contDiffOn a.c) ?_
  intro t h
  apply (L.coeFn_compLpL (pack u t)).trans
  filter_upwards [a.rep t h] with x e
  exact congrArg L e

/-- Reparametrization of time: if `Curve J u`, and `σ` is `C^∞` on a set `U` of reals and maps
`U` into `J`, then `Curve U` holds for the field `(t,x) ↦ u (σ t, x)`. -/
lemma change_time (a : Curve J u) {U : Set ℝ} {σ : ℝ → ℝ} (d : ContDiffOn ℝ ∞ σ U)
    (k : MapsTo σ U J) : Curve U (fun z => u (σ z.1,z.2)) :=
  curve_of (a.c.comp d k) fun _ b => a.rep _ (k b)

end Curve

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

variable (k : Pullback s T f) (ht : 0<T) (e : T<s.expiry)

include k e in
/-- If `Pullback s T f` and `T < s.expiry`, then `HasValues T (pack f) f`: for every `t ∈ (0,T)`
the slice `x ↦ f (t,x)` is in `L²(ℝ²)` and represents `pack f t`. -/
lemma values : HasValues T (pack f) f := by
  intro t i
  exact pack_eq (((k.slice (i.1.trans i.2) e 0).mem i))

include k e in
/-- Local boundedness in `L²`: if `Pullback s T f`, `T < s.expiry` and `t ∈ (0,T)`, then there is
`R` with `‖pack f r‖ ≤ R` for all `r` in a neighbourhood of `t`. By the unit Jacobian of the
particle map, the norm equals that of the `L²` class representing `f ∘ chart s` at time `r`. -/
lemma small_bound (i : t ∈ Ioo 0 T) :
    ∃ R, ∀ᶠ r in 𝓝 t, ‖pack f r‖ ≤ R := by
  obtain ⟨v,j,m⟩ := k.2.2
  have c := (j.continuousOn.continuousAt ((cylinder_open _).mem_nhds
    (show (t,(0:Plane)) ∈ Temporal.cylinder T from i))).comp
      (f:=fun t : ℝ => (t,(0:Plane))) (continuousAt_id.prodMk continuousAt_const)
  refine ⟨‖v (t,0)‖ + 1,?_⟩
  filter_upwards [isOpen_Ioo.eventually_mem i,c.norm.eventually (gt_mem_nhds
    (lt_add_one ‖v (t,0)‖))] with r b d
  have y : ⇑(v (r,0)) =ᵐ[volume] fun x => f (r,Atlas.pos s r x) := by
    filter_upwards [m (r,0) b] with x w
    simpa only [Function.comp_apply,shiftBy,zero_add,chart] using w
  have p : ‖pack f r‖^2 = ‖v (r,0)‖^2 := by
    rw [(scalar_components (values k e r b)).2,
      change_integral (promote (z:=(r,0)) e b),(scalar_components y).2]
  exact (le_of_sq_le_sq p.le (norm_nonneg _)).trans (le_of_lt d)

include k ht e in
/-- If `Pullback s T f` and `0 < T < s.expiry`, then `f` and its time derivative
`column (1,0) f`, with their slice curves `pack f` and `pack (column (1,0) f)`, form a
`PairOfFields` on `(0,T)`. -/
lemma field_pair :
    PairOfFields T (pack f) (pack (column (1,0) f)) f (column (1,0) f) := by
  have l := k.col ht e (1,0)
  refine ⟨values k e,values l e,fun z h =>
    l.1.continuousOn.continuousAt ((cylinder_open _).mem_nhds h),?_⟩
  intro t i x
  have j : HasDerivAt (fun r : ℝ => (r,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have h := k.1.contDiffAt ((cylinder_open T).mem_nhds
    (show (t,x) ∈ Temporal.cylinder T from i))
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t j

include k ht e in
/-- If `Pullback s T f`, `0 < T < s.expiry` and `t ∈ (0,T)`, then the slice curve `pack f` is
continuous at `t` with values in `L²(ℝ²)`. -/
lemma packed_cont (i : t ∈ Ioo 0 T) : ContinuousAt (pack f) t := by
  obtain ⟨M,m⟩ := small_bound (k.col ht e (1,0)) e i
  exact (field_pair k ht e).first_cont i m

include k ht e in
/-- If `Pullback s T f`, `0 < T < s.expiry` and `t ∈ (0,T)`, then the slice curve `pack f` is
differentiable at `t` in `L²(ℝ²)`, and its derivative is the slice `pack (column (1,0) f) t` of
the time derivative of `f`. -/
lemma packed_der (i : t ∈ Ioo 0 T) :
    HasDerivAt (pack f) (pack (column (1,0) f) t) t :=
  (field_pair k ht e).derivative i (packed_cont (k.col ht e _) ht e i)

include k ht e in
/-- If `Pullback s T f` and `0 < T < s.expiry`, then `Curve (Ioo 0 T) f`: the time slices of `f`
form a `C^∞` curve in `L²(ℝ²)` on `(0,T)`. The proof is an induction on the order of the time
derivative, using `packed_der` and `Pullback.col`. -/
lemma curve : Curve (Ioo 0 T) f := by
  refine ⟨contDiffOn_infty.mpr (fun n => ?_),values k e⟩
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t i => (packed_cont k ht e i).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun t i => (packed_der k ht e i).differentiableAt.differentiableWithinAt,
      fun q => by simp at q,(ih (k.col ht e (1,0))).congr fun t i => (packed_der k ht e i).deriv⟩

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : ST → E} {v : ST → F} {J : Set ℝ} {n : ℕ}

/-- `tower J u n` says that the `n`-th nested Fréchet derivative of `u : ST → E` in all space-time
variables (`fderiv` applied `n` times, with values in nested spaces of continuous linear maps)
satisfies `Curve J`. For `n = 0` it is `Curve J u`. -/
def tower (J : Set ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ST → E) : ℕ → Prop
  | 0 => Curve J u
  | n+1 => tower J (fderiv ℝ u) n

/-- `Track T n u` says that `u : ST → E` is `C^∞` on the strip `cylinder T = (0,T) × ℝ²` and
that the time slices of its `n`-th nested space-time Fréchet derivative form a `C^∞` curve in
`L²` on `(0,T)`. -/
structure Track (T : ℝ) (n : ℕ) (u : ST → E) : Prop where
  /-- `u` is `C^∞` on the open strip `cylinder T`. -/
  smooth : ContDiffOn ℝ ∞ u (Temporal.cylinder T)
  /-- The `n`-th nested Fréchet derivative of `u` satisfies `Curve (Ioo 0 T)`. -/
  real : tower (Ioo 0 T) u n

namespace Track

/-- If `Track T n u` and `u = w` on `cylinder T`, then `Track T n w`. -/
lemma congr {w : ST → E} (a : Track T n u) (e : EqOn u w (Temporal.cylinder T)) :
    Track T n w := by
  refine ⟨a.smooth.congr e.symm,?_⟩
  induction n generalizing E with
  | zero => exact (show Curve (Ioo 0 T) u from a.real).congr fun _ k => e k
  | succ n ih =>
    exact ih (u:=fderiv ℝ u) (w:=fderiv ℝ w)
      ⟨a.smooth.fderiv_of_isOpen (cylinder_open _) (by simp),a.real⟩
      fun _ i => (e.eventuallyEq_of_mem ((cylinder_open _).mem_nhds i)).fderiv_eq

/-- If `Track T (n + 1) u`, then the Fréchet derivative satisfies `Track T n (fderiv ℝ u)`. -/
lemma col (a : Track T (n+1) u) : Track T n (fderiv ℝ u) :=
  ⟨a.smooth.fderiv_of_isOpen (cylinder_open _) (by simp),a.real⟩

/-- If `u` is `C^∞` on `cylinder T` and `Track T n (fderiv ℝ u)`, then `Track T (n + 1) u`. -/
lemma raise (h : ContDiffOn ℝ ∞ u (Temporal.cylinder T)) (a : Track T n (fderiv ℝ u)) :
    Track T (n+1) u := ⟨h,a.real⟩

/-- If `Track T n u`, then `u` is differentiable at every point of `cylinder T`. -/
lemma diff (a : Track T n u) (h : z ∈ Temporal.cylinder T) : DifferentiableAt ℝ u z :=
  (a.smooth.contDiffAt ((cylinder_open T).mem_nhds h)).differentiableAt (by simp)

/-- If `Track T n u` and `Track T n w`, then `Track T n (u + w)` (pointwise sum). -/
lemma add {w : ST → E} (a : Track T n u) (b : Track T n w) : Track T n (u+w) := by
  have h := a.smooth.add b.smooth
  induction n generalizing E with
  | zero => exact ⟨h,Curve.add a.real b.real⟩
  | succ n ih =>
    apply raise h
    have j := ih a.col b.col (a.col.smooth.add b.col.smooth)
    exact j.congr fun _ r => (((a.diff r).hasFDerivAt.add (b.diff r).hasFDerivAt).fderiv).symm

/-- If `Track T n u` and `L : E → F` is a continuous linear map between real normed spaces, then
`Track T n (L ∘ u)`. -/
lemma map (a : Track T n u) (L : Hom E F) : Track T n (⇑L ∘ u) := by
  induction n generalizing E F with
  | zero => exact ⟨L.contDiff.comp_contDiffOn a.smooth,Curve.map a.real L⟩
  | succ n ih =>
    apply raise (L.contDiff.comp_contDiffOn a.smooth)
    have j := ih a.col (ContinuousLinearMap.compL ℝ ST E F L)
    exact j.congr fun x h => (L.hasFDerivAt.comp x (a.diff h).hasFDerivAt).fderiv.symm

end Track

/-- If `Pullback s T f` with `0 < T < s.expiry`, then `Track T n f` for every `n`. The induction
writes `fderiv ℝ f` through the three directional derivatives of `f` along the time axis and the
two coordinate axes, each of which satisfies `Pullback s T` by `Pullback.col`. -/
lemma pull_track (a : Pullback s T f) (ht : 0<T) (b : T<s.expiry) (n : ℕ) : Track T n f := by
  induction n generalizing f with
  | zero => exact ⟨a.1,curve a ht b⟩
  | succ n ih =>
    apply Track.raise a.1
    let R := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ST ℝ
    have r (v : ST) := ih (a.col ht b v)
    have w := ((r (1,0)).map (R dt)).add
      (((r (0,ex)).map (R first)).add ((r (0,ey)).map (R second)))
    apply w.congr
    intro z _
    apply ContinuousLinearMap.ext
    intro x
    change Temporal.total (rate f z) (Atlas.grad f z).1 (Atlas.grad f z).2 x = fderiv ℝ f z x
    rw [total_val,decomposition]
    simp only [pair,smul_eq_mul]
    ring

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : ST → E} {v : ST → F} {J : Set ℝ} {n : ℕ}

/-- The `n`-th derivative tensor of `u : ST → E` in the space variables only:
`spatial n u (t,x)` is the `n`-th iterated Fréchet derivative of `y ↦ u (t,y)` at `x`, a
continuous `n`-linear map on the plane with values in `E`. -/
def spatial (n : ℕ) (u : ST → E) (z : ST) :=
  iteratedFDeriv ℝ n (fun x => u (z.1,x)) z.2

/-- If `Track T n u`, then the `n`-th iterated space-time derivative tensor
`iteratedFDeriv ℝ n u` (a continuous `n`-linear map on `ST`) satisfies `Curve (Ioo 0 T)`. -/
lemma Track.full (h : Track T n u) :
    Curve (Ioo 0 T) (iteratedFDeriv ℝ n u) := by
  induction n generalizing E with
  | zero =>
    exact Curve.map h.real
      (continuousMultilinearCurryFin0 ℝ ST E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ n ih =>
    apply ((ih h.col).map
      ((continuousMultilinearCurryRightEquiv' ℝ n ST E).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap)).congr
    intro z _
    exact (iteratedFDeriv_succ_eq_comp_right ..).symm

/-- If `Track T n u`, then the `n`-th spatial derivative tensor `spatial n u` satisfies
`Curve (Ioo 0 T)`. -/
lemma Track.space (h : Track T n u) :
    Curve (Ioo 0 T) (spatial n u) := by
  induction n generalizing E with
  | zero =>
    exact Curve.map h.real
      (continuousMultilinearCurryFin0 ℝ Plane E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ n ih =>
    let D (z : ST) := fderiv ℝ (fun x => u (z.1,x)) z.2
    let L := (ContinuousLinearMap.compL ℝ Plane ST E).flip
      (ContinuousLinearMap.inr ℝ ℝ Plane)
    have r : Track T n D := by
      apply (h.col.map L).congr
      intro z i
      have c := (h.diff i).hasFDerivAt.comp (f:=fun x => (z.1,x)) z.2
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
      exact c.fderiv.symm
    apply ((ih r).map
      ((continuousMultilinearCurryRightEquiv' ℝ n Plane E).symm
        |>.toContinuousLinearEquiv.toContinuousLinearMap)).congr
    intro z _
    exact (iteratedFDeriv_succ_eq_comp_right (𝕜:=ℝ)
      (f:=fun x => u (z.1,x)) (x:=z.2) (n:=n)).symm

/-- If `Curve (Ioo 0 b) u` for every `b` with `0 < b < T`, then `Curve (Ioo 0 T) u`. -/
lemma local_curve
    (k : ∀ b, 0<b → b<T → Curve (Ioo 0 b) u) : Curve (Ioo 0 T) u := by
  refine ⟨fun t i => ?_,fun t i => ?_⟩
  · obtain ⟨b,v,w⟩ := exists_between i.2
    exact ((k b (i.1.trans v) w).c.contDiffAt (Ioo_mem_nhds i.1 v)).contDiffWithinAt
  obtain ⟨b,v,w⟩ := exists_between i.2
  exact (k b (i.1.trans v) w).rep t ⟨i.1,v⟩

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

open Piece

/-- `Throughout s f` says that the scalar field `f` satisfies `Pullback s b f` for every `b` with
`0 < b < s.expiry`: on each such strip `f` is `C^∞` and the translates of `f ∘ chart s` are smooth
in `C_b(ℝ²)` and in `L²(ℝ²)`. -/
def Throughout (s : Start) (f : ST → ℝ) := ∀ b, 0<b → b<s.expiry → Pullback s b f

/-- The pressure derivative `∂ₓp = column (0,ex) (pressure s)` satisfies `Throughout s`. Composed
with the particle map it is minus the first acceleration component, `-field s a₁`
(`pressure_grad`). -/
lemma press_x (s : Start) : Throughout s (column (0,ex) (pressure s)) := by
  intro b i k
  refine ⟨col_on (fun z a => (pressure_c (s:=s) (promote k a)).contDiffWithinAt) _,?_⟩
  have w := (stored_field i k a₁).mul (CBound.const b (-1))
  apply w.congr
  intro z j
  simp only [neg_one_mul]
  exact (congrArg Prod.fst (pressure_grad (s:=s) (promote k j))).symm

/-- The pressure derivative `∂ᵧp = column (0,ey) (pressure s)` satisfies `Throughout s`. Composed
with the particle map it is `-(field s a₂ - field s temp)`, minus the second acceleration
component plus the temperature (`pressure_grad`). -/
lemma press_y (s : Start) : Throughout s (column (0,ey) (pressure s)) := by
  intro b i k
  refine ⟨col_on (fun z a => (pressure_c (s:=s) (promote k a)).contDiffWithinAt) _,?_⟩
  have w := ((stored_field i k a₂).mul (CBound.const b (-1))).add (stored_field i k temp)
  apply w.congr
  intro z j
  have d : column (0,ey) (pressure s) (chart s z) = -(field s a₂ z-field s temp z) :=
    congrArg Prod.snd (pressure_grad (s:=s) (promote k j))
  rw [Function.comp_apply,d]
  ring

/-- If `Throughout s f`, then for every `n` the `n`-th iterated space-time derivative tensor of
`f` satisfies `Curve` on the whole interval `(0, s.expiry)`. -/
lemma Throughout.full (k : Throughout s f) (n : ℕ) :
    Curve (Ioo 0 s.expiry) (iteratedFDeriv ℝ n f) :=
  local_curve fun b p q => (pull_track (k b p q) p q n).full

/-- If `Throughout s f`, then for every `n` the `n`-th spatial derivative tensor `spatial n f`
satisfies `Curve` on the whole interval `(0, s.expiry)`. -/
lemma Throughout.space (k : Throughout s f) (n : ℕ) :
    Curve (Ioo 0 s.expiry) (spatial n f) :=
  local_curve fun b p q => (pull_track (k b p q) p q n).space

/-- If `Throughout s f`, then `f` itself satisfies `Curve` on the whole interval
`(0, s.expiry)`. -/
lemma Throughout.origin (k : Throughout s f) :
    Curve (Ioo 0 s.expiry) f :=
  local_curve fun b p q => curve (k b p q) p q

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u : ST → E} {v : ST → F} {J : Set ℝ} {n : ℕ}

/-- The open time interval `(-a, T)` of the shifted solution `flow s`, where `a` is the time
component of `Atlas.offset s` and `T = lifespan s = s.expiry - a`. It is the image of
`(0, s.expiry)` under `t ↦ t - a`. -/
def interval (s : Start) := Ioo (-(Atlas.offset s).1) (lifespan s)

/-- If `u : ST → E` satisfies `Curve` on `(0, s.expiry)`, then its translate
`move (Atlas.offset s) u`, `z ↦ u (z + offset)`, satisfies `Curve (interval s)`. The space
component of the offset vanishes (`axis`), so only time is shifted. -/
lemma move_curve (h : Curve (Ioo 0 s.expiry) u) :
    Curve (interval s) (move (Atlas.offset s) u) := by
  let σ (t : ℝ) := t + (Atlas.offset s).1
  have c : ContDiffOn ℝ ∞ σ (interval s) := by unfold σ;fun_prop
  have k : MapsTo σ (interval s) (Ioo 0 s.expiry) := fun t i =>
    ⟨neg_lt_iff_pos_add.mp i.1,lt_sub_iff_add_lt.mp i.2⟩
  apply (h.change_time c k).congr
  intro z _
  change u (z.1+(Atlas.offset s).1,z.2) = u (z.1+(Atlas.offset s).1,z.2+(Atlas.offset s).2)
  rw [axis,add_zero]

/-- If `Throughout s f`, then on the shifted interval `interval s` the translate
`move (Atlas.offset s) f`, its `n`-th iterated space-time derivative tensor and its `n`-th spatial
derivative tensor each satisfy `Curve`, for every `n`. -/
lemma shifted (h : Throughout s f) (n : ℕ) :
    Curve (interval s) (move (Atlas.offset s) f) ∧
    Curve (interval s) (iteratedFDeriv ℝ n (move (Atlas.offset s) f)) ∧
    Curve (interval s) (spatial n (move (Atlas.offset s) f)) := by
  refine ⟨move_curve h.origin,(move_curve (h.full n)).congr ?_,(move_curve (h.space n)).congr ?_⟩
  · intro z _
    exact (iteratedFDeriv_comp_add_right (f:=f) n (Atlas.offset s) z).symm
  intro z _
  simp only [move,spatial,Prod.fst_add,Prod.snd_add,axis,add_zero]
  have e (x : Plane) : (z.1,x)+Atlas.offset s = (z.1+(Atlas.offset s).1,x) :=
    Prod.ext rfl (by simp [axis])
  simp only [e]

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

open Piece

/-- `Uniform T f` says that energy and amplitude of `f` are bounded uniformly on the open time
interval `(0,T)`: there is one constant `B` such that for every `t ∈ (0,T)` the slice
`x ↦ f (t,x)` is continuous and square integrable (`Sq`), `∫ f (t,x)² dx ≤ B`, and
`|f (t,x)| ≤ B` for all `x`. -/
def Uniform (T : ℝ) (f : ST → ℝ) :=
  ∃ B : ℝ, ∀ t ∈ Ioo 0 T, Sq (fun x => f (t,x)) ∧
    (∫ x : Plane, f (t,x)^2) ≤ B ∧ ∀ x : Plane, |f (t,x)| ≤ B

/-- If `Uniform T f` and `f (t,x) = g (t,x)` for all `t ∈ (0,T)` and all `x`, then
`Uniform T g`. -/
lemma Uniform.congr (h : Uniform T f) (e : ∀ t ∈ Ioo 0 T, ∀ x : Plane, f (t,x) = g (t,x)) :
    Uniform T g := by
  obtain ⟨B,k⟩ := h
  refine ⟨B,fun t i => ?_⟩
  simp only [← e t i]
  exact k _ i

/-- If `Uniform T f`, then `Uniform T (-f)`, with the same constant. -/
lemma Uniform.neg (h : Uniform T f) : Uniform T (fun z => -f z) := by
  obtain ⟨B,k⟩ := h
  refine ⟨B,fun t i => ⟨(k _ i).1.neg,?_⟩⟩
  simpa only [even_two.neg_pow,abs_neg] using (k _ i).2

/-- If `Uniform T f` and `Uniform T g`, then `Uniform T (f - g)`. (If `A` and `B` are constants
for `f` and `g`, the proof uses `max (2 (A + B)) (A + B)`, from `(f - g)² ≤ 2 (f² + g²)`.) -/
lemma Uniform.sub (h : Uniform T f) (j : Uniform T g) :
    Uniform T (fun z => f z-g z) := by
  obtain ⟨A,a⟩ := h
  obtain ⟨B,b⟩ := j
  refine ⟨max (2*(A+B)) (A+B),fun t i => ?_⟩
  obtain ⟨u,p,m⟩ := a t i
  obtain ⟨v,q,n⟩ := b t i
  refine ⟨u.sub v,le_max_of_le_left ?_,fun x => le_max_of_le_right
    ((abs_sub _ _).trans (add_le_add (m x) (n x)))⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add p q) (show (0:ℝ)≤2 by norm_num))
  rw [←integral_add u.int v.int,←integral_const_mul]
  apply integral_mono (u.sub v).int ((u.int.add v.int).const_mul _)
  intro x
  change (f (t,x)-g (t,x))^2 ≤ 2*(f (t,x)^2+g (t,x)^2)
  linarith only [sq_nonneg (f (t,x)+g (t,x))]

/-- Each Eulerian component `value s h` (displacement, velocity, acceleration or temperature in
physical coordinates) satisfies `Uniform s.expiry`, with constant `Atlas.budget s h`. The energy
is computed in label coordinates by the unit Jacobian (`value_norm`). -/
lemma uniform_value (s : Start) (h : Piece) : Uniform s.expiry (value s h) := by
  refine ⟨Atlas.budget s h,fun t i => ?_⟩
  obtain ⟨b,u,v⟩ := exists_between i.2
  have j := values (value_stored (i.1.trans u) v h) v t ⟨i.1,u⟩
  refine ⟨⟨continuous_iff_continuousAt.mpr fun x =>
    (value_c (s:=s) (z:=(t,x)) h i).continuousAt.comp (f:=fun y => (t,y))
      (continuousAt_const.prodMk continuousAt_id),(scalar_components j).1⟩,?_,?_⟩
  · rw [value_norm i]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((squarePath s h).norm_coe_le_norm _) 2).trans
      (le_add_of_nonneg_left (norm_nonneg (boundedPath s h)))
  intro x
  exact (value_bound i h x).trans (le_add_of_nonneg_right (sq_nonneg _))

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane.Fiber.Sobolev
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open Temporal Atlas Uniqueness
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {z : ST}

open Piece

/-- The pressure derivative `∂ₓp = column (0,ex) (pressure s)` satisfies `Uniform s.expiry`: on
`(0, s.expiry)` it equals `-value s a₁`. -/
lemma uniform_px (s : Start) : Uniform s.expiry (column (0,ex) (pressure s)) := by
  apply (uniform_value s a₁).neg.congr
  intro t i x
  obtain ⟨p,rfl⟩ := (bij (s:=s) i).2 x
  rw [value_pos i]
  exact (congrArg Prod.fst (pressure_grad (s:=s) (z:=(t,p)) i)).symm

/-- The pressure derivative `∂ᵧp = column (0,ey) (pressure s)` satisfies `Uniform s.expiry`: on
`(0, s.expiry)` it equals `-(value s a₂ - value s temp)`. -/
lemma uniform_py (s : Start) : Uniform s.expiry (column (0,ey) (pressure s)) := by
  apply ((uniform_value s a₂).sub (uniform_value s temp)).neg.congr
  intro t i x
  obtain ⟨p,rfl⟩ := (bij (s:=s) i).2 x
  rw [value_pos i,value_pos i]
  exact (congrArg Prod.snd (pressure_grad (s:=s) (z:=(t,p)) i)).symm

/-- The set of the five physical scalar fields of the shifted solution `flow s`: the velocity
components `U`, `V`, the temperature `H`, and the two entries `∂ₓP`, `∂ᵧP` of the pressure
gradient. -/
def physical (s : Start) : Set (ST → ℝ) :=
  {(flow s).U,(flow s).V,(flow s).H,column (0,ex) (flow s).P,column (0,ey) (flow s).P}

/-- Each `f ∈ physical s` is the translate `move (Atlas.offset s) g` of a field `g` that satisfies
both `Throughout s` and `Uniform s.expiry`. -/
lemma represent (i : f ∈ physical s) :
    ∃ g, Throughout s g ∧ Uniform s.expiry g ∧ f = move (Atlas.offset s) g := by
  have h (k : Piece) : Throughout s (value s k) := fun _ p q => value_stored p q k
  simp only [physical,mem_insert_iff,mem_singleton_iff] at i
  rcases i with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,h v₁,uniform_value s v₁,rfl⟩
  · exact ⟨_,h v₂,uniform_value s v₂,rfl⟩
  · exact ⟨_,h temp,uniform_value s temp,rfl⟩
  · exact ⟨_,press_x s,uniform_px s,advance_col s (pressure s) (0,ex)⟩
  exact ⟨_,press_y s,uniform_py s,advance_col s (pressure s) (0,ey)⟩

/-- Summary for each of the five fields `f ∈ physical s` on the shifted interval `interval s`.
There is `C` such that for all `t` in the interval `x ↦ f (t,x)²` is integrable with integral at
most `C` and `|f (t,x)| ≤ C` for all `x`. Moreover `f`, and for every `n` its `n`-th iterated
space-time derivative tensor and its `n`-th spatial derivative tensor, satisfy
`Curve (interval s)`. It is used for `sobolev_blowup` and in `Proof/Embedding.lean`. -/
lemma five (i : f ∈ physical s) :
    (∃ C : ℝ, ∀ t ∈ interval s,
      Integrable (fun x : Plane => f (t,x)^2) volume ∧
      (∫ x : Plane, f (t,x)^2) ≤ C ∧ (∀ x : Plane, |f (t,x)| ≤ C)) ∧
    Curve (interval s) f ∧
    ∀ n : ℕ, Curve (interval s) (iteratedFDeriv ℝ n f) ∧ Curve (interval s) (spatial n f) := by
  obtain ⟨g,h,⟨C,c⟩,rfl⟩ := represent i
  refine ⟨⟨C,fun t j => ?_⟩,(shifted h 0).1,fun n => (shifted h n).2⟩
  have p := c (t+(Atlas.offset s).1) ⟨neg_lt_iff_pos_add.mp j.1,lt_sub_iff_add_lt.mp j.2⟩
  simp only [move]
  have a (x : Plane) : (t,x)+Atlas.offset s = (t+(Atlas.offset s).1,x) :=
    Prod.ext rfl (by simp [axis])
  simp only [a]
  exact ⟨p.1.int,p.2⟩

end
end BoussinesqWholePlane.Fiber.Sobolev

namespace BoussinesqWholePlane
open Set Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

open BoussinesqWholePlane.Fiber BoussinesqWholePlane.Fiber.Atlas BoussinesqWholePlane.Fiber.Sobolev

/-- Finite-time blowup with smooth time dependence in `L²`. There are `a > 0`, `T > 0` and
functions `u`, `v`, `θ`, `p` of `(t,(x,y))`, all `C^∞` on `-a < t < T`, which solve the unforced
inviscid Boussinesq equations there: `Dₜu + ∂ₓp = 0`, `Dₜv + ∂ᵧp = θ`, `Dₜθ = 0`,
`∂ₓu + ∂ᵧv = 0`, with `Dₜ = ∂ₜ + u ∂ₓ + v ∂ᵧ`. For each `f` among `u`, `v`, `θ`, `∂ₓp`, `∂ᵧp`
there is a constant `C` (depending on `f`, not on `t`) such that for all `t ∈ (-a,T)` the
function `f (t,·)²` is integrable with `∫ f (t,·)² ≤ C` and `|f (t,x)| ≤ C` for all `x`; there is
a `C^∞` curve in `L²(ℝ²)` on `(-a,T)` whose value at each such `t` equals `f (t,·)` almost
everywhere; and for every `n` there are such curves, with values in `L²` of the plane with
multilinear-map coefficients, for the `n`-th iterated space-time derivative tensor of `f` and for
the `n`-th iterated derivative tensor of `f (t,·)` in the space variables. For `t ∈ [0,T)` the
temperature vanishes at all `x` with `‖x‖ > R` for one `R` (sup norm on `ℝ × ℝ`). As `t ↑ T`,
`-∂ᵧθ (t,0)` and `max (|∂ₓu|, |∂ᵧu|, |∂ₓv|, |∂ᵧv|)` at `(t,0)` (the product norm of the velocity
gradient) tend to `+∞`, and no function `g` that agrees with `θ` at the points of some
neighbourhood of `(T,0)` whose time lies in `(0,T)` is `C¹` at `(T,0)`. -/
theorem sobolev_blowup :
    ∃ (a T : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ),
      0 < a ∧ 0 < T ∧
      (∀ f ∈ ({u,v,θ,p} : Set (ℝ × ℝ × ℝ → ℝ)),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
      (∀ t ∈ Ioo (-a) T, ∀ x : ℝ × ℝ,
        let z := (t,x)
        let D := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f z
        let adv := fun f => D f (1,0,0) + u z * D f (0,1,0) + v z * D f (0,0,1)
        adv u + D p (0,1,0) = 0 ∧
        adv v + D p (0,0,1) = θ z ∧
        adv θ = 0 ∧
        D u (0,1,0) + D v (0,0,1) = 0) ∧
      (∀ f ∈ ({u,v,θ,(fun z => fderiv ℝ p z (0,1,0)),
          (fun z => fderiv ℝ p z (0,0,1))} : Set (ℝ × ℝ × ℝ → ℝ)),
        (∃ C : ℝ, ∀ t ∈ Ioo (-a) T,
          Integrable (fun x : ℝ × ℝ => f (t,x)^2) volume ∧
          (∫ x : ℝ × ℝ, f (t,x)^2) ≤ C ∧ (∀ x : ℝ × ℝ, |f (t,x)| ≤ C)) ∧
        (∃ F : ℝ → Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
          ContDiffOn ℝ ∞ F (Ioo (-a) T) ∧
          ∀ t ∈ Ioo (-a) T, ∀ᵐ x ∂volume, F t x = f (t,x)) ∧
        ∀ n : ℕ,
          (∃ G : ℝ → Lp ((ℝ × ℝ × ℝ) [×n]→L[ℝ] ℝ) 2 (volume : Measure (ℝ × ℝ)),
            ContDiffOn ℝ ∞ G (Ioo (-a) T) ∧
            ∀ t ∈ Ioo (-a) T, ∀ᵐ x ∂volume, G t x = iteratedFDeriv ℝ n f (t,x)) ∧
          (∃ H : ℝ → Lp ((ℝ × ℝ) [×n]→L[ℝ] ℝ) 2 (volume : Measure (ℝ × ℝ)),
            ContDiffOn ℝ ∞ H (Ioo (-a) T) ∧
            ∀ t ∈ Ioo (-a) T, ∀ᵐ x ∂volume,
              H t x = iteratedFDeriv ℝ n (fun y => f (t,y)) x)) ∧
      (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : ℝ × ℝ, R < ‖x‖ → θ (t,x) = 0) ∧
      Tendsto (fun t => -(fderiv ℝ θ (t,0,0) (0,0,1))) (𝓝[<] T) atTop ∧
      Tendsto (fun t =>
        let X := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f (t,0,0) (0,1,0)
        let Y := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f (t,0,0) (0,0,1)
        ‖((X u,Y u),(X v,Y v))‖) (𝓝[<] T) atTop ∧
      ∀ g : ℝ × ℝ × ℝ → ℝ,
        (∀ᶠ z in 𝓝 (T,(0 : ℝ × ℝ)), z.1 ∈ Ioo 0 T → g z = θ z) →
        ¬ContDiffAt ℝ 1 g (T,0,0) := by
  obtain ⟨s⟩ := Start.exists
  refine ⟨(offset s).1,lifespan s,(flow s).U,(flow s).V,(flow s).H,(flow s).P,
    offset_pos s,lifespan_pos s,?_,?_,?_,
    ⟨1+width s,fun _ h x k => confinement h x k⟩,
    fixed_blowup s,velocity_blowup s,local_obstruction s⟩
  · intro f hf
    have hc := translate_c s (offset s)
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    exact hc.2.2.2
  · intro t h x
    exact move_eq (solution s) (offset s) (t,x)
      (equations (s:=s) (z:=(t,x)+offset s)
        ⟨neg_lt_iff_pos_add.mp h.1,lt_sub_iff_add_lt.mp h.2⟩)
  intro f i
  obtain ⟨b,u,k⟩ := five (s:=s) (f:=f) i
  refine ⟨b,⟨_,u.c,u.rep⟩,fun n => ?_⟩
  obtain ⟨g,h⟩ := k n
  exact ⟨⟨_,g.c,g.rep⟩,⟨_,h.c,h.rep⟩⟩

end
end BoussinesqWholePlane
