/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Solution

/-!
# Two-parameter scaling of a whole-plane classical solution

For real parameters `c` (time) and `d ≠ 0` (space), the Boussinesq system
`∂ₜu + u·∇u + ∇p = (0,θ)`, `∂ₜθ + u·∇θ = 0`, `div u = 0` is invariant under
`(u, v)(t,x) ↦ (c/d) (u, v)(ct,dx)`, `θ(t,x) ↦ (c²/d) θ(ct,dx)`, `p(t,x) ↦ (c/d)² p(ct,dx)`.
The time multiplier `c > 0` prescribes the singular time: a solution on the strip `-a < t < T`
becomes one on `-a/c < t < τ` when `cτ = T`. With `c` fixed and `d` large, spatial compression
and the associated amplitude factors make the fields and their squared `L²` norms uniformly
small, while the blowup rates at the origin are only multiplied by positive constants.

Fields are functions of `(t,(x,y))` with the time coordinate first (`Cauchy.Field`), and `dt`,
`dx`, `dy`, `material`, `Solves`, `SmoothL2`, `gradientNorm` are those of
`BoussinesqWholePlane.Proof.Problem`.

## Main definitions

* `Dilation.zoom`: the linear map `(t,x) ↦ (ct,dx)` of space-time.
* `Dilation.scale`: the rescaled field `(t,x) ↦ b f(ct,dx)`.
* `Dilation.strip`: the open space-time strip `-a < t < T`.
* `Dilation.Tiny`: smallness of a field at one time in `L²` and in sup norm, with all spatial
  derivatives square integrable.

## Main results

* `Dilation.equations`: the rescaled fields solve the Boussinesq system.
* `Dilation.smooth`: the rescaled field is `C^∞` on the rescaled strip.
* `Dilation.orders`: square integrability of spatial derivatives survives the rescaling.
* `Dilation.small`: for all large `d` the field `(b/d) f(ct,dx)` is `Tiny ε`.
* `Dilation.rescaled_limits`: the three blowup limits at the origin are transported from time
  `T` to time `τ`.

These are combined in `BoussinesqWholePlane.Proof.Rescaled` (theorem `prescribed_blowup`).
Companion: Section 18.3, "A prescribed time and small amplitudes" (page 86 of the proof
companion).
-/

namespace BoussinesqWholePlane.Cauchy
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Dilation

variable {a T τ c d b ε t : ℝ} {f g u v θ p : Field} {z : ℝ × Plane}

/-- Simultaneous change of scale in time and space: the continuous linear map
`(t, x) ↦ (c t, d x)` of space-time `ℝ × ℝ²`, with time factor `c` and spatial factor `d`. -/
def zoom (c d : ℝ) : (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
  (c • ContinuousLinearMap.fst ℝ ℝ Plane).prod (d • ContinuousLinearMap.snd ℝ ℝ Plane)

/-- Evaluation of `zoom`: `zoom c d (t, x) = (c t, d x)`, with `d` acting on the plane by scalar
multiplication. -/
lemma zoom_apply (c d : ℝ) (z : ℝ × Plane) : zoom c d z = (c*z.1,d • z.2) := rfl

/-- The rescaled field `(t, x) ↦ b · f(c t, d x)`: the field `f` composed with `zoom c d` and
multiplied by the amplitude `b`. -/
def scale (c d b : ℝ) (f : Field) (z : ℝ × Plane) := b * f (zoom c d z)

/-- Pointwise formula for the rescaled field: `scale c d b f (t, x) = b · f(c t, d x)`. -/
lemma sliced (c d b : ℝ) (f : Field) (t : ℝ) (x : Plane) :
    scale c d b f (t,x) = b * f (c*t,d • x) := rfl

/-- Chain rule for the rescaled field: if `f` is differentiable at `zoom c d z`, then the Fréchet
derivative of `scale c d b f` at `z` in the direction `w` equals `b` times the derivative of `f`
at `zoom c d z` in the direction `zoom c d w`. -/
lemma derivative (b : ℝ) (h : DifferentiableAt ℝ f (zoom c d z)) (w : ℝ × Plane) :
    fderiv ℝ (scale c d b f) z w = b * fderiv ℝ f (zoom c d z) (zoom c d w) := by
  have e := ((h.hasFDerivAt.comp z (zoom c d).hasFDerivAt).const_mul b).fderiv
  exact DFunLike.congr_fun e w

/-- Time derivative of the rescaled field: if `f` is differentiable at `zoom c d z`, then
`∂ₜ(scale c d b f)(z) = b c · ∂ₜf(zoom c d z)`. -/
lemma time (b : ℝ) (h : DifferentiableAt ℝ f (zoom c d z)) :
    dt (scale c d b f) z = b * (c * dt f (zoom c d z)) := by
  have e : zoom c d (1,0,0) = c • ((1,0,0) : ℝ × Plane) := by
    simp [zoom_apply,Prod.smul_mk]
  unfold dt
  rw [derivative b h,e,map_smul,smul_eq_mul]

/-- Horizontal derivative of the rescaled field: if `f` is differentiable at `zoom c d z`, then
`∂ₓ(scale c d b f)(z) = b d · ∂ₓf(zoom c d z)`. -/
lemma first (b : ℝ) (h : DifferentiableAt ℝ f (zoom c d z)) :
    dx (scale c d b f) z = b * (d * dx f (zoom c d z)) := by
  have e : zoom c d (0,1,0) = d • ((0,1,0) : ℝ × Plane) := by
    simp [zoom_apply,Prod.smul_mk]
  unfold dx
  rw [derivative b h,e,map_smul,smul_eq_mul]

/-- Vertical derivative of the rescaled field: if `f` is differentiable at `zoom c d z`, then
`∂ᵧ(scale c d b f)(z) = b d · ∂ᵧf(zoom c d z)`. -/
lemma second (b : ℝ) (h : DifferentiableAt ℝ f (zoom c d z)) :
    dy (scale c d b f) z = b * (d * dy f (zoom c d z)) := by
  have e : zoom c d (0,0,1) = d • ((0,0,1) : ℝ × Plane) := by
    simp [zoom_apply,Prod.smul_mk]
  unfold dy
  rw [derivative b h,e,map_smul,smul_eq_mul]

/-- Scaling of the material derivative. Let `d ≠ 0` and let `f` be differentiable at
`zoom c d z`. With the velocity rescaled by the amplitude `c/d`, the material derivative
`∂ₜ + u ∂ₓ + v ∂ᵧ` of `scale c d b f` at `z` equals `b c` times the material derivative of `f`
along `(u, v)` at `zoom c d z`. No regularity of `u`, `v` is needed. -/
lemma advect (u v : Field) (b : ℝ) (hd : d ≠ 0) (h : DifferentiableAt ℝ f (zoom c d z)) :
    material (scale c d (c/d) u) (scale c d (c/d) v) (scale c d b f) z =
      b*c * material u v f (zoom c d z) := by
  unfold material
  rw [time b h,first b h,second b h]
  unfold scale
  field_simp

/-- Scaling invariance of the Boussinesq system at one point. Let `d ≠ 0`, let `u`, `v`, `θ`, `p`
be differentiable at `zoom c d z` and satisfy `Solves` there. Then the fields
`(c/d) u(ct,dx)`, `(c/d) v(ct,dx)`, `(c²/d) θ(ct,dx)`, `(c/d)² p(ct,dx)` satisfy `Solves` at
`z`. -/
lemma equations (hd : d ≠ 0)
    (hu : DifferentiableAt ℝ u (zoom c d z)) (hv : DifferentiableAt ℝ v (zoom c d z))
    (hθ : DifferentiableAt ℝ θ (zoom c d z)) (hp : DifferentiableAt ℝ p (zoom c d z))
    (e : Solves u v θ p (zoom c d z)) :
    Solves (scale c d (c/d) u) (scale c d (c/d) v) (scale c d (c^2/d) θ)
      (scale c d ((c/d)^2) p) z := by
  rcases e with ⟨i,j,k,l⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [advect u v _ hd hu,first _ hp]
    calc
      _ = c^2/d * (material u v u (zoom c d z) + dx p (zoom c d z)) := by
        field_simp
      _ = 0 := by rw [i,mul_zero]
  · rw [advect u v _ hd hv,second _ hp]
    calc
      _ = c^2/d * (material u v v (zoom c d z) + dy p (zoom c d z)) := by
        field_simp
      _ = _ := by rw [j]; rfl
  · rw [advect u v _ hd hθ,k,mul_zero]
  rw [first _ hu,second _ hv,←mul_add,←mul_add,l,mul_zero,mul_zero]

/-- The open space-time strip `{(t, x) | -a < t < T}`, with no restriction on `x`. -/
abbrev strip (a T : ℝ) := {z : ℝ × Plane | -a < z.1 ∧ z.1 < T}

/-- The strip `-a < t < T` is an open subset of space-time. -/
lemma open_strip (a T : ℝ) : IsOpen (strip a T) :=
  isOpen_Ioo.preimage continuous_fst

/-- A field that is `C^∞` on the strip `-a < t < T` is differentiable at each of its points. -/
lemma der (s : ContDiffOn ℝ ∞ f (strip a T)) (hz : z ∈ strip a T) :
    DifferentiableAt ℝ f z :=
  (s.contDiffAt ((open_strip a T).mem_nhds hz)).differentiableAt (by simp)

/-- If `c > 0` and `c τ = T`, then `zoom c d` maps the strip `-a/c < t < τ` into the strip
`-a < t < T`, for every spatial factor `d`. -/
lemma zoom_strip (hc : 0 < c) (e : c*τ = T) (hz : z ∈ strip (a/c) τ) :
    zoom c d z ∈ strip a T := by
  change -a < c*z.1 ∧ c*z.1 < T
  have r := hz.1
  rw [←neg_div] at r
  exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ hc).mp r,
    (mul_lt_mul_of_pos_left hz.2 hc).trans_eq e⟩

/-- If `c > 0`, `c τ = T` and `f` is `C^∞` on the strip `-a < t < T`, then for all `d` and `b`
the rescaled field `(t, x) ↦ b · f(c t, d x)` is `C^∞` on the strip `-a/c < t < τ`. -/
lemma smooth (d b : ℝ) (hc : 0 < c) (e : c*τ = T) (s : ContDiffOn ℝ ∞ f (strip a T)) :
    ContDiffOn ℝ ∞ (scale c d b f) (strip (a/c) τ) :=
  contDiffOn_const.mul (s.comp (zoom c d).contDiff.contDiffOn fun _ h => zoom_strip hc e h)

/-- If `f` is `C^∞` on the strip `-a < t < T` and `t ∈ (-a, T)`, then the time slice
`x ↦ f(t, x)` is `C^∞` on the whole plane. -/
lemma slice (s : ContDiffOn ℝ ∞ f (strip a T)) (hi : t ∈ Ioo (-a) T) :
    ContDiff ℝ ∞ (fun x => f (t,x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (s.contDiffAt ((open_strip a T).mem_nhds
      (show (t,x) ∈ strip a T from hi))).comp (f:=fun x => (t,x)) x
        (contDiffAt_const.prodMk contDiffAt_id)

/-- Finiteness of a spatial Sobolev integral is preserved at every order: if `w : ℝ² → ℝ` is
`C^∞`, `d ≠ 0`, and the squared norm of the `n`-th derivative tensor of `w` is integrable over
the plane, then the same holds for the rescaled function `y ↦ b · w(d y)`. -/
lemma orders (b : ℝ) (hd : d ≠ 0) {w : Plane → ℝ} (s : ContDiff ℝ ∞ w) (n : ℕ)
    (h : Integrable (fun x => ‖iteratedFDeriv ℝ n w x‖^2) volume) :
    Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => b * w (d • y)) x‖^2) volume := by
  let L := d • (1 : Plane →L[ℝ] Plane)
  have cs : ContDiff ℝ ∞ (w ∘ L) := s.comp L.contDiff
  have cw : ContDiff ℝ ∞ (fun y => b • (w ∘ L) y) := (contDiff_const (c:=b)).smul cs
  have ci := cw.continuous_iteratedFDeriv (m:=n) (by simp)
  change Integrable (fun x => ‖iteratedFDeriv ℝ n (fun y => b • (w ∘ L) y) x‖^2) volume
  apply (((h.comp_smul hd).mul_const ((∏ _i : Fin n, ‖L‖)^2)).const_mul (‖b‖^2)).mono'
    (ci.norm.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  change ‖‖iteratedFDeriv ℝ n (fun y => b • (w ∘ L) y) x‖^2‖ ≤
    ‖b‖^2 * (‖iteratedFDeriv ℝ n w (L x)‖^2 * (∏ _i : Fin n, ‖L‖)^2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    iteratedFDeriv_const_smul_apply' (cs.contDiffAt.of_le (by simp)),norm_smul,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←mul_pow,L.iteratedFDeriv_comp_right s x (by simp)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) 2

/-- Smallness of the field `g` at time `t`, with tolerance `ε`: `g(t,·)²` is integrable over the
plane with `∫ g(t,·)² < ε`, `|g(t,x)| < ε` for every `x`, and for every `n` the squared norm of
the `n`-th spatial derivative tensor of `g(t,·)` is integrable (no bound is asserted for the
derivatives). -/
def Tiny (ε : ℝ) (g : Field) (t : ℝ) : Prop :=
  Integrable (fun x : Plane => g (t,x)^2) volume ∧
  (∫ x : Plane, g (t,x)^2) < ε ∧
  (∀ x : Plane, |g (t,x)| < ε) ∧
  ∀ n : ℕ, Integrable (fun x : Plane => ‖iteratedFDeriv ℝ n (fun y => g (t,y)) x‖^2) volume

/-- Smallness after strong spatial compression. Let `ε > 0`, `a > 0`, let `f` be `C^∞` on the
strip `-a < t < T` and satisfy `SmoothL2 a T f`, and suppose all spatial derivative tensors of
`f(t,·)` are square integrable for every `t ∈ [0, T)`. Then, for any `c` and `b`, for all
sufficiently large `d` the field `(t, x) ↦ (b/d) · f(c t, d x)` is `Tiny ε` at every time `t` with
`c t ∈ [0, T)`. Only the uniform bound `C` on `∫ f(t,·)²` and on `|f|` from `SmoothL2` is used:
the rescaled squared `L²` norm is at most `(b/d)² C` once `d ≥ 1`, and the sup norm at most
`|b/d| C`. -/
lemma small (c b : ℝ) (he : 0 < ε) (ha : 0 < a)
    (s : ContDiffOn ℝ ∞ f (strip a T)) (h : SmoothL2 a T f)
    (o : ∀ t ∈ Ico 0 T, ∀ n : ℕ,
      Integrable (fun x : Plane => ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖^2) volume) :
    ∀ᶠ d : ℝ in atTop, ∀ t : ℝ, c*t ∈ Ico 0 T → Tiny ε (scale c d (b/d) f) t := by
  obtain ⟨C,H⟩ := h.1
  have k : Tendsto (fun d : ℝ => b/d) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have k₂ : Tendsto (fun d : ℝ => (b/d)^2*C) atTop (𝓝 0) := by
    simpa using (k.pow 2).mul_const C
  have k₁ : Tendsto (fun d : ℝ => |b/d| * C) atTop (𝓝 0) := by
    simpa using k.abs.mul_const C
  filter_upwards [eventually_ge_atTop (1:ℝ),k₁.eventually (gt_mem_nhds he),
    k₂.eventually (gt_mem_nhds he)] with d i j l
  have hd := zero_lt_one.trans_le i
  intro t ht
  have t' : c*t ∈ Ioo (-a) T := ⟨(neg_neg_of_pos ha).trans_le ht.1,ht.2⟩
  obtain ⟨int,bound,point⟩ := H _ t'
  refine ⟨?_,?_,?_,fun n => orders _ hd.ne' (slice s t') n (o (c*t) ht n)⟩
  · simp only [sliced,mul_pow]
    exact (int.comp_smul hd.ne').const_mul _
  · simp only [sliced,mul_pow]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
      (fun x : Plane => f (c*t,x)^2) d (hR:=hd.le),smul_eq_mul]
    apply lt_of_le_of_lt _ l
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans _ bound
    exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ i))
  intro x
  rw [sliced,abs_mul]
  exact (mul_le_mul_of_nonneg_left (point _) (abs_nonneg _)).trans_lt j

/-- Scaling of the velocity gradient at the origin. Let `c > 0`, `d ≠ 0`, and let `u`, `v` be
differentiable at `(c t, 0)`. Then the velocity `(c/d) (u, v)(c t, d x)` satisfies
`gradientNorm = c · gradientNorm u v (c t)` at time `t`, independently of `d`. -/
lemma grad (hc : 0 < c) (hd : d ≠ 0)
    (hu : DifferentiableAt ℝ u (zoom c d (t,0)))
    (hv : DifferentiableAt ℝ v (zoom c d (t,0))) :
    gradientNorm (scale c d (c/d) u) (scale c d (c/d) v) t = c * gradientNorm u v (c*t) := by
  unfold gradientNorm
  rw [first _ hu,second _ hu,first _ hv,second _ hv]
  have k (x : ℝ) : c/d * (d*x) = c*x := by field_simp
  simp only [k,zoom_apply,smul_zero]
  simpa only [Prod.smul_mk,smul_eq_mul,Real.norm_eq_abs,abs_of_pos hc] using
    norm_smul c ((dx u (c*t,0),dy u (c*t,0)),(dx v (c*t,0),dy v (c*t,0)))

/-- If `c > 0` and `c τ = T`, then `t ↦ c t` tends to `T` from the left as `t` tends to `τ` from
the left. -/
lemma left (hc : 0 < c) (e : c*τ = T) :
    Tendsto (fun t => c*t) (𝓝[<] τ) (𝓝[<] T) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun x => x) (𝓝[<] τ) (𝓝 τ) := nhdsWithin_le_nhds
    simpa only [e] using h.const_mul c
  filter_upwards [self_mem_nhdsWithin] with t h
  exact (mul_lt_mul_of_pos_left (show t < τ from h) hc).trans_eq e

/-- Transport of the blowup limits to the prescribed time. Let `c > 0`, `d ≠ 0`, `c τ = T`,
`a > 0`, `τ > 0`, and let `u`, `v`, `θ` be `C^∞` on the strip `-a < t < T`. Suppose that as
`t ↑ T` the three quantities `-∂ᵧθ(t,0)`, `(T-t)² (-∂ᵧθ(t,0))` and `gradientNorm u v t` tend to
`+∞`. Then for the rescaled fields `Θ = (c²/d) θ(ct,dx)` and `(c/d) (u, v)(ct,dx)`, as `t ↑ τ`
the quantities `-∂ᵧΘ(t,0)`, `(τ-t)² (-∂ᵧΘ(t,0))` and the velocity gradient norm at the origin tend
to `+∞`. On `(0, τ)` these equal `c² (-∂ᵧθ(ct,0))`, `(T-ct)² (-∂ᵧθ(ct,0))` and
`c · gradientNorm u v (ct)`. -/
lemma rescaled_limits (hc : 0 < c) (hd : d ≠ 0) (e : c*τ = T)
    (hu : ContDiffOn ℝ ∞ u (strip a T)) (hv : ContDiffOn ℝ ∞ v (strip a T))
    (hθ : ContDiffOn ℝ ∞ θ (strip a T)) (ha : 0 < a) (ht : 0 < τ)
    (h₁ : Tendsto (fun t => -dy θ (t,0)) (𝓝[<] T) atTop)
    (h₂ : Tendsto (fun t => (T-t)^2 * (-dy θ (t,0))) (𝓝[<] T) atTop)
    (h₃ : Tendsto (gradientNorm u v) (𝓝[<] T) atTop) :
    Tendsto (fun t => -dy (scale c d (c^2/d) θ) (t,0)) (𝓝[<] τ) atTop ∧
    Tendsto (fun t => (τ-t)^2 * (-dy (scale c d (c^2/d) θ) (t,0))) (𝓝[<] τ) atTop ∧
    Tendsto (gradientNorm (scale c d (c/d) u) (scale c d (c/d) v)) (𝓝[<] τ) atTop := by
  have good (t : ℝ) (i : t ∈ Ioo 0 τ) : zoom c d (t,0) ∈ strip a T :=
    zoom_strip hc e ⟨(neg_neg_of_pos (div_pos ha hc)).trans i.1,i.2⟩
  have temp (t : ℝ) (i : t ∈ Ioo 0 τ) :
      -dy (scale c d (c^2/d) θ) (t,0) = c^2 * (-dy θ (c*t,0)) := by
    rw [second _ (der hθ (good t i)),zoom_apply,smul_zero]
    field_simp
  have h := left hc e
  refine ⟨?_,?_,?_⟩
  · apply ((h₁.comp h).const_mul_atTop (sq_pos_of_pos hc)).congr'
    filter_upwards [Ioo_mem_nhdsLT ht] with t i
    exact (temp t i).symm
  · apply (h₂.comp h).congr'
    filter_upwards [Ioo_mem_nhdsLT ht] with t i
    simp only [Function.comp_apply,temp t i,←e]
    ring
  apply ((h₃.comp h).const_mul_atTop hc).congr'
  filter_upwards [Ioo_mem_nhdsLT ht] with t i
  exact (grad hc hd (der hu (good t i)) (der hv (good t i))).symm

end Dilation

end
end BoussinesqWholePlane.Cauchy
