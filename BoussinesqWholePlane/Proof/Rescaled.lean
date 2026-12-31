/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Dilation

/-!
# Prescribing the singular time and reducing amplitude and support

The Boussinesq system is invariant under the two-parameter dilation
`u ↦ (c/d) u(ct, dx)`, `v ↦ (c/d) v(ct, dx)`, `θ ↦ (c²/d) θ(ct, dx)`, `p ↦ (c/d)² p(ct, dx)`
(`Dilation.scale` from `BoussinesqWholePlane.Proof.Dilation`). Applying it to the solution of
`finite_time_blowup`, whose singular time is some `T > 0`, with `c = T/τ` moves the singular time
to an arbitrary prescribed `τ > 0`, and taking the spatial factor `d` large makes the
amplitudes, the squared `L²` norms and the support of the buoyancy as small as desired. Fields
are functions of `(t, (x, y))`, time first, and the plane `ℝ × ℝ` carries the sup norm.

This formalizes the corollary of the companion subsection "A prescribed time and small
amplitudes"; the scaling computations it uses (`equations`, `small`, `rescaled_limits`) are in
`BoussinesqWholePlane.Proof.Dilation`.

## Main results

* `BoussinesqWholePlane.Cauchy.Dilation.at_center`: if a field agrees just before time `τ` with a
  field that is `C¹` at `(τ, 0)`, its first derivatives at the points `(t, 0)` over the spatial
  origin converge as `t ↑ τ`.
* `BoussinesqWholePlane.Cauchy.Dilation.no_heat`,
  `BoussinesqWholePlane.Cauchy.Dilation.no_velocity`: divergence of `-∂ᵧθ(t,0)`, respectively of
  the velocity gradient at the origin, excludes a `C¹` continuation at `(τ, 0)`.
* `BoussinesqWholePlane.prescribed_blowup`: finite-time blowup at any prescribed time `τ > 0`
  with all smallness quantities below any prescribed `ε > 0`.
-/

namespace BoussinesqWholePlane.Cauchy
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Dilation

variable {a T τ c d b ε t : ℝ} {f g u v θ p : Field} {z : ℝ × Plane}

/-- A `C¹` continuation forces finite one-sided limits of the first derivatives on the time
axis over the spatial origin. Let `0 < τ`, and let `g` agree with `f` at every point of some
neighbourhood of `(τ, 0)` whose time coordinate lies in `(0, τ)`. If `g` is `C¹` at `(τ, 0)`,
then for every space-time direction `w` the derivative `Df(t,0) w` tends to `Dg(τ,0) w` as
`t → τ` from below. -/
lemma at_center (h : 0 < τ)
    (e : ∀ᶠ z in 𝓝 (τ,(0:Plane)), z.1 ∈ Ioo 0 τ → g z = f z)
    (k : ContDiffAt ℝ 1 g (τ,0)) (w : ℝ × Plane) :
    Tendsto (fun t => fderiv ℝ f (t,0) w) (𝓝[<] τ) (𝓝 (fderiv ℝ g (τ,0) w)) := by
  have path : Tendsto (fun t => (t,(0:Plane))) (𝓝[<] τ) (𝓝 (τ,0)) :=
    (show Tendsto (fun x => x) (𝓝[<] τ) (𝓝 τ) from nhdsWithin_le_nhds).prodMk_nhds
      tendsto_const_nhds
  have c := k.continuousAt_fderiv (by norm_num)
  have d := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp (c.tendsto.comp path)
  apply d.congr'
  filter_upwards [path.eventually e.eventually_nhds,Ioo_mem_nhdsLT h] with t r i
  have m : g =ᶠ[𝓝 (t,(0:Plane))] f := by
    have v : ∀ᶠ z in 𝓝 (t,(0:Plane)), z.1 ∈ Ioo 0 τ :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem i)
    filter_upwards [r,v] with z a b
    exact a b
  change fderiv ℝ g (t,0) w = _
  rw [m.fderiv_eq (𝕜:=ℝ)]

/-- Blowup of the buoyancy gradient excludes a `C¹` continuation: if `0 < τ` and
`-∂ᵧθ(t,0) → +∞` as `t → τ` from below, then `Nonextension τ θ` holds, i.e. no field that
agrees with `θ` at the points near `(τ, 0)` with time in `(0, τ)` is `C¹` at `(τ, 0)`. -/
lemma no_heat (h : 0 < τ)
    (r : Tendsto (fun t => -dy θ (t,0)) (𝓝[<] τ) atTop) : Nonextension τ θ := by
  intro g e s
  exact not_tendsto_nhds_of_tendsto_atTop r (-dy g (τ,0)) (at_center h e s (0,0,1)).neg

/-- Blowup of the velocity gradient excludes a `C¹` continuation of the velocity: if `0 < τ`
and `gradientNorm u v t`, the sup norm of the four first spatial derivatives of `u` and `v` at
`(t, 0)`, tends to `+∞` as `t → τ` from below, then no pair of fields `(U, V)` that agrees with
`(u, v)` at the points near `(τ, 0)` with time in `(0, τ)` has both components `C¹` at
`(τ, 0)`. -/
lemma no_velocity (h : 0 < τ) (r : Tendsto (gradientNorm u v) (𝓝[<] τ) atTop)
    (U V : Field)
    (e : ∀ᶠ z in 𝓝 (τ,(0:Plane)), z.1 ∈ Ioo 0 τ → U z = u z ∧ V z = v z) :
    ¬(ContDiffAt ℝ 1 U (τ,0) ∧ ContDiffAt ℝ 1 V (τ,0)) := by
  rintro ⟨i,j⟩
  have a := at_center (f:=u) h (e.mono (fun _ k q => (k q).1)) i
  have b := at_center (f:=v) h (e.mono (fun _ k q => (k q).2)) j
  apply not_tendsto_nhds_of_tendsto_atTop r (gradientNorm U V τ)
  exact (((a (0,1,0)).prodMk_nhds (a (0,0,1))).prodMk_nhds
    ((b (0,1,0)).prodMk_nhds (b (0,0,1)))).norm

end Dilation

end
end BoussinesqWholePlane.Cauchy

namespace BoussinesqWholePlane
open MeasureTheory Set Filter Topology
open scoped ContDiff
open BoussinesqWholePlane.Cauchy Cauchy.Dilation

/-- Finite-time blowup at a prescribed time with arbitrarily small data. For every `τ > 0` and
`ε > 0` there are `a > 0` and fields `u, v, θ, p` (velocity, buoyancy, pressure, as functions of
`(t, (x, y))`) such that:
* `u, v, θ, p` are `C^∞` on the open slab `(-a, τ) × ℝ²` and satisfy the unforced inviscid
  Boussinesq system `Solves` at every point of it;
* for every `t ∈ [0, τ)`: `u(t,0) = v(t,0) = 0`; `θ(t,x) = 0` whenever `‖x‖ ≥ ε` (sup norm, so
  `θ(t,·)` is supported in the square of half-side `ε`); and each `f ∈ {u, v, θ}` has
  `f(t,·)²` integrable with `∫ f(t,·)² < ε`, satisfies `|f(t,x)| < ε` for all `x`, and has
  square-integrable spatial derivatives of every order;
* `-∂ᵧθ(t,0) → +∞`, `(τ-t)² (-∂ᵧθ(t,0)) → +∞` and `gradientNorm u v t → +∞` as `t → τ` from
  below;
* no field agreeing with `θ` at the points near `(τ, 0)` with time in `(0, τ)` is `C¹` at
  `(τ, 0)`, and no pair agreeing there with `(u, v)` has both components `C¹` at `(τ, 0)`.

The solution is the dilation `(c/d) u(ct, dx)`, `(c/d) v(ct, dx)`, `(c²/d) θ(ct, dx)`,
`(c/d)² p(ct, dx)` of the solution of `finite_time_blowup` with singular time `T`, where
`c = T/τ` and `d` is large. -/
theorem prescribed_blowup :
    ∀ (τ ε : ℝ), 0 < τ → 0 < ε →
    ∃ (a : ℝ) (u v θ p : Cauchy.Field), 0 < a ∧
      (∀ f ∈ ({u,v,θ,p} : Set Cauchy.Field),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < τ}) ∧
      (∀ t ∈ Ioo (-a) τ, ∀ x : Cauchy.Plane, Solves u v θ p (t,x)) ∧
      (∀ t ∈ Ico 0 τ,
        u (t,0) = 0 ∧ v (t,0) = 0 ∧
        (∀ x : Cauchy.Plane, ε ≤ ‖x‖ → θ (t,x) = 0) ∧
        ∀ f ∈ ({u,v,θ} : Set Cauchy.Field),
          Integrable (fun x : Cauchy.Plane => f (t,x)^2) volume ∧
          (∫ x : Cauchy.Plane, f (t,x)^2) < ε ∧
          (∀ x : Cauchy.Plane, |f (t,x)| < ε) ∧
          ∀ n : ℕ, Integrable (fun x : Cauchy.Plane =>
            ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖^2) volume) ∧
      Tendsto (fun t => -dy θ (t,0)) (𝓝[<] τ) atTop ∧
      Tendsto (fun t => (τ-t)^2 * (-dy θ (t,0))) (𝓝[<] τ) atTop ∧
      Tendsto (gradientNorm u v) (𝓝[<] τ) atTop ∧
      (∀ g : Cauchy.Field, (∀ᶠ z in 𝓝 (τ,(0:Cauchy.Plane)), z.1 ∈ Ioo 0 τ → g z = θ z) →
        ¬ContDiffAt ℝ 1 g (τ,0)) ∧
      ∀ U V : Cauchy.Field,
        (∀ᶠ z in 𝓝 (τ,(0:Cauchy.Plane)), z.1 ∈ Ioo 0 τ → U z = u z ∧ V z = v z) →
          ¬(ContDiffAt ℝ 1 U (τ,0) ∧ ContDiffAt ℝ 1 V (τ,0)) := by
  intro τ ε ht he
  obtain ⟨a,T,R,u,v,θ,p,r,l,ha,hT,_,reg,eqn,bdd,keep,sing,br,_,_⟩ := finite_time_blowup
  let c := T/τ
  have hc : 0 < c := div_pos hT ht
  have hτ : c*τ = T := div_mul_cancel₀ _ ht.ne'
  have su := reg u (by simp)
  have sv := reg v (by simp)
  have sθ := reg θ (by simp)
  have sp := reg p (by simp)
  have i := small c c he ha su (bdd u (by simp)) (br.1 u (by simp))
  have j := small c c he ha sv (bdd v (by simp)) (br.1 v (by simp))
  have k := small c (c^2) he ha sθ (bdd θ (by simp)) (br.1 θ (by simp))
  obtain ⟨d,hd,hdR,hu,hv,hθ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop (R/ε)).and (i.and (j.and k)))).exists
  have lm := rescaled_limits hc hd.ne' hτ su sv sθ ha ht sing.1 sing.2.1 sing.2.2.1
  refine ⟨a/c,scale c d (c/d) u,scale c d (c/d) v,scale c d (c^2/d) θ,
    scale c d ((c/d)^2) p,div_pos ha hc,?_,?_,?_,lm.1,lm.2.1,lm.2.2,
    no_heat ht lm.1,no_velocity ht lm.2.2⟩
  · intro f h
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Dilation.smooth _ _ hc hτ su
    · exact Dilation.smooth _ _ hc hτ sv
    · exact Dilation.smooth _ _ hc hτ sθ
    exact Dilation.smooth _ _ hc hτ sp
  · intro t h x
    have z : zoom c d (t,x) ∈ strip a T := zoom_strip hc hτ h
    exact equations hd.ne' (der su z) (der sv z) (der sθ z) (der sp z)
      (eqn (c*t) z (d • x))
  intro t h
  have q : c*t ∈ Ico 0 T :=
    ⟨mul_nonneg hc.le h.1,(mul_lt_mul_of_pos_left h.2 hc).trans_eq hτ⟩
  obtain ⟨_,support,y,w,_⟩ := keep _ q
  refine ⟨?_,?_,?_,?_⟩
  · rw [sliced,smul_zero,y,mul_zero]
  · rw [sliced,smul_zero,w,mul_zero]
  · intro x j
    have bound : R < ‖d • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact ((div_lt_iff₀ he).mp hdR).trans_le (mul_le_mul_of_nonneg_left j hd.le)
    rw [sliced,support _ bound,mul_zero]
  intro f h
  simp only [mem_insert_iff,mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact hu t q
  · exact hv t q
  exact hθ t q

end BoussinesqWholePlane
