/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Jets
import BoussinesqWholePlane.Proof.Transport

/-!
# Passage of fixed-time square integrability to the limit by Fatou's lemma

For a sequence of smooth maps `u i` on an open subset `s` of space-time `ℝ × (ℝ × ℝ)` (points are
written `(t, x)` with time first) that converges pointwise on `s` to `f` and all of whose iterated
space-time derivatives are locally uniformly Cauchy on `s`, a bound, uniform in `i` from some
index on, on the spatial `L²` norm at a fixed time `t` of the `k`-th space-time derivative of
`u i` implies that the `k`-th space-time derivative of `f` is square integrable over the plane at
time `t`, provided the whole time slice `{t} × ℝ²` lies in `s`. The proof is Fatou's lemma applied
to the pointwise convergent squared norms; no rate or bound for the limit is produced, only
finiteness. In `Proof/System.lean` the result is applied to the limit of a sequence satisfying
`CompactControl` (`CompactControl.energy`).

Throughout, "derivative" means the full Fréchet derivative `fderiv ℝ` in all three space-time
variables, with values in continuous linear maps under the operator norm, and the integrals are
over `x : ℝ × ℝ` with Lebesgue measure.

## Main definitions

* `SpaceTime`: the space-time `ℝ × (ℝ × ℝ)`.
* `squareEnergy t f`: the extended-real integral `∫ ‖f (t, x)‖² dx` over the plane.
* `uniformAt t u k`: the `k`-th derivatives of the `u i` have `squareEnergy` at time `t` bounded
  by one finite constant for all large `i`.
* `finiteAt t f k`: the squared norm of the `k`-th derivative of `f` at time `t` is integrable
  over the plane.

## Main results

* `values_to_deriv`: pointwise convergence of the values upgrades to pointwise convergence of the
  derivatives.
* `energy_passage`: `uniformAt t u k` implies `finiteAt t f k` for the limit `f`.
-/
namespace BoussinesqWholePlane.Limit
open BoussinesqWholePlane.Slow Set Filter Topology ContDiff MeasureTheory
open scoped ENNReal
noncomputable section

/-- Space-time `ℝ × (ℝ × ℝ)`: a point is `(t, x)` with time `t : ℝ` first and position
`x : Pt = ℝ × ℝ` in the plane second; it carries the product (sup) norm. -/
abbrev SpaceTime := ℝ × Pt

/-- The squared spatial `L²` norm of `f` at the fixed time `t`: the lower Lebesgue integral
`∫⁻ ‖f (t, x)‖² dx` over the whole plane `x : ℝ × ℝ`, as an element of `[0, ∞]` (it may be `∞`,
and no measurability of `f` is assumed). -/
def squareEnergy {F : Type} [NormedAddCommGroup F] (t : ℝ) (f : SpaceTime → F) :=
  ∫⁻ x : Pt, ‖‖f (t,x)‖^2‖ₑ

/-- `uniformAt t u k` says that the `k`-th space-time derivatives of the sequence `u i` have
eventually uniformly bounded squared spatial `L²` norm at time `t`. It is defined by recursion:
`uniformAt t u 0` asserts that there is a finite constant `c` with `squareEnergy t (u i) ≤ c` for
all sufficiently large `i`, and `uniformAt t u (k + 1)` is
`uniformAt t (fun i => fderiv ℝ (u i)) k`, the derivatives being the full Fréchet derivatives in
`(t, x)` with values in `SpaceTime →L[ℝ] F` under the operator norm. The constant may depend on
`t` and `k`. -/
def uniformAt (t : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → SpaceTime → F) : ℕ → Prop
  | 0 => ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ᶠ i in atTop, squareEnergy t (u i) ≤ c
  | n+1 => uniformAt t (fun i => fderiv ℝ (u i)) n

/-- `finiteAt t f k` says that the `k`-th space-time derivative of `f` is square integrable over
the plane at time `t`. It is defined by recursion: `finiteAt t f 0` asserts that
`x ↦ ‖f (t, x)‖²` is Lebesgue integrable on `ℝ × ℝ`, and `finiteAt t f (k + 1)` is
`finiteAt t (fderiv ℝ f) k`, with the full Fréchet derivative in `(t, x)` valued in
`SpaceTime →L[ℝ] F` under the operator norm. -/
def finiteAt (t : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SpaceTime → F) : ℕ → Prop
  | 0 => Integrable (fun x : Pt => ‖f (t,x)‖^2)
  | n+1 => finiteAt t (fderiv ℝ f) n

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : Set SpaceTime} {u : ℕ → SpaceTime → F} {f : SpaceTime → F} {t : ℝ}

/-- Pointwise convergence of the derivatives. Let `s` be an open subset of space-time, `F` a
complete normed space, and `u i : SpaceTime → F` a sequence of maps that are smooth on `s`, all of
whose iterated derivatives are uniformly Cauchy on every compact subset of `s` (`jets s u n` for
all `n`; only `n = 1` is used), and that converge pointwise on `s` to `f`. Then at every point `x`
of `s` the Fréchet derivatives `fderiv ℝ (u i) x` converge to `fderiv ℝ f x`. This is the
inductive step of `energy_passage`. -/
theorem values_to_deriv (hs : IsOpen s) (h : ∀ i, ContDiffOn ℝ ∞ (u i) s)
    (j : ∀ n, jets s u n) (p : ∀ x ∈ s, Tendsto (fun i => u i x) atTop (𝓝 (f x))) :
    ∀ x ∈ s, Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ f x)) := by
  have c := local_limit hs (show localCauchy s (fun i => fderiv ℝ (u i)) from j 1)
  intro x hx
  have d := hasFDerivAt_of_tendstoLocallyUniformlyOn hs c
    (fun i y hy => (((h i).differentiableOn (by simp) y hy).differentiableAt
      (hs.mem_nhds hy)).hasFDerivAt) p hx
  rw [d.fderiv]
  exact c.tendsto_at hx

/-- Fatou passage of the fixed-time energy bounds to the limit. Let `s` be an open subset of
space-time containing the whole time slice `{t} × ℝ²`, `F` a complete normed space, and
`u i : SpaceTime → F` a sequence of maps that are smooth on `s`, all of whose iterated derivatives
are uniformly Cauchy on every compact subset of `s` (`jets s u n` for all `n`), and that converge
pointwise on `s` to `f`. If the `k`-th derivatives of the `u i` have squared spatial `L²` norm at
time `t` bounded by one finite constant for all large `i` (`uniformAt t u k`), then the squared
norm of the `k`-th derivative of `f` at time `t` is integrable over the plane (`finiteAt t f k`).
The proof reduces to `k = 0` by `values_to_deriv` and then applies Fatou's lemma to
`‖u i (t, x)‖²`. It is applied in `CompactControl.energy` (`Proof/System.lean`). -/
theorem energy_passage (hs : IsOpen s) (h : ∀ i, ContDiffOn ℝ ∞ (u i) s)
    (j : ∀ n, jets s u n) (p : ∀ x ∈ s, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (slice : ∀ x : Pt, (t,x) ∈ s) (k : ℕ) (b : uniformAt t u k) :
    finiteAt t f k := by
  induction k generalizing F with
  | succ k ih =>
    exact ih (F:=SpaceTime →L[ℝ] F) (u:=fun i => fderiv ℝ (u i))
      (fun i => (h i).fderiv_of_isOpen hs (by simp)) (fun n => j (n+1))
      (values_to_deriv hs h j p) b
  | zero =>
    have fcont : ContinuousOn f s := by
      have d := (smooth_limit hs h j).2.1
      exact (smooth_limit hs h j).1.continuousOn.congr
        (fun x hx => tendsto_nhds_unique (p x hx) (d.tendsto_at hx))
    have a : Continuous (fun x : Pt => (t,x)) := by fun_prop
    have z : Continuous (fun x : Pt => f (t,x)) := fcont.comp_continuous a slice
    change Integrable (fun x : Pt => ‖f (t,x)‖^2)
    refine ⟨(z.norm.pow 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    obtain ⟨c,hc,hb⟩ := (show ∃ c : ℝ≥0∞, c < ⊤ ∧
      ∀ᶠ i in atTop, squareEnergy t (u i) ≤ c from b)
    let g := fun i (x : Pt) => ‖‖u i (t,x)‖^2‖ₑ
    have q (x : Pt) : liminf (fun i => g i x) atTop = ‖‖f (t,x)‖^2‖ₑ :=
      (((p _ (slice x)).norm.pow 2).eNorm).liminf_eq
    have mg (i : ℕ) : Measurable (g i) :=
      ((((h i).continuousOn.comp_continuous a slice).norm.pow 2).eNorm).measurable
    simp_rw [← q]
    exact (lintegral_liminf_le mg).trans_lt
      ((liminf_le_of_frequently_le hb.frequently).trans_lt hc)

end
end BoussinesqWholePlane.Limit
