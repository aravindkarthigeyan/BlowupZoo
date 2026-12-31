/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Chart

/-! # A compact shear from two charts with the same determinant

Use coordinates along the normal and tangent to the temperature layers.
Here g already includes the slow rescaling, and ε is the reciprocal length.

A `Seed` packages a compactly supported profile `f` (with primitive `F`), a cutoff `g` that
equals `1` on `ε|w| ≤ 1/2` and `0` on `ε|w| ≥ 1`, and constants `ε`, `K` with `ε K³ ≤ 1/2`.
For an amplitude `b` with `|b| ≤ K` the module builds the map `X b : (s, y) ↦ (S, W)` of the
plane determined by the two scalar equations

* `W - b f(s) g(W) = y` (the chart `chart g (b f(s))`, inverted by `root`), and
* `S = s - b F(s) g'(W)` (the chart `chart F (b g'(W))` evaluated at `s`).

Both charts have the same derivative `D = 1 - b f(s) g'(W)`, which is at least `1/2`. For
`|b| ≤ K` the map `X b` is a bijection of the plane, is the identity outside the box
`|s| < 1`, `ε|y| < 1`, and is the plain shear `(s, y) ↦ (s, y + b f(s))` wherever the cutoff
equals `1` at the sheared point. Its partial derivatives and the identity `det DX = 1` are
computed in `Proof/Jacobian.lean`.

This module is supplementary: it is one of the modules reachable only through
`Proof/Overview.lean` (earlier or independent studies of the localization) and is not in the
dependency closure of the main theorem `finite_time_blowup` (see the library README).

## Main definitions

* `Seed`: the data `(ε, K, F, f, g)` with derivatives, bounds and support conditions.
* `Seed.W`, `Seed.S`: the two components of the compact shear.
* `Seed.D`: the common derivative `1 - b f(s) g'(W)` of the two charts.
* `Seed.X`: the map `(s, y) ↦ (S, W)` of `ℝ × ℝ`.

## Main results

* `Seed.D_lb`: `1/2 ≤ D` when `|b| ≤ K`.
* `Seed.bijective`: `X b` is a bijection of `ℝ × ℝ` when `|b| ≤ K`.
* `Seed.outside`: `X b` fixes every point with `1 ≤ |s|` or `1 ≤ ε|y|`.
* `Seed.on_core`: `X b (s, y) = (s, y + b f(s))` when `ε|y + b f(s)| ≤ 1/2`.
-/
namespace BoussinesqWholePlane

noncomputable section

/-- The data of a compactly supported shear of the plane, in coordinates `(s, y)`: a profile
`f` of the first coordinate with primitive `F` and derivative `df`, both `F` and `f` vanishing
for `|s| ≥ 1`, and a cutoff `g` of the second coordinate with derivatives `dg`, `ddg`, `dddg`,
equal to `1` for `ε|w| ≤ 1/2` and to `0` for `ε|w| ≥ 1`. Every function is bounded in terms
of one constant `K ≥ 1` (the derivatives of the cutoff by `ε K`), and the reciprocal length
`ε > 0` satisfies the smallness condition `ε K³ ≤ 1/2`, which makes the two scalar charts
defining `Seed.X` invertible for every amplitude `|b| ≤ K`. All derivatives are given as
explicit functions with `HasDerivAt` certificates, at every real point. -/
structure Seed where
  /-- The reciprocal length of the cutoff: `g` is constant where `ε|w| ≤ 1/2` or `ε|w| ≥ 1`. -/
  ε : ℝ
  /-- The common bound for `F`, `f`, `df`, `g` and, after multiplication by `ε`, for `dg`,
  `ddg`, `dddg`; it is also the bound imposed on the amplitude `b` in the results below. -/
  K : ℝ
  /-- The reciprocal length is positive. -/
  eps : 0 < ε
  /-- The bound `K` is at least `1`. -/
  cap : 1 ≤ K
  /-- The smallness condition `ε K³ ≤ 1/2` linking the length of the cutoff to the bounds. -/
  small : ε * K ^ 3 ≤ 1/2
  /-- The primitive of the profile `f`. -/
  F : ℝ → ℝ
  /-- The profile of the shear, a function of the first coordinate `s`. -/
  f : ℝ → ℝ
  /-- The derivative of the profile `f`. -/
  df : ℝ → ℝ
  /-- The cutoff, a function of the second coordinate. -/
  g : ℝ → ℝ
  /-- The first derivative of the cutoff `g`. -/
  dg : ℝ → ℝ
  /-- The second derivative of the cutoff `g`. -/
  ddg : ℝ → ℝ
  /-- The third derivative of the cutoff `g`. -/
  dddg : ℝ → ℝ
  /-- `F` is differentiable at every `s` with derivative `f s`. -/
  prim : ∀ s, HasDerivAt F (f s) s
  /-- `f` is differentiable everywhere with derivative `df`, and `|f| ≤ K`, `|df| ≤ K`. -/
  prof : ChartData f df K K
  /-- `g` is differentiable everywhere with derivative `dg`, and `|g| ≤ K`, `|dg| ≤ ε K`. -/
  cut : ChartData g dg (ε*K) K
  /-- `dg` is differentiable at every `w` with derivative `ddg w`. -/
  cut2 : ∀ w, HasDerivAt dg (ddg w) w
  /-- `ddg` is differentiable at every `w` with derivative `dddg w`. -/
  cut3 : ∀ w, HasDerivAt ddg (dddg w) w
  /-- The primitive is bounded: `|F s| ≤ K` for every `s`. -/
  prim_b : ∀ s, |F s| ≤ K
  /-- The second derivative of the cutoff is bounded: `|ddg w| ≤ ε K` for every `w`. -/
  cut2_b : ∀ w, |ddg w| ≤ ε*K
  /-- The third derivative of the cutoff is bounded: `|dddg w| ≤ ε K` for every `w`. -/
  cut3_b : ∀ w, |dddg w| ≤ ε*K
  /-- The profile and its primitive vanish outside the unit interval: `F s = f s = 0` for
  `|s| ≥ 1`. -/
  prof_out : ∀ s, 1 ≤ |s| → F s = 0 ∧ f s = 0
  /-- The cutoff and its first three derivatives vanish where `ε|w| ≥ 1`. -/
  cut_out : ∀ w, 1 ≤ ε*|w| → g w = 0 ∧ dg w = 0 ∧ ddg w = 0 ∧ dddg w = 0
  /-- The cutoff equals `1`, and its first three derivatives vanish, where `ε|w| ≤ 1/2`. -/
  cut_in : ∀ w, ε*|w| ≤ 1/2 → g w = 1 ∧ dg w = 0 ∧ ddg w = 0 ∧ dddg w = 0

namespace Seed
variable (p : Seed)

/-- The bound `K` of a seed is positive (since `1 ≤ K`). -/
theorem kp : 0 < p.K := zero_lt_one.trans_le p.cap

/-- The reciprocal length of a seed satisfies `ε ≤ 1`; this follows from `ε K³ ≤ 1/2` and
`1 ≤ K`. -/
theorem ep1 : p.ε ≤ 1 := by
  have h : (1:ℝ) ≤ p.K^3 := one_le_pow₀ p.cap
  nlinarith [p.eps, p.small]

/-- The second component of the compact shear with amplitude `b` at the point `(s, y)`: the
value at `y` of `root g (b f(s))`, the inverse function (`Function.invFun`) of the chart
`w ↦ w - b f(s) g(w)`. When `|b| ≤ K` this chart is a bijection (`Seed.root_ok`) and `W` is
the unique solution of `W - b f(s) g(W) = y` (`Seed.eqW`). -/
def W (b s y : ℝ) := root p.g (b * p.f s) y
/-- The first component of the compact shear with amplitude `b` at the point `(s, y)`:
`S = s - b F(s) g'(W)`, where `W = W b s y` is the second component and `g'` is `dg`. -/
def S (b s y : ℝ) := s - b * p.F s * p.dg (p.W b s y)
/-- The quantity `D = 1 - b f(s) g'(W)` with `W = W b s y`. It is the derivative of the chart
`w ↦ w - b f(s) g(w)` at `w = W` and also the derivative of the chart `σ ↦ σ - b F(σ) g'(W)`
at `σ = s` (with `W` held fixed). It is the denominator in the derivative of `W` computed in
`Seed.derivW` (`Proof/Jacobian.lean`). -/
def D (b s y : ℝ) := 1 - b * p.f s * p.dg (p.W b s y)
/-- The compact shear with amplitude `b`, as a map of `ℝ × ℝ`: it sends `z = (s, y)` to
`(S b s y, W b s y)`. -/
def X (b : ℝ) (z : ℝ × ℝ) := (p.S b z.1 z.2,p.W b z.1 z.2)

/-- If `|b| ≤ K` then `|b f(s)| · (ε K) ≤ 1/2` for every `s`: the coefficient `b f(s)` of the
chart of the cutoff times the bound `ε K` for `|g'|` is at most `1/2`, by `|f| ≤ K` and
`ε K³ ≤ 1/2`. -/
theorem small_b {b : ℝ} (hb : |b| ≤ p.K) (s : ℝ) :
    |b * p.f s| * (p.ε * p.K) ≤ 1/2 := by
  rw [abs_mul]
  have h := p.kp
  have e := p.eps
  calc
    _ ≤ p.K * p.K * (p.ε * p.K) := by gcongr; exact p.prof.bound _
    _ = p.ε * p.K ^ 3 := by ring
    _ ≤ _ := p.small

/-- If `|b| ≤ K` then for every `s` the chart `w ↦ w - b f(s) g(w)` is a bijection of `ℝ`. -/
theorem root_ok {b : ℝ} (hb : |b| ≤ p.K) (s : ℝ) :
    Function.Bijective (chart p.g (b*p.f s)) :=
  p.cut.bij ((p.small_b hb s).trans_lt (by norm_num))

/-- If `|b| ≤ K` then for every `w` the chart `s ↦ s - b g'(w) F(s)` is a bijection of `ℝ`;
here `F` is bounded by `K` and `K`-Lipschitz, and `|b g'(w)| · K ≤ ε K³ ≤ 1/2 < 1`. -/
theorem second_ok {b : ℝ} (hb : |b| ≤ p.K) (w : ℝ) :
    Function.Bijective (chart p.F (b*p.dg w)) := by
  have k := p.kp
  have e := p.eps
  apply chart_bij (continuous_iff_continuousAt.mpr fun s => (p.prim s).continuousAt)
    p.prim_b (lip p.prim p.prof.bound)
  rw [abs_mul]
  calc
    _ ≤ p.K * (p.ε * p.K) * p.K := by gcongr; exact p.cut.slope _
    _ = p.ε * p.K ^ 3 := by ring
    _ < _ := p.small.trans_lt (by norm_num)

/-- If `|b| ≤ K` then `D b s y = 1 - b f(s) g'(W b s y) ≥ 1/2` for all `s`, `y`. In particular
`D` does not vanish, which `Seed.area` (`Proof/Jacobian.lean`) uses to divide by it. -/
theorem D_lb {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) : 1/2 ≤ p.D b s y := by
  have t : |b * p.f s * p.dg (p.W b s y)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (p.cut.slope _) (abs_nonneg _)).trans (p.small_b hb s)
  unfold D
  linarith [le_abs_self (b * p.f s * p.dg (p.W b s y))]

/-- If `|b| ≤ K` then `W = W b s y` solves the defining equation `W = y + b f(s) g(W)`. -/
theorem eqW {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    p.W b s y = y + b * p.f s * p.g (p.W b s y) :=
  sub_eq_iff_eq_add.mp (root_eq (p.root_ok hb s) y)

/-- For all real `b`, `s`, `y`, the first component is a chart value:
`S b s y = chart F (b g'(W)) s = s - b g'(W) F(s)` with `W = W b s y`. -/
theorem eqChart (b s y : ℝ) : p.S b s y = chart p.F (b * p.dg (p.W b s y)) s := by
  unfold S chart
  ring

/-- If `|b| ≤ K` then the compact shear `X b` is a bijection of `ℝ × ℝ`. Given a target
`(a, w)`, the first coordinate `s` is recovered from `s - b g'(w) F(s) = a` (`Seed.second_ok`)
and then `y = w - b f(s) g(w)`. -/
theorem bijective {b : ℝ} (hb : |b| ≤ p.K) : Function.Bijective (p.X b) := by
  constructor
  · rintro ⟨s,y⟩ ⟨u,v⟩ he
    obtain ⟨h,k⟩ := Prod.mk.inj he
    change p.W b s y = p.W b u v at k
    change p.S b s y = p.S b u v at h
    rw [p.eqChart,p.eqChart,k] at h
    have e : s = u := (p.second_ok hb _).1 h
    subst u
    have t := p.eqW hb s y
    rw [k] at t
    have r := p.eqW hb s v
    exact Prod.ext rfl (by dsimp; linarith)
  · rintro ⟨a,w⟩
    obtain ⟨s,h⟩ := (p.second_ok hb w).2 a
    let y := chart p.g (b*p.f s) w
    have e : p.W b s y = w := root_unique (p.root_ok hb s) y w rfl
    exact ⟨(s,y),Prod.ext (by change p.S b s y = a; rw [p.eqChart,e,h]) e⟩

/-- If `|b| ≤ K` then `X b` fixes every point `(s, y)` with `1 ≤ |s|` or `1 ≤ ε|y|`: the
shear is the identity outside the box `|s| < 1`, `ε|y| < 1`, because `F` and `f` vanish in the
first case and `g` and `g'` vanish at `y` in the second. -/
theorem outside {b : ℝ} (hb : |b| ≤ p.K) {s y : ℝ} (h : 1 ≤ |s| ∨ 1 ≤ p.ε * |y|) :
    p.X b (s,y) = (s,y) := by
  have e : p.W b s y = y := by
    apply root_unique (p.root_ok hb s) y y
    rcases h with h|h
    · simp [chart,(p.prof_out _ h).2]
    · simp [chart,(p.cut_out _ h).1]
  rcases h with h|h
  · simp [X,S,e,(p.prof_out _ h).1]
  · simp [X,S,e,(p.cut_out _ h).2.1]

/-- If `|b| ≤ K` and `ε|y + b f(s)| ≤ 1/2` then `X b (s, y) = (s, y + b f(s))`: where the
cutoff equals `1` at the sheared point, the map is the plain shear by `b f(s)` in the second
coordinate. -/
theorem on_core {b : ℝ} (hb : |b| ≤ p.K) {s y : ℝ}
    (h : p.ε * |y + b*p.f s| ≤ 1/2) :
    p.X b (s,y) = (s,y+b*p.f s) := by
  obtain ⟨hg,hd,_⟩ := p.cut_in _ h
  have e : p.W b s y = y+b*p.f s := by
    apply root_unique (p.root_ok hb s) y (y+b*p.f s)
    simp [chart,hg]
  simp [X,S,e,hd]

end Seed
end
end BoussinesqWholePlane
