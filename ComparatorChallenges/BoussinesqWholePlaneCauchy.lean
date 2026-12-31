/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# Physical statement of finite-time blowup on the plane

This file states, using Mathlib alone, the theorem proved by the library: the proposition
`BoussinesqWholePlane.Cauchy.FiniteTimeBlowup`. It asserts that the unforced inviscid
two-dimensional Boussinesq system on the whole plane,

  `∂ₜu + u ∂ₓu + v ∂ᵧu + ∂ₓp = 0`, `∂ₜv + u ∂ₓv + v ∂ᵧv + ∂ᵧp = θ`,
  `∂ₜθ + u ∂ₓθ + v ∂ᵧθ = 0`, `∂ₓu + ∂ᵧv = 0`,

has a smooth, finite-energy solution on a time strip `(-a, T) × ℝ²` that becomes singular at
the origin as `t ↑ T` and cannot be continued, in two classes of classical solutions, past `T`.
This statement file repeats the definitions of `BoussinesqWholePlane/Proof/Problem.lean` and ends
with the theorem and a placeholder proof, as Comparator's format requires; the proof is
`BoussinesqWholePlane.finite_time_blowup` in `BoussinesqWholePlane/Proof/Solution.lean`.

Conventions. Space-time points are `(t, (x, y)) : ℝ × (ℝ × ℝ)`, and a field is a real function
of such a point. The velocity is `(u, v)`, `θ` is the buoyancy (it forces the vertical velocity
`v` with coefficient `+1`), and `p` is the pressure. The plane `ℝ × ℝ` carries Mathlib's
product (sup) norm `‖(x, y)‖ = max |x| |y|`. Partial derivatives are values of the Fréchet
derivative `fderiv`, hence are `0` where the field is not differentiable, and integrals are
Bochner integrals, hence are `0` when the integrand is not integrable; the statement supplies
the regularity and integrability that make these conventions harmless. The open strip
`(-a, T) × ℝ²` includes a neighborhood of the time-zero data. No bound is assumed on the
pressure of a competing classical solution. All integrals are with respect to two-dimensional
Lebesgue measure except for the time integral of vorticity at the origin.

## Main definitions

* `Solves`: the Boussinesq system at one space-time point.
* `SmoothL2`: uniform `L²` and sup bounds, and smoothness in time of all derivatives as
  `L²`-valued curves, on `(-a, T)`.
* `Preserved`: symmetry, compact support of `θ`, and the conserved quantities at one time.
* `Singular`: blowup of `-∂ᵧθ` and of the velocity gradient at the origin, with vorticity
  oscillating between `-∞` and `+∞`.
* `Breakdown`: divergence of the spatial Sobolev norms `Hᵐ`, `m ≥ 3`.
* `Nonextension`: `θ` has no `C¹` continuation to the point `(T, 0)`.
* `Regular`, `ClassicalH2`, `Maximal`: the two comparison classes, and uniqueness and
  maximality of the solution in them.
* `FiniteTimeBlowup`: the conjunction of all of the above for one solution.

The statement corresponds to the main theorem of the companion ("The singular solution" and
"Which solutions are compared?", pages 4-5); `spatialMass` and `Breakdown` correspond to
"Divergence of higher Sobolev norms" (page 84).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace BoussinesqWholePlane.Cauchy

/-- The plane `ℝ × ℝ` of spatial points `(x, y)`, with Mathlib's product structure: the norm is
the sup norm `max |x| |y|` and the measure `volume` is two-dimensional Lebesgue measure. -/
abbrev Plane := ℝ × ℝ
/-- A real-valued field on space-time, as a function of `(t, (x, y))` with the time coordinate
first. -/
abbrev Field := ℝ × Plane → ℝ

/-- Time derivative `∂ₜf` at the space-time point `z`: the Fréchet derivative of `f` at `z`
applied to the direction `(1, (0, 0))`. It is `0` if `f` is not differentiable at `z`. -/
noncomputable def dt (f : Field) (z : ℝ × Plane) := fderiv ℝ f z (1,0,0)
/-- Horizontal derivative `∂ₓf` at the space-time point `z`: the Fréchet derivative of `f` at
`z` applied to the direction `(0, (1, 0))`. It is `0` if `f` is not differentiable at `z`. -/
noncomputable def dx (f : Field) (z : ℝ × Plane) := fderiv ℝ f z (0,1,0)
/-- Vertical derivative `∂ᵧf` at the space-time point `z`: the Fréchet derivative of `f` at `z`
applied to the direction `(0, (0, 1))`. It is `0` if `f` is not differentiable at `z`. -/
noncomputable def dy (f : Field) (z : ℝ × Plane) := fderiv ℝ f z (0,0,1)

/-- Material time derivative in physical coordinates: `∂ₜf + u ∂ₓf + v ∂ᵧf` at the space-time
point `z`, for the velocity field `(u, v)`. -/
noncomputable def material (u v f : Field) (z : ℝ × Plane) :=
  dt f z + u z * dx f z + v z * dy f z

/-- The unforced inviscid Boussinesq system at the single space-time point `z`, for velocity
`(u, v)`, buoyancy `θ` and pressure `p`: the horizontal momentum equation
`Dₜu + ∂ₓp = 0`, the vertical momentum equation `Dₜv + ∂ᵧp = θ`, transport of the buoyancy
`Dₜθ = 0`, and incompressibility `∂ₓu + ∂ᵧv = 0`, where `Dₜ = ∂ₜ + u ∂ₓ + v ∂ᵧ` is
`material u v`. -/
def Solves (u v θ p : Field) (z : ℝ × Plane) : Prop :=
  material u v u z + dx p z = 0 ∧
  material u v v z + dy p z = θ z ∧
  material u v θ z = 0 ∧
  dx u z + dy v z = 0

/-- Kinetic energy `½ (∫ u(t,·)² + ∫ v(t,·)²)` of the velocity `(u, v)` at time `t`, the
integrals being over the plane (each is `0` by convention if its integrand is not
integrable). -/
noncomputable def kinetic (u v : Field) (t : ℝ) :=
  ((∫ x : Plane, (u (t,x))^2) + (∫ x : Plane, (v (t,x))^2))/2

/-- Total energy at time `t`: the kinetic energy minus the buoyancy moment,
`kinetic u v t - ∫ y θ(t,(x,y)) dx dy`, i.e. kinetic plus potential energy. -/
noncomputable def total (u v θ : Field) (t : ℝ) :=
  kinetic u v t - ∫ x : Plane, x.2 * θ (t,x)

/-- A classical, smooth L²-valued curve with the specified representative
at each regular time. The almost-everywhere qualification is only in space.

Precisely: for a family `u t : Plane → E` with values in a real normed space `E`, there is a
map `F` from `ℝ` to `L²(Plane; E)` that is `C^∞` on the set `J` of times (in the sense of
`ContDiffOn`) and such that, for every `t ∈ J`, `F t` equals `u t` almost everywhere on the
plane. -/
def Curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : Set ℝ)
    (u : ℝ → Plane → E) : Prop :=
  ∃ F : ℝ → Lp E 2 (volume : Measure Plane),
    ContDiffOn ℝ ∞ F J ∧ ∀ t ∈ J, ∀ᵐ x ∂volume, F t x = u t x

/-- Uniform bounds and smoothness in `L²` for the field `f` on the time interval `(-a, T)`.
It is the conjunction of three conditions.
* There is a constant `C` such that for every `t ∈ (-a, T)` the function `f(t,·)²` is integrable
  on the plane, `∫ f(t,·)² ≤ C`, and `|f(t,x)| ≤ C` for every `x`.
* `t ↦ f(t,·)` is a smooth `L²`-valued curve on `(-a, T)` in the sense of `Curve`.
* For every `n`, both the restriction to time `t` of the `n`-th space-time derivative tensor of
  `f` and the `n`-th spatial derivative tensor of `f(t,·)` are smooth `L²`-valued curves on
  `(-a, T)` in the sense of `Curve` (with values in continuous multilinear forms). -/
def SmoothL2 (a T : ℝ) (f : Field) : Prop :=
  (∃ C : ℝ, ∀ t ∈ Ioo (-a) T,
      Integrable (fun x : Plane => f (t,x)^2) volume ∧
      (∫ x : Plane, f (t,x)^2) ≤ C ∧ ∀ x : Plane, |f (t,x)| ≤ C) ∧
  Curve (Ioo (-a) T) (fun t x => f (t,x)) ∧
  ∀ n : ℕ,
    Curve (Ioo (-a) T) (fun t x => iteratedFDeriv ℝ n f (t,x)) ∧
    Curve (Ioo (-a) T) (fun t => iteratedFDeriv ℝ n (fun y => f (t,y)))

/-- The symmetry, support and conservation properties of `(u, v, θ)` at one time `t`, with
support radius `R`:
* each of `u(t,·)`, `v(t,·)`, `θ(t,·)` is odd under the point reflection `x ↦ -x`;
* `θ(t,x) = 0` whenever `‖x‖ > R` (sup norm, so `θ(t,·)` vanishes off the square
  `[-R, R]²`);
* the velocity vanishes at the origin, `u(t,0) = v(t,0) = 0`;
* `(x, y) ↦ y θ(t,(x,y))` is integrable, and the total energy `total u v θ` at time `t` equals
  its value at time `0`;
* for every continuous `φ : ℝ → ℝ` with `φ 0 = 0`, the function `φ ∘ θ(t,·)` is integrable and
  its integral equals that of `φ ∘ θ(0,·)` (conservation of the distribution of `θ`). -/
def Preserved (R : ℝ) (u v θ : Field) (t : ℝ) : Prop :=
  (∀ f ∈ ({u,v,θ} : Set Field), ∀ x : Plane, f (t,-x) = -f (t,x)) ∧
  (∀ x : Plane, R < ‖x‖ → θ (t,x) = 0) ∧
  u (t,0) = 0 ∧ v (t,0) = 0 ∧
  Integrable (fun x : Plane => x.2 * θ (t,x)) volume ∧
  total u v θ t = total u v θ 0 ∧
  (∀ φ : ℝ → ℝ, Continuous φ → φ 0 = 0 →
    Integrable (fun x : Plane => φ (θ (t,x))) volume ∧
    (∫ x : Plane, φ (θ (t,x))) = ∫ x : Plane, φ (θ (0,x)))

/-- Size of the velocity gradient at the spatial origin at time `t`: the norm of
`((∂ₓu, ∂ᵧu), (∂ₓv, ∂ᵧv))` evaluated at `(t, 0)`. The norm is the product (sup) norm, i.e. the
largest absolute value of the four entries. -/
noncomputable def gradientNorm (u v : Field) (t : ℝ) :=
  ‖((dx u (t,0),dy u (t,0)),(dx v (t,0),dy v (t,0)))‖

/-- Vorticity `∂ₓv - ∂ᵧu` of the velocity `(u, v)` at the spatial origin at time `t`. -/
noncomputable def vorticity (u v : Field) (t : ℝ) := dx v (t,0) - dy u (t,0)

/-- The singular behaviour at the spatial origin as `t ↑ T`, with witnessing time sequences
`r` and `l`. It is the conjunction of the following.
* `-∂ᵧθ(t,0) → +∞` and even `(T-t)² (-∂ᵧθ(t,0)) → +∞` as `t → T` from below.
* `gradientNorm u v t → +∞` as `t → T` from below.
* `r` is strictly increasing with values in `(0, T)` and `r n → T`, and the two sequences
  interlace: `r n < l n < r (n+1)` for all `n`.
* Along `r` the vorticity at the origin tends to `-∞`, while
  `(T - r n) * gradientNorm u v (r n) → 0`.
* Along `l` the vorticity at the origin tends to `+∞`, and so does
  `(T - l n) * vorticity u v (l n)`.
* The vorticity at the origin, as a function of time, is not Lebesgue integrable on
  `(0, T)`. -/
def Singular (T : ℝ) (u v θ : Field) (r l : ℕ → ℝ) : Prop :=
  Tendsto (fun t => -dy θ (t,0)) (𝓝[<] T) atTop ∧
  Tendsto (fun t => (T-t)^2 * (-dy θ (t,0))) (𝓝[<] T) atTop ∧
  Tendsto (gradientNorm u v) (𝓝[<] T) atTop ∧
  StrictMono r ∧ (∀ n, r n ∈ Ioo 0 T) ∧ Tendsto r atTop (𝓝 T) ∧
  (∀ n, r n < l n ∧ l n < r (n+1)) ∧
  Tendsto (fun n => vorticity u v (r n)) atTop atBot ∧
  Tendsto (fun n => (T-r n)*gradientNorm u v (r n)) atTop (𝓝 0) ∧
  Tendsto (fun n => vorticity u v (l n)) atTop atTop ∧
  Tendsto (fun n => (T-l n)*vorticity u v (l n)) atTop atTop ∧
  ¬IntegrableOn (vorticity u v) (Ioo 0 T) volume

/-- Sum of the squared spatial L² norms of the derivative tensors through
order m. This is the square of a norm equivalent to the usual Hᵐ norm, because the operator
norm of a tensor is equivalent to the norm of its entries.

Precisely: `∑_{n ≤ m} ∫ ‖Dⁿ f(t,·)(x)‖² dx`, where `Dⁿ` is the `n`-th iterated Fréchet
derivative in the spatial variable and `‖·‖` is the norm of continuous multilinear forms on
the plane with its sup norm. -/
noncomputable def spatialMass (m : ℕ) (f : Field) (t : ℝ) :=
  ∑ n ∈ Finset.range (m+1), ∫ x : Plane, ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖^2

/-- Divergence of the higher Sobolev norms as `t ↑ T`. First, for each of `u`, `v`, `θ`, every
`t ∈ [0, T)` and every order `n`, the squared norm of the `n`-th spatial derivative tensor is
integrable on the plane (so the quantities `spatialMass` are genuine integrals). Second, for
every `m ≥ 3`, as `t → T` from below: `spatialMass m θ t → +∞`,
`(T-t)⁴ * spatialMass m θ t → +∞`, and `spatialMass m u t + spatialMass m v t → +∞`. -/
def Breakdown (T : ℝ) (u v θ : Field) : Prop :=
  (∀ f ∈ ({u,v,θ} : Set Field), ∀ t ∈ Ico 0 T, ∀ n : ℕ,
    Integrable (fun x : Plane => ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖^2) volume) ∧
  ∀ m : ℕ, 3 ≤ m →
    Tendsto (spatialMass m θ) (𝓝[<] T) atTop ∧
    Tendsto (fun t => (T-t)^4 * spatialMass m θ t) (𝓝[<] T) atTop ∧
    Tendsto (fun t => spatialMass m u t + spatialMass m v t) (𝓝[<] T) atTop

/-- `θ` has no `C¹` continuation to the space-time point `(T, 0)`: if a field `g` satisfies
`g (t, x) = θ (t, x)` for all points `(t, x)` of some neighborhood of `(T, 0)` with
`0 < t < T`, then `g` is not `C¹` at `(T, 0)` in the sense of `ContDiffAt ℝ 1`. -/
def Nonextension (T : ℝ) (θ : Field) : Prop :=
  ∀ g : Field, (∀ᶠ z in 𝓝 (T,(0 : Plane)), z.1 ∈ Ioo 0 T → g z = θ z) →
    ¬ContDiffAt ℝ 1 g (T,0)

/-- Uniform `L²` bound for the field `f` on the closed time interval `[0, b]`, the integrability
requirement of the first comparison class `Regular`: there is a constant `R` such that for
every `t ∈ [0, b]` the function `f(t,·)²` is integrable on the plane with `∫ f(t,·)² ≤ R`. -/
def BoundedL2 (b : ℝ) (f : Field) : Prop :=
  ∃ R : ℝ, ∀ t ∈ Icc 0 b,
    Integrable (fun x : Plane => f (t,x)^2) volume ∧
    (∫ x : Plane, f (t,x)^2) ≤ R

/-- The first comparison class: `(u, v, θ, p)` is a regular classical solution on the closed
time interval `[0, b]`. It is the conjunction of the following.
* `u`, `v`, `θ`, `p` are `C¹` at every space-time point whose time lies in `[0, b]`.
* Each of `u`, `v`, `θ` and each of its first spatial derivatives `∂ₓ`, `∂ᵧ` is bounded in `L²`
  of the plane uniformly for `t ∈ [0, b]` (`BoundedL2`).
* `u` and `v` are bounded on `[0, b] × ℝ²`.
* The Boussinesq system `Solves` holds at every point of `[0, b] × ℝ²`.

No integrability or bound is required of the pressure. -/
def Regular (b : ℝ) (u v θ p : Field) : Prop :=
  (∀ z : ℝ × Plane, z.1 ∈ Icc 0 b →
    ContDiffAt ℝ 1 u z ∧ ContDiffAt ℝ 1 v z ∧
    ContDiffAt ℝ 1 θ z ∧ ContDiffAt ℝ 1 p z) ∧
  (∀ f ∈ ({u,v,θ} : Set Field),
    BoundedL2 b f ∧ BoundedL2 b (dx f) ∧ BoundedL2 b (dy f)) ∧
  (∃ R : ℝ, ∀ z : ℝ × Plane, z.1 ∈ Icc 0 b → |u z| ≤ R ∧ |v z| ≤ R) ∧
  (∀ z : ℝ × Plane, z.1 ∈ Icc 0 b → Solves u v θ p z)

/-- The second class uses continuity in spatial H² up to each regular time.

Precisely, `(u, v, θ, p)` is a classical `H²` solution on `[0, T)` when:
* each of `u`, `v`, `θ` is `C²` at every space-time point whose time lies in `[0, T)`, and for
  each `n ≤ 2` there is a map from `ℝ` to `L²` of the plane, continuous on `[0, T)`, whose
  value at each `t ∈ [0, T)` equals almost everywhere the `n`-th spatial derivative tensor of
  the field at time `t`;
* `p` is `C¹` at every space-time point whose time lies in `[0, T)`;
* the Boussinesq system `Solves` holds at every point of `[0, T) × ℝ²`.

No integrability or bound is required of the pressure. -/
def ClassicalH2 (T : ℝ) (u v θ p : Field) : Prop :=
  (∀ f ∈ ({u,v,θ} : Set Field),
    (∀ z : ℝ × Plane, z.1 ∈ Ico 0 T → ContDiffAt ℝ 2 f z) ∧
    ∀ n : ℕ, n ≤ 2 →
      ∃ F : ℝ → Lp (Plane [×n]→L[ℝ] ℝ) 2 (volume : Measure Plane),
        ContinuousOn F (Ico 0 T) ∧
        ∀ t ∈ Ico 0 T, ∀ᵐ x ∂volume,
          F t x = iteratedFDeriv ℝ n (fun y => f (t,y)) x) ∧
  (∀ z : ℝ × Plane, z.1 ∈ Ico 0 T → ContDiffAt ℝ 1 p z) ∧
  (∀ z : ℝ × Plane, z.1 ∈ Ico 0 T → Solves u v θ p z)

/-- The two triples `(u, v, θ)` and `(U, V, Θ)` coincide at time `t`: velocity components and
buoyancy are equal at every point of the plane. The pressures are not compared. -/
def Agree (u v θ U V Θ : Field) (t : ℝ) : Prop :=
  ∀ x : Plane, u (t,x) = U (t,x) ∧ v (t,x) = V (t,x) ∧ θ (t,x) = Θ (t,x)

/-- Uniqueness and maximality of the solution `(u, v, θ, p)` with blowup time `T` in both
comparison classes. It asserts that `(u, v, θ, p)` is itself a classical `H²` solution on
`[0, T)` (`ClassicalH2`) and regular on `[0, b]` for every `b ∈ [0, T)` (`Regular`), and that
every competitor `(U, V, Θ, P)` with the same velocity and buoyancy at time `0` satisfies:
* if it is a classical `H²` solution on `[0, T)`, then it agrees with `(u, v, θ)` at every
  `t ∈ [0, T)` and `Θ` is not `C¹` at the space-time point `(T, 0)`;
* if it is regular on `[0, b]` for some real `b`, then `b < T` and it agrees with `(u, v, θ)`
  at every `t ∈ [0, b]`;
* if it is regular on `[0, b]` for every `b ∈ [0, T)`, then `Θ` is not `C¹` at `(T, 0)`.

No hypothesis is placed on the competing pressure `P` beyond membership in the class. -/
def Maximal (T : ℝ) (u v θ p : Field) : Prop :=
  ClassicalH2 T u v θ p ∧
  (∀ b ∈ Ico 0 T, Regular b u v θ p) ∧
  ∀ U V Θ P : Field, Agree u v θ U V Θ 0 →
    (ClassicalH2 T U V Θ P → (∀ t ∈ Ico 0 T, Agree u v θ U V Θ t) ∧
      ¬ContDiffAt ℝ 1 Θ (T,0)) ∧
    (∀ b, Regular b U V Θ P → b < T ∧ ∀ t ∈ Icc 0 b, Agree u v θ U V Θ t) ∧
    ((∀ b ∈ Ico 0 T, Regular b U V Θ P) → ¬ContDiffAt ℝ 1 Θ (T,0))

/-- A single classical solution with every stated property.

The main statement of the library: there are reals `a, T, R > 0`, fields `u`, `v`, `θ`, `p`
and time sequences `r`, `l` such that
* `u`, `v`, `θ`, `p` are `C^∞` on the open strip `{(t, x) | -a < t < T}` and satisfy the
  Boussinesq system `Solves` at every point of it;
* each of `u`, `v`, `θ`, `∂ₓp`, `∂ᵧp` satisfies the bounds and `L²` smoothness `SmoothL2 a T`;
* the symmetry, support and conservation properties `Preserved R` hold at every `t ∈ [0, T)`;
* the solution is `Singular` at the origin as `t ↑ T` along `r` and `l`, its Sobolev norms
  diverge (`Breakdown`), `θ` has no `C¹` continuation to `(T, 0)` (`Nonextension`), and it is
  unique and `Maximal` in both comparison classes.

It is proved as `BoussinesqWholePlane.finite_time_blowup`. -/
def FiniteTimeBlowup : Prop :=
  ∃ (a T R : ℝ) (u v θ p : Field) (r l : ℕ → ℝ),
    0 < a ∧ 0 < T ∧ 0 < R ∧
    (∀ f ∈ ({u,v,θ,p} : Set Field), ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
    (∀ t ∈ Ioo (-a) T, ∀ x : Plane, Solves u v θ p (t,x)) ∧
    (∀ f ∈ ({u,v,θ,dx p,dy p} : Set Field), SmoothL2 a T f) ∧
    (∀ t ∈ Ico 0 T, Preserved R u v θ t) ∧
    Singular T u v θ r l ∧
    Breakdown T u v θ ∧
    Nonextension T θ ∧
    Maximal T u v θ p

end BoussinesqWholePlane.Cauchy

namespace BoussinesqWholePlane

/-- Finite-time blowup for the unforced inviscid Boussinesq equations on the whole plane: the
proposition `Cauchy.FiniteTimeBlowup`, with no hypotheses. One solution is smooth and of finite
energy on a strip `(-a, T) × ℝ²` and its gradients blow up at the origin as `t ↑ T`. In the two
classes `Cauchy.ClassicalH2` and `Cauchy.Regular` its velocity and buoyancy are determined by
their values at time `0`, and `T` is the maximal time; pressures are not compared. -/
theorem finite_time_blowup : Cauchy.FiniteTimeBlowup := by
  sorry

end BoussinesqWholePlane
