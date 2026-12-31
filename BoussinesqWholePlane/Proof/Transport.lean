/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Commute

/-! # From the material derivative to the transport equations

A smooth space-periodic solution of the unforced inviscid 2D Boussinesq equations on a time
interval `[0,T]` (a `Flow`) is turned into compactly supported two-scale trial profiles by slow
modulation: with a cutoff `a` of the slow variable `X`, the stream function, pressure and
buoyancy `S`, `P`, `H` are replaced by `a(X) S(a(X)t,x)`, `a(X)² P(a(X)t,x)` and
`a(X)² H(a(X)t,x)`. This is the time-rescaling symmetry `(u,p,θ)(t,x) ↦ (λu,λ²p,λ²θ)(λt,x)` of the
equations applied with the slowly varying factor `λ = a(X)`. The module shows that the
residuals of the two-scale Boussinesq equations for these profiles are `Nice` (smooth,
fast-periodic, supported in `‖X‖ ≤ 1`) and vanish at modulation parameter `ε = 0` for
`t ∈ [0,T]`, and that the trial velocity is exactly divergence free for the two-scale
derivative `D`.

Conventions: a physical field (`Field`) is a function of `(t,x)` with `x = (x₁,x₂) ∈ ℝ × ℝ`; a
profile (`Scalar`) is a function of `(ε,t,x,X)`; `baseD` and `D` are the physical and the
two-scale derivative along `time`, `hor` (`x₁`) or `ver` (`x₂`). Buoyancy enters the vertical
momentum equation with a plus sign: `D_t V + ∂_{x₂} P = H`.

## Main definitions

* `material`, `transport`: the material derivative `∂_t + U ∂_{x₁} + V ∂_{x₂}` of a physical
  field, and its two-scale analogue for profiles.
* `Flow`: a smooth `L`-periodic Boussinesq solution on `[0,T]` in stream-function form.
* `Flow.trialU`, `Flow.trialV`, `Flow.trialP`, `Flow.trialH`: the modulated trial profiles.
* `Flow.errorX`, `Flow.errorY`, `Flow.errorH`: the residuals of the two momentum equations and
  of the buoyancy transport equation for the trial profiles.

## Main results

* `slice_transport`: on the slice `ε = 0` the two-scale transport operator acts as the material
  derivative, raising the power of the cutoff by one.
* `Flow.incompressible`: `D hor trialU + D ver trialV = 0`.
* `Flow.equations`: the three residuals are `Nice L` and `Frozen T`.

The module has no entry of its own in the page index of the proof companion. Within the library
the trial profiles and residuals are consumed by `BoussinesqWholePlane.Proof.Physical`, and the
operator `material` is reused to express Eulerian material derivatives in other modules (for
instance `material_read` in `BoussinesqWholePlane.Proof.Atlas`).
-/

namespace BoussinesqWholePlane.Slow
open Set ContDiff
noncomputable section

/-- The material derivative of the physical field `f` along the velocity `(U,V)`:
`material U V f = ∂_t f + U ∂_{x₁} f + V ∂_{x₂} f`, as a function of `(t,x)`. The partial
derivatives are `baseD time`, `baseD hor`, `baseD ver` (Fréchet derivatives applied to the
coordinate directions). -/
def material (U V f : Field) : Field :=
  baseD time f + U * baseD hor f + V * baseD ver f

/-- The two-scale transport operator on profiles of `(ε,t,x,X)`:
`transport U V F = D time F + U * D hor F + V * D ver F`, where `D time = ∂_t` and `D hor`,
`D ver` are the two-scale space derivatives `∂_{xᵢ} + ε ∂_{Xᵢ}`. It is the profile counterpart
of `material`. -/
def transport (U V F : Scalar) : Scalar := D time F + U * D hor F + V * D ver F

/-- A smooth space-periodic solution of the unforced inviscid 2D Boussinesq equations on the time
interval `[0,T]`, in stream-function form. The five fields `S`, `U`, `V`, `P`, `H` (stream
function, velocity components, pressure, buoyancy) are functions of `(t,x) ∈ ℝ × ℝ²` defined
and `C^∞` for all times and `L`-periodic in each component of `x`; they are required to solve
the equations only for `t ∈ [0,T]` (no sign condition is imposed on `L` or `T`). Since the
velocity is `(-∂_{x₂} S, ∂_{x₁} S)` with a smooth stream function `S`, it is divergence free. -/
structure Flow (L T : ℝ) where
  /-- The stream function, a function of `(t,x)`. -/
  S : Field
  /-- The horizontal (`x₁`) component of the velocity. -/
  U : Field
  /-- The vertical (`x₂`) component of the velocity. -/
  V : Field
  /-- The pressure. -/
  P : Field
  /-- The buoyancy (the transported scalar forcing the vertical momentum equation). -/
  H : Field
  /-- `S` is `C^∞` on `ℝ × ℝ²` and `L`-periodic in each component of `x`. -/
  hs : PeriodicField L S
  /-- `U` is `C^∞` on `ℝ × ℝ²` and `L`-periodic in each component of `x`. -/
  hu : PeriodicField L U
  /-- `V` is `C^∞` on `ℝ × ℝ²` and `L`-periodic in each component of `x`. -/
  hv : PeriodicField L V
  /-- `P` is `C^∞` on `ℝ × ℝ²` and `L`-periodic in each component of `x`. -/
  hp : PeriodicField L P
  /-- `H` is `C^∞` on `ℝ × ℝ²` and `L`-periodic in each component of `x`. -/
  hh : PeriodicField L H
  /-- The horizontal velocity is `U = -∂_{x₂} S`, at all times. -/
  horizontal : U = -baseD ver S
  /-- The vertical velocity is `V = ∂_{x₁} S`, at all times. -/
  vertical : V = baseD hor S
  /-- Horizontal momentum equation `∂_t U + U ∂_{x₁} U + V ∂_{x₂} U + ∂_{x₁} P = 0` at every
  `(t,x)` with `t ∈ [0,T]`. -/
  momentum_x : ∀ t ∈ Icc (0:ℝ) T, ∀ x, material U V U (t,x) + baseD hor P (t,x) = 0
  /-- Vertical momentum equation `∂_t V + U ∂_{x₁} V + V ∂_{x₂} V + ∂_{x₂} P = H` at every
  `(t,x)` with `t ∈ [0,T]`; the buoyancy `H` acts in the positive `x₂` direction. -/
  momentum_y : ∀ t ∈ Icc (0:ℝ) T, ∀ x, material U V V (t,x) + baseD ver P (t,x) = H (t,x)
  /-- Buoyancy transport `∂_t H + U ∂_{x₁} H + V ∂_{x₂} H = 0` at every `(t,x)` with
  `t ∈ [0,T]`. -/
  scalar : ∀ t ∈ Icc (0:ℝ) T, ∀ x, material U V H (t,x) = 0

variable {L T : ℝ} {a : Pt → ℝ}

/-- The two-scale transport operator restricts on `ε = 0` to the material derivative, with one
more power of the modulation factor. Here `Slice a k F f` means
`F (0,t,x,X) = a(X)^k f(a(X)t,x)` for all `t`, `x`, `X`. If the profiles `U`, `V` are slices of
weight `1` of the fields `u`, `v`, and `F` is a slice of weight `k` of `f`, with `F` being
`Nice L` and `f` being `C^∞`, then `transport U V F` is a slice of weight `k+1` of
`material u v f`. No assumption on `a` is needed. -/
theorem slice_transport {U V F : Scalar} {u v f : Field} {k : ℕ}
    (hU : Slice a 1 U u) (hV : Slice a 1 V v) (hF : Slice a k F f)
    (n : Nice L F) (hf : ContDiff ℝ ∞ f) :
    Slice a (k+1) (transport U V F) (material u v f) := by
  intro t x X
  have hx : Slice a k (D hor F) (baseD hor f) := hF.space n hf _
  have hy : Slice a k (D ver F) (baseD ver f) := hF.space n hf _
  simp only [transport,material,Pi.add_apply,Pi.mul_apply,hF.dt n hf _ _ _,hU _ _ _,hV _ _ _,
    hx _ _ _,hy _ _ _,pow_succ]
  ring

/-- If the profiles `U`, `V`, `F` are `Nice L` (smooth, `L`-periodic in the fast variable,
supported in `‖X‖ ≤ 1`), then so is `transport U V F`. -/
theorem nice_transport {U V F : Scalar} (hU : Nice L U) (hV : Nice L V) (hF : Nice L F) :
    Nice L (transport U V F) :=
  ((hF.diff _).add (hU.mul (hF.diff _))).add (hV.mul (hF.diff _))

/-- If `a` is a cutoff (so `0 ≤ a ≤ 1`) and `t ∈ [0,T]`, then the modulated time `a(X) t` lies in
`[0,T]` for every slow position `X`. -/
theorem Cutoff.time_range (ha : Cutoff a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (X : Pt) :
    a X * t ∈ Icc (0:ℝ) T :=
  ⟨mul_nonneg (ha.values X).1 ht.1,(mul_le_of_le_one_left ht.1 (ha.values X).2).trans ht.2⟩

namespace Flow
variable (b : Flow L T) (a : Pt → ℝ)

/-- Horizontal trial velocity profile `-D ver (a(X) S(a(X)t,x))`, the two-scale `x₂`-derivative
of the modulated stream function `modulate a 1 b.S` with a minus sign. Here `b` is a `Flow`
and `a : ℝ² → ℝ` is an arbitrary function of the slow variable (a `Cutoff` in the results). -/
def trialU := -D ver (modulate a 1 b.S)
/-- Vertical trial velocity profile `D hor (a(X) S(a(X)t,x))`, the two-scale `x₁`-derivative of
the modulated stream function `modulate a 1 b.S`. -/
def trialV := D hor (modulate a 1 b.S)
/-- Trial pressure profile `(ε,t,x,X) ↦ a(X)² P(a(X)t,x)`, independent of `ε`. -/
def trialP := modulate a 2 b.P
/-- Trial buoyancy profile `(ε,t,x,X) ↦ a(X)² H(a(X)t,x)`, independent of `ε`. -/
def trialH := modulate a 2 b.H

/-- Residual of the horizontal momentum equation for the trial profiles:
`transport trialU trialV trialU + D hor trialP`, a profile on `(ε,t,x,X)`. -/
def errorX := transport (b.trialU a) (b.trialV a) (b.trialU a) + D hor (b.trialP a)
/-- Residual of the vertical momentum equation for the trial profiles:
`transport trialU trialV trialV + D ver trialP - trialH`. -/
def errorY := transport (b.trialU a) (b.trialV a) (b.trialV a) + D ver (b.trialP a) - b.trialH a
/-- Residual of the buoyancy transport equation for the trial profiles:
`transport trialU trialV trialH`. -/
def errorH := transport (b.trialU a) (b.trialV a) (b.trialH a)

variable {a}

/-- For a flow `b` of period `L` and a cutoff `a`, the horizontal trial velocity `b.trialU a` is
`Nice L`: smooth, `L`-periodic in the fast variable and supported in `‖X‖ ≤ 1`. -/
theorem niceU (c : Cutoff a) : Nice L (b.trialU a) :=
  ((modulated c b.hs 1 (by norm_num)).diff ver).neg

/-- For a flow `b` of period `L` and a cutoff `a`, the vertical trial velocity `b.trialV a` is
`Nice L`: smooth, `L`-periodic in the fast variable and supported in `‖X‖ ≤ 1`. -/
theorem niceV (c : Cutoff a) : Nice L (b.trialV a) :=
  (modulated c b.hs 1 (by norm_num)).diff hor

/-- For a flow `b` and a cutoff `a`, the trial velocity is divergence free for the two-scale
derivative at every point `z = (ε,t,x,X)` (all `ε` and all `t`):
`D hor (b.trialU a) z + D ver (b.trialV a) z = 0`. This holds because both components derive
from the modulated stream function and two-scale derivatives of a smooth profile commute. -/
theorem incompressible (c : Cutoff a) (z : Box) :
    D hor (b.trialU a) z + D ver (b.trialV a) z = 0 :=
  div_free (modulated c b.hs 1 (by norm_num)).smooth z

/-- For a flow `b` and a cutoff `a`, the vertical trial velocity restricts on `ε = 0` to the
modulated vertical velocity: `b.trialV a (0,t,x,X) = a(X) V(a(X)t,x)` for all `t`, `x`, `X`. -/
theorem slV (c : Cutoff a) : Slice a 1 (b.trialV a) b.V := by
  rw [b.vertical]
  exact mod_slice.space (modulated c b.hs 1 (by norm_num)) b.hs.smooth _

/-- For a flow `b` and a cutoff `a`, the horizontal trial velocity restricts on `ε = 0` to the
modulated horizontal velocity: `b.trialU a (0,t,x,X) = a(X) U(a(X)t,x)` for all `t`, `x`, `X`. -/
theorem slU (c : Cutoff a) : Slice a 1 (b.trialU a) b.U := by
  have h : Slice a 1 (D ver (modulate a 1 b.S)) (baseD ver b.S) :=
    mod_slice.space (modulated c b.hs 1 (by norm_num)) b.hs.smooth _
  intro t x X
  simp only [trialU,Pi.neg_apply,h t x X,b.horizontal,mul_neg]

/-- The trial profiles solve the two-scale Boussinesq equations at `ε = 0`, `t ∈ [0,T]`. For a
flow `b` of period `L` on `[0,T]` and a cutoff `a`, each of the three residuals `b.errorX a`,
`b.errorY a`, `b.errorH a` is `Nice L` (smooth, `L`-periodic in the fast variable, supported in
`‖X‖ ≤ 1`) and `Frozen T`, i.e. vanishes at `(0,t,x,X)` for all `t ∈ [0,T]` and all `x`, `X`.
At `ε = 0` each residual is a power of `a(X)` (`a²` for momentum, `a³` for buoyancy) times the
corresponding equation of `b` at `(a(X)t,x)`, and `a(X)t ∈ [0,T]`. -/
theorem equations (c : Cutoff a) :
    (Nice L (b.errorX a) ∧ Frozen T (b.errorX a)) ∧
    (Nice L (b.errorY a) ∧ Frozen T (b.errorY a)) ∧
    (Nice L (b.errorH a) ∧ Frozen T (b.errorH a)) := by
  have p : Nice L (b.trialP a) := modulated c b.hp 2 (by norm_num)
  have h : Nice L (b.trialH a) := modulated c b.hh 2 (by norm_num)
  have px : Slice a 2 (D hor (b.trialP a)) (baseD hor b.P) :=
    mod_slice.space p b.hp.smooth _
  have py : Slice a 2 (D ver (b.trialP a)) (baseD ver b.P) :=
    mod_slice.space p b.hp.smooth _
  have u := b.niceU c
  have v := b.niceV c
  have f := slice_transport (b.slU c) (b.slV c) (b.slU c) u b.hu.smooth
  have g := slice_transport (b.slU c) (b.slV c) (b.slV c) v b.hv.smooth
  have j := slice_transport (b.slU c) (b.slV c) (mod_slice (k:=2) (f:=b.H)) h b.hh.smooth
  refine ⟨⟨(nice_transport u v u).add (p.diff _),?_⟩,⟨((nice_transport u v v).add
    (p.diff _)).sub h,?_⟩,⟨nice_transport u v h,?_⟩⟩
  · intro t ht x X
    simp only [errorX,Pi.add_apply,f t x X,px t x X]
    linear_combination (a X)^2 * b.momentum_x _ (c.time_range ht X) x
  · intro t ht x X
    simp only [errorY,Pi.sub_apply,Pi.add_apply,g t x X,py t x X,
      show b.trialH a (0,t,x,X) = a X^2 * b.H (a X*t,x) by rfl]
    linear_combination (a X)^2 * b.momentum_y _ (c.time_range ht X) x
  · intro t ht x X
    unfold errorH trialH
    rw [j t x X,b.scalar _ (c.time_range ht X),mul_zero]

end Flow
end
end BoussinesqWholePlane.Slow
