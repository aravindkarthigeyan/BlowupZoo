/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.TrajectoryBound
import BoussinesqWholePlane.Proof.IncidentReturn

/-!
# The return on a subinterval of the trajectory

A `Return.Motion` records, in its own time variable `t ∈ [0, T]`, the transported covector
`k = (X, Y)` of one material trajectory together with the scalar pair `(A, B)`. This module
isolates a subinterval `[s, s + 3/(δ ρ)]` of that trajectory on which `k` starts at `e₁ = (1, 0)`
and is transported by a velocity gradient within `δ^10`, entrywise, of the nilpotent shear
`(x/ρ) (L, -δ) ⊗ (δ, L)`, where `x = δ ρ (t - s) ∈ [0, 3]` is the window variable, `δ² + L² = 1`
and `ρ = √L`. Reparametrizing by `x` turns the trajectory into the window objects of
`Proof/LocalShear.lean` and `Proof/Incident.lean`, so that the return theory proved for those
applies to the trajectory; the conclusion is drawn in `Proof/WindowReturn.lean`
(`ShearWindow.next`).

## Main definitions

* `ShearWindow m s δ L ρ`: the hypotheses on the trajectory `m` over the window starting at
  time `s`.
* `clock s δ ρ`: the affine change of variable `x ↦ s + x/(δ ρ)` from window variable to time.
* `ShearWindow.localData`: the `LocalShear δ L ρ` obtained by composing the covector of `m`
  with `clock`.

## Main results

* `ShearWindow.map_time`: `clock` maps `[0, 3]` into `[0, T]`.
* `ShearWindow.incident`: the pair `(A, B)` of `m`, composed with `clock`, is an incident
  profile (`LocalShear.Incident`) for `localData`.
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section
variable {T M H β : ℝ}
variable {δ L ρ s : ℝ} {m : Motion T M H β}

/-- A window of the trajectory `m : Motion T M H β` on which the covector is sheared, starting
from the incident direction `e₁` at time `s`. The independent variable `t` of `m` is time scaled
by √G, and the shear is measured for three units of the angle `x = δ ρ (t - s)` after `s`, i.e.
on `[s, s + 3/(δ ρ)] ⊆ [0, T]`. The parameters are a unit vector `(δ, L)` with
`0 < δ ≤ 10⁻²⁷` and `L ≥ 9/10`, and `ρ = √L`. The data are four functions `a, b, c, d` of
`x ∈ [0, 3]`, the entries of the velocity gradient `N = [[a, b], [c, d]]` in the time of `m`,
such that at the time `t = s + x/(δ ρ)` the derivative `(V, W)` of the covector `(X, Y)` of `m`
is `-Nᵀ (X, Y)`, i.e. `V = -(a X + c Y)` and `W = -(b X + d Y)`, and each entry of `N` is within
`δ^10` of the same entry of `(x/ρ) (L, -δ) ⊗ (δ, L) = (x/ρ) [[L δ, L²], [-δ², -δ L]]`. In
addition the constants of `m` satisfy `M + H T ≤ δ` and the coefficient `β` of `m` is within
`δ^10` of `L`. -/
structure ShearWindow (m : Motion T M H β) (s δ L ρ : ℝ) where
  /-- The small component `δ` of the shear direction is positive. -/
  pos : 0 < δ
  /-- Smallness of the parameter: `δ ≤ (10⁻⁹)³ = 10⁻²⁷`. -/
  small : δ ≤ (1/1000000000:ℝ)^3
  /-- The large component of the shear direction satisfies `L ≥ 9/10`. -/
  up : 9/10 ≤ L
  /-- The shear direction `(δ, L)` is a unit vector: `δ² + L² = 1`. -/
  circle : δ^2+L^2=1
  /-- `ρ` squares to `L`. -/
  root : ρ^2=L
  /-- `ρ` is positive, so that `ρ = √L`. -/
  rt : 0 < ρ
  /-- The window starts at a nonnegative time: `0 ≤ s`. -/
  start : 0 ≤ s
  /-- The window ends within the lifetime of the trajectory: `s + 3/(δ ρ) ≤ T`. -/
  finish : s+3/(δ*ρ) ≤ T
  /-- At the starting time the first covector component is `X s = 1`. -/
  left : m.X s=1
  /-- At the starting time the second covector component is `Y s = 0`, so the covector is `e₁`. -/
  zero : m.Y s=0
  /-- The one-sided constants of the trajectory are small against the shear: `M + H T ≤ δ`. -/
  load : M+H*T ≤ δ
  /-- The buoyancy coefficient `β` of the trajectory is within `δ^10` of `L`. -/
  near : |β-L| ≤ δ^10
  /-- Entry of the velocity gradient, as a function of the window variable `x`; it multiplies `X`
  in the equation for `X`. Close to `(x/ρ) L δ`. -/
  a : ℝ → ℝ
  /-- Entry of the velocity gradient, as a function of the window variable `x`; it multiplies `X`
  in the equation for `Y`. Close to `(x/ρ) L²`. -/
  b : ℝ → ℝ
  /-- Entry of the velocity gradient, as a function of the window variable `x`; it multiplies `Y`
  in the equation for `X`. Close to `-(x/ρ) δ²`. -/
  c : ℝ → ℝ
  /-- Entry of the velocity gradient, as a function of the window variable `x`; it multiplies `Y`
  in the equation for `Y`. Close to `-(x/ρ) δ L`. -/
  d : ℝ → ℝ
  /-- Transport of the first component: for `x ∈ [0, 3]`, at the time `t = s + x/(δ ρ)` the
  derivative `V` of `X` is `V t = -(a x X t + c x Y t)`. -/
  vel : ∀ x ∈ Icc (0:ℝ) 3, ∀ t, t=s+x/(δ*ρ) →
    m.V t = -(a x*m.X t+c x*m.Y t)
  /-- Transport of the second component: for `x ∈ [0, 3]`, at the time `t = s + x/(δ ρ)` the
  derivative `W` of `Y` is `W t = -(b x X t + d x Y t)`. -/
  rot : ∀ x ∈ Icc (0:ℝ) 3, ∀ t, t=s+x/(δ*ρ) →
    m.W t = -(b x*m.X t+d x*m.Y t)
  /-- Entrywise accuracy `|a x - (x/ρ) L δ| ≤ δ^10` for `x ∈ [0, 3]`. -/
  A : ∀ x ∈ Icc (0:ℝ) 3, |a x - x/ρ*L*δ| ≤ δ^10
  /-- Entrywise accuracy `|b x - (x/ρ) L²| ≤ δ^10` for `x ∈ [0, 3]`. -/
  B : ∀ x ∈ Icc (0:ℝ) 3, |b x - x/ρ*L*L| ≤ δ^10
  /-- Entrywise accuracy `|c x + (x/ρ) δ²| ≤ δ^10` for `x ∈ [0, 3]`. -/
  C : ∀ x ∈ Icc (0:ℝ) 3, |c x + x/ρ*δ*δ| ≤ δ^10
  /-- Entrywise accuracy `|d x + (x/ρ) δ L| ≤ δ^10` for `x ∈ [0, 3]`. -/
  D : ∀ x ∈ Icc (0:ℝ) 3, |d x + x/ρ*δ*L| ≤ δ^10

/-- The time `s + x/(δ ρ)` of the trajectory that corresponds to the value `x` of the window
variable; when `δ ρ ≠ 0` this is the inverse of `t ↦ x = δ ρ (t - s)`. Defined for all real `s`,
`δ`, `ρ`, `x` (with Lean's convention `x/0 = 0`). -/
def clock (s δ ρ x : ℝ) := s+x/(δ*ρ)

/-- If `0 < δ ρ`, the change of variable `x ↦ clock s δ ρ x = s + x/(δ ρ)` is strictly increasing
on `ℝ`. -/
lemma clock_strictMono {s δ ρ : ℝ} (a : 0 < δ*ρ) : StrictMono (clock s δ ρ) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right h a) s

namespace ShearWindow
variable (h : ShearWindow m s δ L ρ)

include h
/-- In a `ShearWindow m s δ L ρ` the rate `δ ρ` of the window variable is positive. -/
lemma a_pos : 0 < δ*ρ := mul_pos h.pos h.rt

/-- In a `ShearWindow m s δ L ρ`, the change of variable `clock s δ ρ` maps the window
`x ∈ [0, 3]` into the time interval `[0, T]` of the trajectory, since `0 ≤ s` and
`s + 3/(δ ρ) ≤ T`. -/
lemma map_time (x : ℝ) (hx : x ∈ Icc 0 3) : clock s δ ρ x ∈ Icc 0 T :=
  ⟨add_nonneg h.start (div_nonneg hx.1 h.a_pos.le),
    (add_le_add_right (div_le_div_of_nonneg_right hx.2 h.a_pos.le) s).trans h.finish⟩

omit h in
/-- Chain rule for the change of variable `t = s + x/(δ ρ)`: if `f` has derivative `y` at the time
`clock s δ ρ x`, then `f ∘ clock s δ ρ` has derivative `y/(δ ρ)` at `x`. No hypothesis on `s`,
`δ`, `ρ` is needed. This is `HasDerivAt.comp` specialized to the affine map `clock s δ ρ`. -/
lemma time_change {f : ℝ → ℝ} {x y : ℝ}
    (e : HasDerivAt f y (clock s δ ρ x)) :
    HasDerivAt (f ∘ clock s δ ρ) (y/(δ*ρ)) x := by
  have c : HasDerivAt (clock s δ ρ) (1/(δ*ρ)) x :=
    ((hasDerivAt_id' x).div_const (δ*ρ)).const_add s
  simpa only [mul_one_div] using e.comp x c

/-- The `LocalShear δ L ρ` of a `ShearWindow m s δ L ρ`: the entries `a, b, c, d` of the window
and the covector `(v, w) = (X, Y) ∘ clock s δ ρ` of `m` written in the window variable. The
time equations `vel`, `rot` become `(v, w)' = -[[a, c], [b, d]] (v, w)/(δ ρ)` on `[0, 3]`, and
the bound `δ ≤ 10⁻²⁷` is weakened to the `δ ≤ 1/1000` that `LocalShear` asks for. -/
def localData : LocalShear δ L ρ where
  a := h.a
  b := h.b
  c := h.c
  d := h.d
  v := m.X ∘ clock s δ ρ
  w := m.Y ∘ clock s δ ρ
  pos := h.pos
  small := h.small.trans (by norm_num)
  up := h.up
  circle := h.circle
  root := h.root
  rt := h.rt
  left := by simp [clock,h.left]
  zero := by simp [clock,h.zero]
  dv x hx := by
    have u := time_change (m.dx _ (h.map_time _ hx))
    rw [h.vel x hx (clock s δ ρ x) rfl] at u
    exact u
  dw x hx := by
    have u := time_change (m.dy _ (h.map_time _ hx))
    rw [h.rot x hx (clock s δ ρ x) rfl] at u
    exact u
  A := h.A
  B := h.B
  C := h.C
  D := h.D


/-- In a `ShearWindow m s δ L ρ`, the scalar pair `(A, B)` of the trajectory, composed with
`clock s δ ρ`, is an incident profile for `localData` with buoyancy coefficient `β`: on `[0, 3]`
it satisfies `A' = v B/(δ ρ)` and `B' = β A/(δ ρ (v² + w²))` with `B > 0`, one has
`|β - L| ≤ δ^10`, and the incoming data satisfy `β A - a 0 · B ≥ -2 δ B` at `x = 0`. The last
bound is `Motion.incoming` at time `s`, where the covector is `e₁` and `M + H T ≤ δ`. This
lemma is the input of the return theorem `ShearWindow.next` in `Proof/WindowReturn.lean`. -/
lemma incident : h.localData.Incident β (m.A ∘ clock s δ ρ) (m.B ∘ clock s δ ρ) where
  near := h.near
  angle x hx := time_change (m.da _ (h.map_time _ hx))
  growth x hx := by
    apply (time_change (m.db _ (h.map_time _ hx))).congr_deriv
    dsimp [localData]
    rw [div_div,mul_comm _ (δ*ρ)]
  pos x hx := m.positive _ (h.map_time _ hx)
  incoming := by
    have z : s=s+(0:ℝ)/(δ*ρ) := by simp
    have t : s ∈ Icc 0 T := by simpa [clock] using h.map_time 0 ⟨le_rfl,by norm_num⟩
    have i := m.incoming t h.left h.zero h.load
    rw [h.vel 0 ⟨le_rfl,by norm_num⟩ _ z,h.left,h.zero] at i
    simp only [Function.comp_apply,clock,zero_div,add_zero,localData]
    linarith only [i]

end ShearWindow

end
end BoussinesqWholePlane.Return
