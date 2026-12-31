/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib
/-!
# Propagation of a covector in a nearly nilpotent accelerating shear

On the window `ξ ∈ [0, 3]` of the return step the incident covector `k` solves
`k' = -Mᵀ k/(δ ρ)`, where the normalized velocity gradient `M` is within `δ^10` of a nilpotent
shear along the unit vector `ν = (δ, L)`. For the rescaled covector `(X, Y) = δ k` this reads
`(X, Y)' = ξ ν J/(δ L) + (E, F)/(δ ρ)`, where `J = -L X + δ Y` is the component of `(X, Y)`
along `ν^⊥ = (-L, δ)` and `|E|, |F| ≤ δ^10 (|X| + |Y|)`. This module sets up that system abstractly
(`LocalShear.cov` produces it from the actual shear data) and proves its first consequences;
the estimates showing that the covector is controlled without exponential loss are in
`CovectorRotation`, `CovectorStability`, `CovectorMain` and `CovectorSign`. The structure
writes `t` for the window variable `ξ` of the companion.

## Main definitions

* `Covector δ L ρ`: the ODE system `X' = ξ δ J/(δ L) + E/(δ ρ)`, `Y' = ξ L J/(δ L) + F/(δ ρ)`
  on `[0, 3]` with `J = -L X + δ Y`, initial data `(X, Y)(0) = (δ, 0)` and errors
  `|E|, |F| ≤ δ^10 (|X| + |Y|)`.
* `Covector.rot`: the cross product `J = -L X + δ Y` of the covector with the shear direction.
* `Covector.size`: the `ℓ¹` size `|X| + |Y|`.

## Main results

* `window_variation`: a function on `[0, 3]` vanishing at `0` with derivative bounded by `C` is
  bounded by `3 C`.
* `Covector.maximal`: the size `|X| + |Y|` attains a maximum `N ≥ 0` on `[0, 3]`.
* `Covector.rot_deriv`: the shear term cancels in `J'`, leaving `J' = (-L E + δ F)/(δ ρ)`.

This formalizes the beginning of the subsection "Controlling the covector without exponential
loss" of the companion (page 37).
-/
namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}

/-- Mean value bound on the window `[0, 3]`: if `f` has derivative `g x` at every `x ∈ [0, 3]`,
`f 0 = 0`, and `|g x| ≤ C` on `[0, 3]` with `C ≥ 0`, then `|f x| ≤ 3 * C` for all
`x ∈ [0, 3]`. This is `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` specialized to the
convex set `[0, 3]` with base point `0`. -/
lemma window_variation {f g : ℝ → ℝ} {C : ℝ} (nn : 0 ≤ C)
    (d : ∀ x ∈ Icc 0 3, HasDerivAt f (g x) x) (z : f 0 = 0)
    (b : ∀ x ∈ Icc 0 3, |g x| ≤ C)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 3) : |f x| ≤ 3*C := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=g)
    (fun y hy => (d y hy).hasDerivWithinAt) b (convex_Icc 0 3)
    (show (0:ℝ) ∈ Icc 0 3 from ⟨le_rfl,by norm_num⟩) hx
  rw [z,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hx.2 nn).trans_eq (mul_comm _ _))

/-- The linear ODE system satisfied on the window `t ∈ [0, 3]` by the rescaled incident
covector in a nearly nilpotent shear (`t` is the variable `ξ` of the companion). The shear
direction `(δ, L)` is a unit vector with `0 < δ ≤ 1/1000` and `L ≥ 9/10`, and `ρ` is the
positive square root of `L`. The functions `X, Y` are the components of `δ` times the incident
covector. The remainder vector `(E, F)` stands for minus the transpose of the normalized
matrix error applied to `(X, Y)`. Writing `J = -L X + δ Y`, the system is
`X' = t δ J/(δ L) + E/(δ ρ)`, `Y' = t L J/(δ L) + F/(δ ρ)` with `(X, Y)(0) = (δ, 0)` and
`|E|, |F| ≤ δ^10 (|X| + |Y|)`. -/
structure Covector (δ L ρ : ℝ) where
  /-- First component of `δ` times the covector, as a function of the window variable `t`. -/
  X : ℝ → ℝ
  /-- Second component of `δ` times the covector, as a function of the window variable `t`. -/
  Y : ℝ → ℝ
  /-- First component of the remainder vector; it enters `X'` divided by `δ ρ`. -/
  E : ℝ → ℝ
  /-- Second component of the remainder vector; it enters `Y'` divided by `δ ρ`. -/
  F : ℝ → ℝ
  /-- The small component `δ` of the shear direction is positive. -/
  pos : 0 < δ
  /-- Smallness of the parameter: `δ ≤ 1/1000`. -/
  small : δ ≤ 1/1000
  /-- The large component of the shear direction satisfies `L ≥ 9/10`. -/
  up : 9/10 ≤ L
  /-- The shear direction `(δ, L)` is a unit vector: `δ² + L² = 1`. -/
  circle : δ^2+L^2=1
  /-- `ρ` squares to `L`. -/
  root : ρ^2=L
  /-- `ρ` is positive, so that `ρ = √L`. -/
  rt : 0 < ρ
  /-- Initial value `X 0 = δ`. -/
  start : X 0=δ
  /-- Initial value `Y 0 = 0`. -/
  zero : Y 0=0
  /-- For every `t ∈ [0, 3]`, `X` is differentiable at `t` with
  `X' t = t δ (-L X t + δ Y t)/(δ L) + E t/(δ ρ)`. -/
  dx : ∀ t ∈ Icc (0:ℝ) 3, HasDerivAt X
    (t*δ*(-L*X t+δ*Y t)/(δ*L)+E t/(δ*ρ)) t
  /-- For every `t ∈ [0, 3]`, `Y` is differentiable at `t` with
  `Y' t = t L (-L X t + δ Y t)/(δ L) + F t/(δ ρ)`. -/
  dy : ∀ t ∈ Icc (0:ℝ) 3, HasDerivAt Y
    (t*L*(-L*X t+δ*Y t)/(δ*L)+F t/(δ*ρ)) t
  /-- Remainder bound `|E t| ≤ δ^10 (|X t| + |Y t|)` for `t ∈ [0, 3]`. -/
  err₁ : ∀ t ∈ Icc (0:ℝ) 3, |E t| ≤ δ^10*(|X t|+|Y t|)
  /-- Remainder bound `|F t| ≤ δ^10 (|X t| + |Y t|)` for `t ∈ [0, 3]`. -/
  err₂ : ∀ t ∈ Icc (0:ℝ) 3, |F t| ≤ δ^10*(|X t|+|Y t|)

namespace Covector
variable (k : Covector δ L ρ)

/-- The cross product `J t = -L X t + δ Y t` of the rescaled covector `(X, Y)` with the shear
direction `(δ, L)`; it is the quantity multiplying the shear term in both equations of the
system. -/
def rot (t : ℝ) := -L*k.X t + δ*k.Y t
/-- The `ℓ¹` size `|X t| + |Y t|` of the rescaled covector at `t`. -/
def size (t : ℝ) := |k.X t|+|k.Y t|

include k
/-- For a `Covector δ L ρ` system, `L > 0`. -/
lemma lp : 0 < L := by linarith [k.up]
/-- For a `Covector δ L ρ` system, `L ≤ 1` (from `δ² + L² = 1`). -/
lemma lu : L ≤ 1 := by nlinarith [k.circle,sq_nonneg δ]
/-- For a `Covector δ L ρ` system, `ρ ≥ 9/10` (from `ρ² = L ≥ 9/10` and `ρ > 0`). -/
lemma rl : 9/10 ≤ ρ := by nlinarith [k.up,k.rt,k.root]
/-- For a `Covector δ L ρ` system, `ρ ≤ 1` (from `ρ² = L ≤ 1`). -/
lemma ru : ρ ≤ 1 := by nlinarith [k.lu,k.root]
/-- For a `Covector δ L ρ` system, `δ ≤ 1`. -/
lemma du : δ ≤ 1 := by linarith [k.small]

/-- For a `Covector δ L ρ` system, powers of `δ` are antitone in the exponent: `δ^j ≤ δ^i`
whenever `i ≤ j` (since `0 < δ ≤ 1`). This is `pow_le_pow_of_le_one` specialized to the
parameter `δ` of the system. -/
lemma weight {i j : ℕ} (h : i ≤ j) : δ^j ≤ δ^i :=
  pow_le_pow_of_le_one k.pos.le k.du h

/-- For a `Covector δ L ρ` system, the size `|X| + |Y|` attains its maximum on `[0, 3]`: there
is `M ≥ 0` with `|X t| + |Y t| ≤ M` for all `t ∈ [0, 3]` and equality at some `t ∈ [0, 3]`.
This `M` is the quantity `N` of the companion. -/
lemma maximal : ∃ M : ℝ, 0 ≤ M ∧ (∀ t ∈ Icc 0 3, k.size t ≤ M) ∧
    ∃ t ∈ Icc 0 3, k.size t = M := by
  have u : ContinuousOn k.X (Icc 0 3) := fun t h => (k.dx _ h).continuousAt.continuousWithinAt
  have v : ContinuousOn k.Y (Icc 0 3) := fun t h => (k.dy _ h).continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 3)) (u.abs.add v.abs)
  exact ⟨k.size t,add_nonneg (abs_nonneg _) (abs_nonneg _),fun _ h => e h,t,ht,rfl⟩

/-- For a `Covector δ L ρ` system and `t ∈ [0, 3]`, the shifted cross product
`x ↦ J x + L δ` (with `J = -L X + δ Y`) has derivative `(-L E t + δ F t)/(δ ρ)` at `t`: the
shear term cancels and only the remainder contributes. The shift `L δ` makes the function vanish
at `0`. -/
lemma rot_deriv (t : ℝ) (h : t ∈ Icc 0 3) :
    HasDerivAt (fun x => k.rot x + L*δ)
      ((-L*k.E t+δ*k.F t)/(δ*ρ)) t := by
  have := k.pos
  have := k.lp
  have := k.rt
  convert ((((k.dx t h).const_mul (-L)).add ((k.dy t h).const_mul δ)).add_const (L*δ))
    using 1 <;> try rfl
  field_simp
  ring

end Covector

end
end BoussinesqWholePlane.Return
