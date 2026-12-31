/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Seed

/-! # Spatial and temporal derivatives of the shear chart

For a seed `p : Seed` (`Proof.Seed`) with profile `f = F'` and cut-off `g`, and a shear amplitude
`b`, the compact shear is the map `X b (s, y) = (S b s y, W b s y)` of the plane, where
`w = W b s y` is the root of `w - b * f s * g w = y` and `S b s y = s - b * F s * g' w`. The pair
`(s, y)` consists of coordinates along the normal and tangent to the temperature layers (the
convention stated in `Proof.Seed`); the root is unique when `|b| ≤ p.K`.
This module differentiates `W` and `S` along an arbitrary differentiable curve
`r ↦ (B r, σ r, y r)` of amplitudes and labels, by implicit differentiation of the root
(`ChartData.deriv_root` of `Proof.Chart`). Specializing the curve to the coordinate lines gives the
partial derivatives in `s` and `y` and shows that the shear has Jacobian determinant exactly `1`;
specializing to a moving amplitude at a fixed label gives the particle velocities of
`Proof.Velocity`. Joint continuity of `W` and `S` in `(s, y)` is also proved (used in
`Proof.Energy`).

Throughout, `D b s y = 1 - b * f s * g' (W b s y)` is the derivative of the scalar chart at the
root; it is at least `1/2` when `|b| ≤ p.K` (`Seed.D_lb`). In the seed, `p.df`, `p.dg`, `p.ddg`
denote `f'`, `g'`, `g''`.

This module is supplementary: it belongs to the study of the localization reachable only through
`Proof.Overview` and is not in the dependency closure of the main theorems.

## Main results

* `Seed.derivW`, `Seed.derivS`: chain rule for `W` and `S` along a curve of parameters.
* `Seed.area`: the shear `X b` has partial derivatives with Jacobian determinant `1` for
  `|b| ≤ p.K`.
* `Seed.continuousW`, `Seed.continuousS`: `W b` and `S b` are continuous on `ℝ × ℝ`.
-/

namespace BoussinesqWholePlane.Seed
open Filter Topology
noncomputable section

variable (p : Seed)

/-- Chain rule for the root `W` along a curve of parameters. Let `B, σ, y : ℝ → ℝ` have derivatives
`b'`, `s'`, `y'` at `t`, and let `|B t| ≤ p.K`. Then `r ↦ p.W (B r) (σ r) (y r)`, the root `w` of
`w - B r * f (σ r) * g w = y r`, is differentiable at `t` with derivative
`(y' + (b' * f (σ t) + B t * f' (σ t) * s') * g w) / D`, where `w = p.W (B t) (σ t) (y t)` and
`D = p.D (B t) (σ t) (y t) = 1 - B t * f (σ t) * g' w`. -/
theorem derivW {B σ y : ℝ → ℝ} {t b' s' y' : ℝ}
    (hB : HasDerivAt B b' t) (hσ : HasDerivAt σ s' t) (hy : HasDerivAt y y' t)
    (hb : |B t| ≤ p.K) :
    HasDerivAt (fun r => p.W (B r) (σ r) (y r))
      ((y' + (b'*p.f (σ t) + B t*(p.df (σ t)*s')) * p.g (p.W (B t) (σ t) (y t))) /
       p.D (B t) (σ t) (y t)) t := by
  exact p.cut.deriv_root (hB.mul ((p.prof.deriv _).comp t hσ)) hy
    ((p.small_b hb (σ t)).trans_lt (by norm_num))

/-- Chain rule for the first component `S b s y = s - b * F s * g' (W b s y)` of the shear along a
curve of parameters. Let `B, σ : ℝ → ℝ` have derivatives `b'`, `s'` at `t`, let `y : ℝ → ℝ` be any
function, and suppose `r ↦ p.W (B r) (σ r) (y r)` has derivative `w'` at `t`. Then
`r ↦ p.S (B r) (σ r) (y r)` has derivative
`s' - ((b' * F (σ t) + B t * f (σ t) * s') * g' w + B t * F (σ t) * g'' w * w')` at `t`, where
`w = p.W (B t) (σ t) (y t)`. No bound on `B t` is needed. -/
theorem derivS {B σ y : ℝ → ℝ} {t b' s' w' : ℝ}
    (hB : HasDerivAt B b' t) (hσ : HasDerivAt σ s' t)
    (hw : HasDerivAt (fun r => p.W (B r) (σ r) (y r)) w' t) :
    HasDerivAt (fun r => p.S (B r) (σ r) (y r))
      (s' - ((b'*p.F (σ t) + B t*(p.f (σ t)*s')) * p.dg (p.W (B t) (σ t) (y t)) +
       B t * p.F (σ t) * (p.ddg (p.W (B t) (σ t) (y t))*w'))) t :=
  hσ.sub ((hB.mul ((p.prim _).comp t hσ)).mul ((p.cut2 _).comp t hw))

/-- The compact shear preserves area. For `|b| ≤ p.K` and every point `(s, y)`, the components
`S b` and `W b` of the shear `p.X b` have partial derivatives `S₁ = ∂S/∂s`, `S₂ = ∂S/∂y`,
`W₁ = ∂W/∂s`, `W₂ = ∂W/∂y` at `(s, y)` (each as a one-variable derivative with the other variable
frozen), and the Jacobian determinant `S₁ * W₂ - S₂ * W₁` equals `1`. -/
theorem area {b : ℝ} (hb : |b| ≤ p.K) (s y : ℝ) :
    ∃ S₁ S₂ W₁ W₂ : ℝ,
      HasDerivAt (fun z => p.S b z y) S₁ s ∧ HasDerivAt (fun z => p.S b s z) S₂ y ∧
      HasDerivAt (fun z => p.W b z y) W₁ s ∧ HasDerivAt (fun z => p.W b s z) W₂ y ∧
      S₁*W₂ - S₂*W₁ = 1 := by
  have a := p.derivW (hasDerivAt_const s b) (hasDerivAt_id' s) (hasDerivAt_const s y) hb
  have d := p.derivW (hasDerivAt_const y b) (hasDerivAt_const y s) (hasDerivAt_id' y) hb
  have u := p.derivS (y:=fun _ => y) (hasDerivAt_const s b) (hasDerivAt_id' s) a
  have v := p.derivS (y:=fun z => z) (hasDerivAt_const y b) (hasDerivAt_const y s) d
  refine ⟨_,_,_,_,u,v,a,d,?_⟩
  have he : p.D b s y ≠ 0 := by linarith [p.D_lb hb s y]
  field_simp
  unfold D
  ring

/-- For `|b| ≤ p.K`, the root `(s, y) ↦ p.W b s y` of `w - b * f s * g w = y` is jointly continuous
on `ℝ × ℝ`. -/
theorem continuousW {b : ℝ} (hb : |b| ≤ p.K) :
    Continuous (fun x : ℝ × ℝ => p.W b x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact p.cut.continuous_root (a:=fun z : ℝ × ℝ => b * p.f z.1)
    (continuousAt_const.mul ((p.prof.deriv x.1).continuousAt.comp continuousAt_fst))
    continuousAt_snd ((p.small_b hb x.1).trans_lt (by norm_num))

/-- For `|b| ≤ p.K`, the first component `(s, y) ↦ p.S b s y = s - b * F s * g' (p.W b s y)` of
the shear is jointly continuous on `ℝ × ℝ`. -/
theorem continuousS {b : ℝ} (hb : |b| ≤ p.K) :
    Continuous (fun x : ℝ × ℝ => p.S b x.1 x.2) := by
  have hd := continuous_iff_continuousAt.mpr (fun x => (p.cut2 x).continuousAt)
  have hp := continuous_iff_continuousAt.mpr (fun x => (p.prim x).continuousAt)
  exact continuous_fst.sub ((continuous_const.mul (hp.comp continuous_fst)).mul
    (hd.comp (p.continuousW hb)))

end
end BoussinesqWholePlane.Seed
