/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Scale

/-! # Quantitative whole-plane shear localization

This module assembles the compact shear of `Proof.Seed` into an approximate solution on the whole
plane and makes its accuracy quantitative. A `Seed` `p` consists of a profile `f` (with primitive
`F` and derivative `f'`, the fields `p.F`, `p.df`) in the coordinate `s` normal to the temperature
layers, a cutoff `g` in the tangential coordinate that equals `1` on a strip of length of order
`1/ε`, and constants `1 ≤ K`, `ε K³ ≤ 1/2`. The shear of amplitude `b` moves the label `(s, y)` to
`p.X b (s, y)`. Here the amplitude follows the path `b = δ t² / 2` with constant acceleration `δ`,
starting from rest.

This is an approximate solution. The temperature is frozen at particle
labels, and the momentum error tends to zero in L² as the strip length
increases. No nonlinear endpoint correction is assumed in this file.

The module is supplementary: it is imported only by `Proof.Overview` and is not used in the proof
of the main theorem.

## Main definitions

* `pathB`, `pathA`: the amplitude `δ t² / 2` and its velocity `δ t`.
* `Localized`: the list of properties of an approximate shear with slope `-G` at the centre, slope
  bound `η`, time horizon `T` and tolerance `ρ`.

## Main results

* `motion`: along the path, the closed-form velocities and accelerations of `Proof.Velocity` are
  the time derivatives of the particle positions and velocities.
* `long_strip`: for `G, η > 0` and `T ≥ 0` there is a constant `K` such that for every tolerance
  `ρ > 0` all sufficiently small `ε > 0` admit a seed with these `K`, `ε` satisfying
  `Localized p G η T ρ`.
-/
namespace BoussinesqWholePlane
open Set Filter Topology ContDiff MeasureTheory
noncomputable section

/-- The amplitude of the shear at time `t` for constant acceleration `δ`, starting from rest:
`pathB δ t = δ t² / 2`. -/
def pathB (δ t : ℝ) := δ * t^2 / 2
/-- The velocity of the amplitude `pathB δ` at time `t`: `pathA δ t = δ t`. -/
def pathA (δ t : ℝ) := δ * t

/-- For all real `δ` and `t`, the amplitude `r ↦ pathB δ r = δ r² / 2` has derivative
`pathA δ t = δ t` at `t`. -/
theorem bdot (δ t : ℝ) : HasDerivAt (pathB δ) (pathA δ t) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul δ).div_const 2
  convert h using 1
  · rfl
  · unfold pathA; ring

/-- For all real `δ` and `t`, the velocity `r ↦ pathA δ r = δ r` has derivative `δ` at `t`. -/
theorem adot (δ t : ℝ) : HasDerivAt (pathA δ) δ t := by
  have h := (hasDerivAt_id' t).const_mul δ
  rw [mul_one] at h
  exact h

/-- Kinematics of the shear along the path `b = pathB δ t`, `a = pathA δ t`. Let `p` be a seed and
let `δ`, `t` be real with `|pathB δ t| ≤ p.K`. Then for every fixed label `(s, y)`, at time `t`:
the position components `r ↦ p.S (pathB δ r) s y` and `r ↦ p.W (pathB δ r) s y` have derivatives
`p.u` and `p.v` evaluated at `(pathB δ t, pathA δ t, s, y)`, and the velocities
`r ↦ p.u (pathB δ r) (pathA δ r) s y` and `r ↦ p.v (pathB δ r) (pathA δ r) s y` have derivatives
`p.ua` and `p.va` evaluated at `(pathB δ t, pathA δ t, δ, s, y)`. -/
theorem motion (p : Seed) {δ t : ℝ} (hb : |pathB δ t| ≤ p.K) (s y : ℝ) :
    HasDerivAt (fun r => p.S (pathB δ r) s y) (p.u (pathB δ t) (pathA δ t) s y) t ∧
    HasDerivAt (fun r => p.W (pathB δ r) s y) (p.v (pathB δ t) (pathA δ t) s y) t ∧
    HasDerivAt (fun r => p.u (pathB δ r) (pathA δ r) s y)
      (p.ua (pathB δ t) (pathA δ t) δ s y) t ∧
    HasDerivAt (fun r => p.v (pathB δ r) (pathA δ r) s y)
      (p.va (pathB δ t) (pathA δ t) δ s y) t :=
  ⟨p.deriv_u (bdot _ _) hb s y, p.deriv_v (bdot _ _) hb s y,
    p.deriv_ua (bdot _ _) (adot _ _) hb s y, p.deriv_va (bdot _ _) (adot _ _) hb s y⟩

/-- `Localized p G η T ρ` lists the properties of the seed `p` as an approximate shear with slope
`-G` at the centre, slope bound `η`, time horizon `T` and tolerance `ρ`. It is the conjunction of:

* the profile `p.f` and the cutoff `p.g` are smooth on `ℝ`;
* `p.f 0 = 0` and `p.df 0 = -G` (here `p.df` is the derivative of `p.f`);
* `p.f` is odd and `p.g` is even;
* `p.df x ≤ η` for every `x`;
* for every acceleration `δ` with `|δ| ≤ 1`, pressure amplitude `l ∈ [0, 1]` and time `t ∈ [0, T]`,
  with `b = pathB δ t` and `a = pathA δ t`: `|b| ≤ p.K`; the shear map `p.X b` is a bijection of
  `ℝ × ℝ`; the Hessian quadratic form of the trial pressure `l F(x) g(w)` satisfies
  `l f'(x) g(w) r² + 2 l f(x) g'(w) r z + l F(x) g''(w) z² ≤ (η + ρ) (r² + z²)` for all real
  `x`, `w`, `r`, `z`; and the squared momentum residual `p.residualSq b a δ l` is integrable over
  the label plane `ℝ × ℝ` for Lebesgue measure, with integral at most `ρ`.

No sign condition on `G`, `η`, `T` or `ρ` is part of the definition. -/
def Localized (p : Seed) (G η T ρ : ℝ) : Prop :=
  ContDiff ℝ ∞ p.f ∧ ContDiff ℝ ∞ p.g ∧
  p.f 0 = 0 ∧ p.df 0 = -G ∧ (∀ x, p.f (-x) = -p.f x) ∧ (∀ y, p.g (-y) = p.g y) ∧
  (∀ x, p.df x ≤ η) ∧
  ∀ δ l t : ℝ, |δ| ≤ 1 → 0 ≤ l → l ≤ 1 → 0 ≤ t → t ≤ T →
    |pathB δ t| ≤ p.K ∧ Function.Bijective (p.X (pathB δ t)) ∧
    (∀ x w r z : ℝ, l*p.df x*p.g w*r^2 + 2*(l*p.f x*p.dg w)*r*z +
      l*p.F x*p.ddg w*z^2 ≤ (η+ρ)*(r^2+z^2)) ∧
    Integrable (p.residualSq (pathB δ t) (pathA δ t) δ l) ∧
    (∫ x, p.residualSq (pathB δ t) (pathA δ t) δ l x) ≤ ρ

/-- Existence of arbitrarily accurate approximate shears. Let `G > 0`, `η > 0` and `T ≥ 0`. Then
there is a constant `K ≥ 1`, depending only on `G`, `η`, `T`, such that for every tolerance `ρ > 0`
there is `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` there is a seed `p` with `p.K = K`, `p.ε = ε`
and `Localized p G η T ρ`. The seed is the layer profile of `Profile` with cutoff `w ↦ chi (ε w)`,
where the profile is chosen with `1 + T + T² ≤ K`, and
`ε₀ = min (1/(2K³)) (min (ρ/(2K²)) (ρ/(5200 K²⁴)))`: the second bound controls the pressure Hessian
(`Seed.hessian_top`) and the third the `L²` momentum error (`Seed.energy_bound`). Thus the momentum
error tends to zero as the strip length `1/ε` tends to infinity, with `K` fixed. -/
theorem long_strip {G η T : ℝ} (hG : 0 < G) (hη : 0 < η) (hT : 0 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ρ : ℝ, 0 < ρ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ p : Seed, p.K = K ∧ p.ε = ε ∧ Localized p G η T ρ := by
  obtain ⟨P⟩ := profile_exists hG hη (1 + T + T^2)
  refine ⟨P.K,P.cap,fun ρ hp => ?_⟩
  have hk : 0 < P.K := zero_lt_one.trans_le P.cap
  refine ⟨min (1/(2*P.K^3)) (min (ρ/(2*P.K^2)) (ρ/(5200*P.K^24))),by positivity,
    fun ε ep eu => ?_⟩
  rw [le_min_iff,le_min_iff,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)] at eu
  have sm : ε * P.K^3 ≤ 1/2 := by linarith [eu.1]
  let p := P.scale ε ep sm
  have e : p.K = P.K := rfl
  have d : p.ε = ε := rfl
  have c := centre P.rp G
  have h3 : Continuous p.dddg :=
    (smooth_dddchi.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const
  have two : 2 * p.ε * p.K^2 ≤ ρ := by rw [e,d];linarith [eu.2.1]
  have bound : 5200 * p.ε * p.K^24 ≤ ρ := by rw [e,d];linarith [eu.2.2]
  have xs : ContDiff ℝ ∞ p.f := smooth_deriv (smooth_anti P.rp G)
  have ys : ContDiff ℝ ∞ p.g := smooth_chi.comp (contDiff_const.mul contDiff_id)
  refine ⟨p,rfl,rfl,xs,ys,c.1,c.2,layer_odd P.rp G,?_,P.df_u,?_⟩
  · intro y
    change chi (ε*(-y)) = chi (ε*y)
    rw [mul_neg,chi_even]
  intro δ l t hd hl hu ht h
  have top : 1+T+T^2 ≤ p.K := P.big
  have hb : |pathB δ t| ≤ p.K := by
    rw [pathB,abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg t)]
  have ha : |pathA δ t| ≤ p.K := by
    rw [pathA,abs_mul,abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_right hd ht]
  have hL : |l| ≤ p.K := by rw [abs_of_nonneg hl]; exact hu.trans p.cap
  obtain ⟨int,k⟩ := p.energy_bound h3 hb ha (hd.trans p.cap) hL
  refine ⟨hb,p.bijective hb,?_,int,k.trans bound⟩
  intro x w r z
  exact (p.hessian_top hl hu hη.le P.df_u (fun y => chi_rng (ε*y)) x w r z).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right two _) (by positivity))

end
end BoussinesqWholePlane
