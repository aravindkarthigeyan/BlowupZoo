/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Profile

/-! # Curvature bounds in a transition layer

Pointwise bounds for the one-dimensional layer profile of `Proof/Profile.lean`. With
`rad r x = √(x² + r²)` and the fixed even cutoff `chi` (equal to `1` near `0`, vanishing for
`|x| ≥ 1`, values in `[0,1]`), the profile is built from the primitive
`anti G r x = -(G r) · rad r x · chi x`, its derivative `layer G r` and its second derivative
`slopeLayer G r`. Here `G > 0` is the amplitude and `0 < r ≤ 1` the smoothing radius of the corner
of `|x|`.

The point is that the slope `slopeLayer G r` is bounded below by `-(G + 4GrM) ≥ -(G + 4GM)`,
uniformly in `0 < r ≤ 1`, but bounded above by `4GrM`, a multiple of `r`; so its positive part is
small when `r` is small. Both theorems are used only by `profile_exists` in `Proof/Scale.lean`,
which chooses `r = min 1 (η / (4GM))` so that the upper bound is at most a prescribed `η > 0`.

## Main results

* `curvature`: `-(G + 4GrM) ≤ slopeLayer G r x ≤ 4GrM` for all `x`, where `M ≥ 1` bounds
  `|chi'|` and `|chi''|`.
* `layer_bounds`: `|anti G r x| ≤ 2G` and `|layer G r x| ≤ G r (1 + 2|chi' x|)` for all `x`.
-/

namespace BoussinesqWholePlane
open Set Filter Topology ContDiff
noncomputable section

/-- For real numbers with `x ≤ 1` and `0 ≤ y ≤ 1`, the product satisfies `x * y ≤ 1`. -/
private theorem unit_prod {x y : ℝ} (a : x ≤ 1) (b : 0 ≤ y) (c : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_mul a c b zero_le_one).trans_eq (one_mul _)

/-- Two-sided bound on the slope of the layer profile. Let `0 < r ≤ 1`, `0 < G`, and let `M ≥ 1`
bound the first two derivatives of the cutoff, `|dchi x| ≤ M` and `|ddchi x| ≤ M` for all `x`.
Then for every real `x`,
`-(G + 4 G r M) ≤ slopeLayer G r x ≤ 4 G r M`,
where `slopeLayer G r` is the second derivative of `anti G r x = -(G r) √(x² + r²) chi x`, i.e.
`-(G r) (r²/ρ³ · chi + 2 (x/ρ) · chi' + ρ · chi'')` with `ρ = √(x² + r²)`, `chi' = dchi` and
`chi'' = ddchi`. Since `r ≤ 1` the lower bound is at least `-(G + 4 G M)`, while the upper bound
is proportional to `r`; this is what lets `profile_exists` make the slope at most any prescribed
`η > 0` by shrinking `r`. -/
theorem curvature {r G M : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hg : 0 < G)
    (hm : 1 ≤ M) (hd : ∀ x, |dchi x| ≤ M) (he : ∀ x, |ddchi x| ≤ M) (x : ℝ) :
    -(G + 4*G*r*M) ≤ slopeLayer G r x ∧ slopeLayer G r x ≤ 4*G*r*M := by
  have mp : 0 < M := zero_lt_one.trans_le hm
  by_cases hx : 1 ≤ |x|
  · rw [(layer_out hr G hx).2.2]
    exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩
  have hp := rad_p hr x
  have hx' : |x| ≤ rad r x := Real.abs_le_sqrt (by nlinarith [sq_nonneg r])
  have hrx : r ≤ rad r x := by
    exact (le_abs_self r).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg x]))
  have up : rad r x ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    nlinarith [sq_abs x,abs_nonneg x]
  have dc : |2*(x/rad r x)*dchi x| ≤ 2*M := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (by linarith [(div_le_one hp).mpr hx']) (hd x) (abs_nonneg _) (by norm_num)
  have ec : |rad r x*ddchi x| ≤ 2*M := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul up (he x) (abs_nonneg _) (by norm_num)
  have tr := (abs_add_le _ _).trans (add_le_add dc ec)
  have ce := chi_rng x
  have low : 0 ≤ G*r*(r^2/(rad r x)^3*chi x) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) ce.1)
  have high : G*r*(r^2/(rad r x)^3*chi x) ≤ G := by
    calc
      _ = G * (r^3/(rad r x)^3 * chi x) := by ring
      _ ≤ G*1 := by
        apply mul_le_mul_of_nonneg_left _ hg.le
        exact unit_prod ((div_le_one (by positivity)).mpr
          (pow_le_pow_left₀ hr.le hrx 3)) ce.1 ce.2
      _ = _ := mul_one _
  have st := abs_le.mp tr
  rw [slope_eval hr]
  constructor <;> linarith [mul_le_mul_of_nonneg_left st.1 (mul_pos hg hr).le,
    mul_le_mul_of_nonneg_left st.2 (mul_pos hg hr).le]

/-- Sup bounds on the layer profile and its primitive. For `0 < r ≤ 1`, `0 < G` and every real
`x`, the primitive `anti G r x = -(G r) √(x² + r²) chi x` satisfies `|anti G r x| ≤ 2 G`, and its
derivative `layer G r x = -(G r) ((x/ρ) chi x + ρ chi' x)`, `ρ = √(x² + r²)`, `chi' = dchi`,
satisfies `|layer G r x| ≤ G r (1 + 2 |dchi x|)`. Both functions vanish for `|x| ≥ 1`; on
`|x| < 1` one uses `ρ ≤ 2`, `|x| ≤ ρ` and `0 ≤ chi ≤ 1`. -/
theorem layer_bounds {r G : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hg : 0 < G) (x : ℝ) :
    |anti G r x| ≤ 2*G ∧ |layer G r x| ≤ G*r*(1+2*|dchi x|) := by
  by_cases hx : 1 ≤ |x|
  · obtain ⟨a,b,_⟩ := layer_out hr G hx
    rw [a,b,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hp := rad_p hr x
  have hx' : |x| ≤ rad r x := Real.abs_le_sqrt (by nlinarith [sq_nonneg r])
  have up : rad r x ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    nlinarith [sq_abs x,abs_nonneg x]
  have ce := chi_rng x
  unfold anti
  rw [layer_eval hr,abs_mul,abs_mul _ (x/rad r x*chi x+_),abs_neg, abs_of_pos (mul_pos hg hr)]
  constructor
  · rw [abs_mul,abs_of_pos hp,abs_of_nonneg ce.1]
    calc
      _ ≤ G*1*(2*1) := by have := ce.1; gcongr; exact ce.2
      _ = _ := by ring
  · apply mul_le_mul_of_nonneg_left _ (mul_pos hg hr).le
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hp,abs_of_nonneg ce.1]
    exact add_le_add (unit_prod ((div_le_one hp).mpr hx') ce.1 ce.2)
      (mul_le_mul_of_nonneg_right up (abs_nonneg _))

end
end BoussinesqWholePlane
