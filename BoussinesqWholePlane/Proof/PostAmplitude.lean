/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.PostMass

/-! # Amplitude and velocity estimates after a return

For a post-return system `w : Returned δ L ρ` (defined in `Proof/Post.lean`) this module controls
the two scalar unknowns `A` and `B` on the normalized time window `[0,3]`. The structure provides
`0 < δ ≤ 1/1000`, `9/10 ≤ L`, `δ² + L² = 1`, `ρ² = L`, `ρ > 0`, initial values `X 0 = -δ`,
`Y 0 = -L`, `A 0 = 0`, `B 0 = 1`, a constant `flux` with `|flux| ≤ δ¹⁶`, and on `[0,3]` the
equations `A' = X B / (δρ)` and `B' = flux · A / (δρ (X² + Y²))`, with `X`, `Y` moving at speed
at most `δ¹⁵ (|X| + |Y|)` in each component. In the normalization of `Proof/Post.lean`, `B` is the
amplitude of the wave divided by its value at the return time (the companion's `B₁`), and `A` is
the companion's rescaled scalar `A₁ = η A / g'`, the coefficient of the wave's contribution to the
velocity gradient in units of the new shear rate.

The conclusion is that `B` stays within `δ¹⁴` of `1` while `A` is the linear function `-t/ρ` of
the clock time `t` up to `δ¹²`: in the companion's words, the temperature amplitude changes very
little while the velocity contribution grows with the new clock. This formalizes the last
estimates of the companion subsection "How the returned wave becomes the next shear" (`local.tex`,
companion page 46): `|A₁| ≤ 9N`, `|B₁ - 1| ≤ 81 δ¹⁵ N`, `N ≤ 2`, `|B₁ - 1| ≤ δ¹⁴`,
`|A₁' + 1/ρ| ≤ 4 δ¹³` and `|A₁ + ζ/ρ| ≤ δ¹²`, where `N = max |B₁|` and `ζ` is the clock time.

## Main results

* `Returned.angle`: a bound `|B| ≤ M` on `[0,3]` gives `|A| ≤ 9M` there.
* `Returned.amplitude`: `|B t - 1| ≤ δ¹⁴`, `|B t| ≤ 2` and `|A t| ≤ 18` on `[0,3]`.
* `Returned.velocity`: `|A t + t/ρ| ≤ δ¹²` on `[0,3]`.

The last two are used in `Proof/PostEntries.lean`.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section

variable {δ L ρ : ℝ}
namespace Returned
variable (w : Returned δ L ρ)

include w
/-- Conditional bound on the scalar `A` of a post-return system `w : Returned δ L ρ`: if
`|B t| ≤ M` for all `t ∈ [0,3]`, with `M ≥ 0`, then `|A t| ≤ 9M` for all `t ∈ [0,3]`. It follows
from `A 0 = 0`, `A' = X B / (δρ)`, `|X| ≤ 2δ` (`Returned.small_error`) and `ρ ≥ 9/10`, which give
`|A'| ≤ 3M`, by the mean value inequality on a window of length `3`. -/
lemma angle {M : ℝ} (u : ∀ t ∈ Icc 0 3, |w.B t| ≤ M) (n : 0 ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 3) : |w.A t| ≤ 9*M := by
  rw [show 9*M=3*(3*M) by ring]
  apply window_variation (by positivity) w.da w.turn _ _ ht
  intro x h
  have p := w.pos
  have r := w.rt
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < δ*ρ),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul (w.small_error _ h) (u _ h) (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right w.rl (by positivity : 0 ≤ δ*M),
    show 0 ≤ δ*M by positivity]

/-- A priori bounds for a post-return system `w : Returned δ L ρ`: for every `t ∈ [0,3]`,
`|B t - 1| ≤ δ¹⁴`, `|B t| ≤ 2` and `|A t| ≤ 18`. The proof is a bootstrap on `M = max |B|` over
`[0,3]`: `Returned.angle` gives `|A| ≤ 9M`, the equation `B' = flux · A / (δρ p)` with
`|flux| ≤ δ¹⁶`, `p = X² + Y² ≥ 1/2` and `B 0 = 1` gives `|B - 1| ≤ 81 δ¹⁵ M`, and `δ ≤ 1/1000`
closes with `M ≤ 2`. -/
lemma amplitude (t : ℝ) (ht : t ∈ Icc 0 3) :
    |w.B t-1| ≤ δ^14 ∧ |w.B t| ≤ 2 ∧ |w.A t| ≤ 18 := by
  have p := w.pos
  have r := w.rt
  have c : ContinuousOn w.B (Icc 0 3) := fun x h => (w.db x h).continuousAt.continuousWithinAt
  obtain ⟨s,hs,u⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 3)) c.abs
  let M := |w.B s|
  have n : 0 ≤ M := abs_nonneg _
  have g := w.angle (fun _ h => u h) n
  have b (x : ℝ) (h : x ∈ Icc 0 3) : |w.B x-1| ≤ 3*(27*δ^15*M) := by
    rw [← w.amp]
    apply variation₃ (by positivity) w.db _ _ h
    intro y hy
    have f := w.lower y hy
    have z : 0 < w.p y := by linarith
    change |w.flux*w.A y/(δ*ρ*w.p y)| ≤ _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < δ*ρ*w.p y),div_le_iff₀ (by positivity)]
    have o := mul_le_mul w.rl f (by norm_num) r.le
    linarith only [mul_le_mul w.err (g _ hy) (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right o (by positivity : 0 ≤ δ^16*M),
      show 0 ≤ δ^16*M by positivity]
  have m : M ≤ 2 := by
    have d : M-1 ≤ |w.B s-1| := by simpa [M] using abs_sub_abs_le_abs_sub (w.B s) 1
    linarith only [b s hs,d,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le w.small 15) n]
  have v : 3*(27*δ^15*M) ≤ δ^14 := by
    linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ δ^15),
      mul_le_mul_of_nonneg_right w.small (by positivity : 0 ≤ δ^14),
      show 0 ≤ δ^14 by positivity]
  exact ⟨(b _ ht).trans v,(u ht).trans m,by linarith only [g _ ht,m]⟩

/-- For a post-return system `w : Returned δ L ρ` and every `t ∈ [0,3]`, `|A t + t/ρ| ≤ δ¹²`:
the scalar `A` is the linear function `-t/ρ` of the clock time up to `δ¹²`. This holds because
`A 0 = 0` and `A' + 1/ρ = ((X + δ) B - δ (B - 1)) / (δρ)` has absolute value at most `4 δ¹³` on
`[0,3]`, by `Returned.pair_change` and `Returned.amplitude`. -/
lemma velocity (t : ℝ) (ht : t ∈ Icc 0 3) :
    |w.A t+t/ρ| ≤ δ^12 := by
  have p := w.pos
  have r := w.rt
  have a (x : ℝ) (h : x ∈ Icc 0 3) :
      |w.X x*w.B x/(δ*ρ)+1/ρ| ≤ 4*δ^13 := by
    have g : w.X x*w.B x/(δ*ρ)+1/ρ =
        ((w.X x+δ)*w.B x-δ*(w.B x-1))/(δ*ρ) := by field_simp; ring
    rw [g,abs_div,abs_of_pos (by positivity : 0 < δ*ρ),div_le_iff₀ (by positivity)]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos p]
    obtain ⟨b,c,_⟩ := w.amplitude _ h
    linarith only [mul_le_mul (w.pair_change _ h).1 c (abs_nonneg _) (by positivity),
      mul_le_mul w.du b (abs_nonneg _) zero_le_one,
      mul_le_mul_of_nonneg_left w.rl (by positivity : 0 ≤ δ^14),
      show 0 ≤ δ^14 by positivity]
  apply (window_variation (by positivity : 0 ≤ 4*δ^13)
    (fun x h => (w.da x h).fun_add ((hasDerivAt_id' x).div_const ρ))
    (by simp [w.turn]) a t ht).trans
  linarith only [mul_le_mul_of_nonneg_right w.small (by positivity : 0 ≤ δ^12),
    show 0 ≤ δ^12 by positivity]

end Returned

end
end BoussinesqWholePlane.Return
