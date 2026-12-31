/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarMode

/-!
# The size of the endpoint correction by variation of the integrating factor

Two elementary real-variable estimates for a function `j` on `[0, T]` whose logarithmic
derivative is bounded: if `j' = J` and `|J| ≤ K * j` on `[0, T]`, then `j` oscillates by at most
`K * ∫₀ᵀ j`, and consequently every value of `j` is controlled by its mean,
`T * j t ≤ (1 + T * K) * ∫₀ᵀ j`.

In the proof, `j` is the integrating factor of the scalar transverse equation (`Mode.j`) and the
endpoint correction (`Mode.offset`) is an integral against `j` divided by `∫₀ᵀ j`. The density
bound controls this normalized weight without a separate quantitative lower bound for `∫₀ᵀ j`;
it is applied in `Weight.offset_bound` (module `ScalarOffset`).

## Main results

* `factor_oscillation`: `j t ≤ j s + K * ∫₀ᵀ j` for all `s, t ∈ [0, T]`.
* `factor_density`: `T * j t ≤ (1 + T * K) * ∫₀ᵀ j` for all `t ∈ [0, T]`.

Companion: subsection "Bounding the endpoint adjustment" (page 28), where these are the
inequality `j(t) ≤ j(s) + K₀ I(S)` and the displayed density estimate `S j(t) ≤ (1 + S K₀) I(S)`.
-/
namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}

/-- Oscillation of a function with bounded logarithmic slope. Let `0 < T`, let `j` and `J` be
continuous on `ℝ`, with `j' = J` at every point of `[0, T]` and `|J s| ≤ K * j s` for
`s ∈ [0, T]`. Then for all `s, t ∈ [0, T]` (in either order)
`j t ≤ j s + K * ∫₀ᵀ j`. No sign condition on `K` or `j` is assumed. -/
lemma factor_oscillation {j J : ℝ → ℝ} (hp : 0 < T)
    (cj : Continuous j) (cJ : Continuous J)
    (dj : ∀ s ∈ Icc 0 T, HasDerivAt j (J s) s)
    (slope : ∀ s ∈ Icc 0 T, |J s| ≤ K*j s)
    (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    j t ≤ j s + K * ∫ r in (0:ℝ)..T, j r := by
  have main (a b : ℝ) (h : 0 ≤ a) (ab : a ≤ b) (k : b ≤ T) :
      |j b-j a| ≤ K * ∫ r in (0:ℝ)..T, j r := by
    rw [←integral_eq_sub_of_hasDerivAt
      (f':=J) (f:=j) (a:=a) (b:=b)
      (by rw [uIcc_of_le ab]; exact fun x i => dj x ⟨h.trans i.1,i.2.trans k⟩)
      (cJ.intervalIntegrable _ _)]
    apply (intervalIntegral.abs_integral_le_integral_abs ab).trans
    apply (integral_mono_interval h ab k
      (ae_restrict_of_forall_mem measurableSet_Ioc
        (fun x _ => abs_nonneg (J x))) (cJ.abs.intervalIntegrable _ _)).trans
    rw [←intervalIntegral.integral_const_mul]
    exact integral_mono_on hp.le (cJ.abs.intervalIntegrable _ _)
      ((continuous_const.mul cj).intervalIntegrable _ _) slope
  rcases le_total s t with k|k
  · exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (main _ _ hs.1 k ht.2))
  · have v := main _ _ ht.1 k hs.2
    rw [abs_sub_comm] at v
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans v)

/-- Pointwise values are controlled by the mean. Let `0 < T`, let `j` and `J` be continuous on
`ℝ`, with `j' = J` at every point of `[0, T]` and `|J s| ≤ K * j s` for `s ∈ [0, T]`. Then for
every `t ∈ [0, T]`, `T * j t ≤ (1 + T * K) * ∫₀ᵀ j`; this is `factor_oscillation` integrated
in `s` over `[0, T]`. Applied to the integrating factor `Mode.j` in `Weight.offset_bound`, it
bounds the normalized weight `j t / ∫₀ᵀ j` in the endpoint correction. -/
theorem factor_density {j J : ℝ → ℝ} (hp : 0 < T)
    (cj : Continuous j) (cJ : Continuous J)
    (dj : ∀ s ∈ Icc 0 T, HasDerivAt j (J s) s)
    (slope : ∀ s ∈ Icc 0 T, |J s| ≤ K*j s)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    T*j t ≤ (1+T*K) * ∫ r in (0:ℝ)..T, j r := by
  have e := integral_mono_on (μ:=volume) hp.le (continuous_const.intervalIntegrable _ _)
    ((cj.add continuous_const).intervalIntegrable _ _)
    (fun s hs => factor_oscillation hp cj cJ dj slope s t hs ht)
  simp only [Pi.add_apply, intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  rw [integral_add (cj.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  linarith only [e]

end
end BoussinesqWholePlane.Transverse
