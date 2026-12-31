/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Physical

/-! # Stability from a linear differential inequality (Grönwall bootstrap)

This module contains one abstract, purely one-variable comparison statement. A scalar
quantity `e` on `[0, T]` that starts at `0` and satisfies `e' ≤ K e + K ε²` for as long as it
stays below the threshold `1` obeys the Grönwall bound `e(t) ≤ ε² (exp (K t) - 1)` on all of
`[0, T]`, provided this bound is itself below `1` at time `T`. The threshold is removed by a
continuity (first exit time) argument.

In the intended application `e` is the fourth power of a Sobolev error between an exact
solution and the cut-off trial fields of `BoussinesqWholePlane.Proof.Physical`, and `ε²` is the
size of the fourth-power residual integrals bounded in `Flow.all_residuals`. The differential
inequality itself is obtained on paper and is not derived in the library: it is a hypothesis of
the theorem, and no module applies the theorem. The module is supplementary: it is imported only
by `BoussinesqWholePlane.Proof.Overview` and is not used in the proof of the blowup theorem.

## Main results

* `BoussinesqWholePlane.Slow.fourth_stability`: the conditional Grönwall estimate described
  above.
-/

namespace BoussinesqWholePlane.Slow
open Filter Set Topology
noncomputable section

/-- Conditional Grönwall bootstrap. Let `K > 0` and let `e : ℝ → ℝ` be continuous on `[0, T]`
with `e 0 = 0`. Assume that at every `t ∈ [0, T)` at which `e t < 1` the function `e` is
differentiable with `e' t ≤ K * e t + K * ε²`, and that `ε² (exp (K T) - 1) < 1`. Then
`e t ≤ ε² (exp (K t) - 1)` for every `t ∈ [0, T]`; in particular `e < 1` throughout, so the
threshold in the hypothesis is never reached.

No sign condition is imposed on `ε` or `T` (for `T < 0` the conclusion is vacuous). The
statement is abstract: `e` is meant to be the fourth power of the Sobolev error and `K` the
constant of the PDE stability estimate, but that differential inequality is the explicit
hypothesis `diff` here; it is not proved in this library, and no other module uses this theorem. -/
theorem fourth_stability {e : ℝ → ℝ} {K ε T : ℝ}
    (k : 0 < K) (ct : ContinuousOn e (Icc 0 T)) (first : e 0 = 0)
    (diff : ∀ t ∈ Ico (0:ℝ) T, e t < 1 →
      ∃ d, HasDerivAt e d t ∧ d ≤ K * e t + K * ε^2)
    (small : ε^2 * (Real.exp (K*T) - 1) < 1) :
    ∀ t ∈ Icc (0:ℝ) T, e t ≤ ε^2 * (Real.exp (K*t) - 1) := by
  have local_estimate (s : ℝ) (hs : s ∈ Icc 0 T)
      (h : ∀ t ∈ Ico (0:ℝ) s, e t < 1) : e s ≤ ε^2 * (Real.exp (K*s)-1) := by
    have f := le_gronwallBound_of_liminf_deriv_right_le
      (f:=e) (a:=0) (b:=s) (δ:=0) (K:=K) (ε:=K*ε^2)
      (f':=fun t => K*e t + K*ε^2)
      (ct.mono (Icc_subset_Icc_right hs.2)) (by
        intro t ht r hr
        obtain ⟨d,hd,bd⟩ := diff t ⟨ht.1,ht.2.trans_le hs.2⟩ (h t ht)
        have a := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually_lt_const
          (bd.trans_lt hr)
        simpa only [slope,vsub_eq_sub,smul_eq_mul] using a.frequently)
      first.le (fun _ _ => le_rfl) s ⟨hs.1,le_rfl⟩
    simpa only [gronwallBound_of_K_ne_0 k.ne',sub_zero,zero_mul,zero_add,
      mul_div_cancel_left₀ _ k.ne'] using f
  have lt (t : ℝ) (ht : t ∈ Icc 0 T) : e t < 1 := by
    by_contra! h
    let S := {x | x ∈ Icc 0 T ∧ 1 ≤ e x}
    have c : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const ct
    have comp : IsCompact S := isCompact_Icc.of_isClosed_subset c (fun _ h => h.1)
    obtain ⟨s,⟨hs,hb⟩,m⟩ := comp.exists_isLeast ⟨t,ht,h⟩
    have stop (x : ℝ) (hx : x ∈ Ico 0 s) : e x < 1 := by
      by_contra! u
      exact (not_le.mpr hx.2) (m (show x ∈ S from ⟨⟨hx.1,hx.2.le.trans hs.2⟩,u⟩))
    have e' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 k.le)
    linarith [local_estimate s hs stop,mul_le_mul_of_nonneg_left e' (sq_nonneg ε)]
  exact fun t ht => local_estimate t ht fun s hs => lt s ⟨hs.1,hs.2.le.trans ht.2⟩

end
end BoussinesqWholePlane.Slow
