/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-!
# Smooth limits from locally uniformly Cauchy jets

Passage to a smooth limit for a sequence of smooth maps `u i : E → F` on an open subset `s` of
a locally compact real normed space `E`, with values in a real Banach space `F`. If the
sequence and each of its iterated Fréchet derivatives are uniformly Cauchy on every compact
subset of `s`, then the pointwise limit is `C^∞` on `s`, the maps converge to it locally
uniformly on `s`, and their first derivatives converge locally uniformly to its derivative
(`Proof/Frost.lean` applies this with `s` the whole space, `Proof/Fatou.lean` on open `s`).
Local Cauchy estimates on compact sets are sufficient: no candidate limit appears in the
hypotheses, the limit being produced by completeness of `F` through `limUnder`.

## Main definitions

* `localCauchy s u`: `u` is uniformly Cauchy on every compact subset of `s`.
* `jets s u n`: the sequence of `n`-th iterated Fréchet derivatives of `u` is `localCauchy`
  on `s`.
* `lim u`: the pointwise limit of `u`, defined by `limUnder`.

## Main results

* `local_limit`: a `localCauchy` sequence converges locally uniformly on `s` to `lim u`.
* `deriv_lim`: the derivative of `lim u` is the limit of the derivatives.
* `smooth_limit`: `lim u` is `C^∞` on `s`, with locally uniform convergence of `u` and of its
  first derivatives.
-/
namespace BoussinesqWholePlane.Limit
open Set Filter Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- `localCauchy s u` says that the sequence of maps `u i : E → F` is uniformly Cauchy on every
compact subset `K` of `s`: for every entourage, `u i x` and `u j x` are eventually close as
`i, j → ∞`, uniformly in `x ∈ K`. No limit function is mentioned. -/
def localCauchy (s : Set E) (u : ℕ → E → F) :=
  ∀ K ⊆ s, IsCompact K → UniformCauchySeqOn u atTop K

/-- `jets s u n` says that the sequence of `n`-th iterated Fréchet derivatives of `u` is
`localCauchy` on `s`. It is defined by recursion: `jets s u 0` is `localCauchy s u`, and
`jets s u (n + 1)` is `jets s (fun i => fderiv ℝ (u i)) n`, where the derivatives take values in
the space of continuous linear maps `E →L[ℝ] F` with the operator norm. The derivative used is
the full `fderiv` on `E`, not a derivative within `s` (and it is `0` where `u i` is not
differentiable). The target `F` need not be complete here. -/
def jets (s : Set E) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℕ → E → F) : ℕ → Prop
  | 0 => localCauchy s u
  | n+1 => jets s (fun i => fderiv ℝ (u i)) n

/-- The pointwise limit of a sequence of maps `u i : E → F`: `lim u x` is
`limUnder atTop (fun i => u i x)`, which is the limit of `u i x` as `i → ∞` when that limit
exists and an arbitrary point of `F` otherwise. -/
def lim (u : ℕ → E → F) (x : E) := limUnder atTop (fun i => u i x)

variable {s : Set E} {u : ℕ → E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- If `s` is open in the locally compact space `E`, `F` is complete, and `u` is uniformly
Cauchy on every compact subset of `s`, then `u` converges to its pointwise limit `lim u`
locally uniformly on `s`. This is `UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto` on each
compact subset of `s`, combined with `tendstoLocallyUniformlyOn_iff_forall_isCompact`. -/
theorem local_limit (hs : IsOpen s) (h : localCauchy s u) :
    TendstoLocallyUniformlyOn u (lim u) atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hK cK
  have q := h K hK cK
  exact q.tendstoUniformlyOn_of_tendsto (fun x hx =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (q.cauchySeq hx)))

/-- Differentiation commutes with the limit. Let `s` be open, let every `u i` be `C^∞` on `s`,
and let every order of iterated derivative of `u` be uniformly Cauchy on compact subsets of `s`
(`jets s u n` for all `n`; only orders 0 and 1 are used). Then at every `x ∈ s` the limit
`lim u` is Fréchet differentiable, with derivative the pointwise limit of `fderiv ℝ (u i) x`.
This is `hasFDerivAt_of_tendstoLocallyUniformlyOn` specialized to the limits given by
`local_limit`. -/
theorem deriv_lim (hs : IsOpen s) (smooth : ∀ i, ContDiffOn ℝ ∞ (u i) s)
    (h : ∀ n, jets s u n) (x : E) (hx : x ∈ s) :
    HasFDerivAt (lim u) (lim (fun i => fderiv ℝ (u i)) x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn hs
    (local_limit hs (show localCauchy s (fun i => fderiv ℝ (u i)) from h 1))
    ?_ (fun y hy => (local_limit hs (show localCauchy s u from h 0)).tendsto_at hy) hx
  intro i y hy
  exact (((smooth i).differentiableOn (by simp) y hy).differentiableAt
    (hs.mem_nhds hy)).hasFDerivAt

/-- Under the hypotheses of `deriv_lim` (`s` open, every `u i` of class `C^∞` on `s`, and
`jets s u n` for all `n`), the limit `lim u` is of class `C^k` on `s` for every natural
number `k`. Proved by induction on `k` over all Banach target spaces, applying the induction
hypothesis to the sequence of derivatives. -/
theorem finite_order (hs : IsOpen s) (smooth : ∀ i, ContDiffOn ℝ ∞ (u i) s)
    (h : ∀ n, jets s u n) (k : ℕ) : ContDiffOn ℝ k (lim u) s := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (local_limit hs (show localCauchy s u from h 0)).continuousOn
      (Eventually.of_forall (fun i => (smooth i).continuousOn)).frequently
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (deriv_lim hs smooth h x hx).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    apply (ih (u:=fun i => fderiv ℝ (u i)) (fun i =>
      (smooth i).fderiv_of_isOpen hs (by simp)) (fun n => h (n+1))).congr
    exact fun x hx => (deriv_lim hs smooth h x hx).fderiv

/-- Smooth limit theorem. Let `s` be an open subset of a locally compact real normed space `E`,
let `u i : E → F` be `C^∞` on `s` with values in a real Banach space `F`, and suppose that for
every `n` the `n`-th iterated derivatives of `u` are uniformly Cauchy on compact subsets of `s`
(`jets s u n`). Then `lim u` is `C^∞` on `s`, `u i → lim u` locally uniformly on `s`, and
`fderiv ℝ (u i) → fderiv ℝ (lim u)` locally uniformly on `s`. -/
theorem smooth_limit (hs : IsOpen s) (smooth : ∀ i, ContDiffOn ℝ ∞ (u i) s)
    (h : ∀ n, jets s u n) :
    ContDiffOn ℝ ∞ (lim u) s ∧
    TendstoLocallyUniformlyOn u (lim u) atTop s ∧
    TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ (lim u)) atTop s := by
  refine ⟨contDiffOn_infty.mpr (finite_order hs smooth h),
    local_limit hs (show localCauchy s u from h 0),?_⟩
  apply (local_limit hs (show localCauchy s (fun i => fderiv ℝ (u i)) from h 1)).congr_right
  exact fun x hx => (deriv_lim hs smooth h x hx).fderiv.symm

end
end BoussinesqWholePlane.Limit
