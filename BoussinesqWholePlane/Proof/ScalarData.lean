/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarPositive
import BoussinesqWholePlane.Proof.ScalarDomain

/-!
# Admissibility of the two endpoint data

`Positive T L` (from `ScalarPositive`) records elementary hypotheses on the coefficients `p`, `q`
of the transverse scalar operator `y ↦ (p y')' - q y` on `[0, T]` and on a positive homogeneous
solution `b` with flux `u = p b'`, `u 0 = 0`, all controlled by one constant `L ≥ 1`. This module
converts them into the hypotheses of the weighted two-endpoint theory (`Coefficients`, `Weight`
and `regular`, see `ScalarBoundary`, `ScalarWeight`, `ScalarOffset`), all with the single
comparison constant `K₀ = 3 L⁴`, and packages the result as a `Datum T (3 L⁴) true`, the input of
the two-endpoint (Dirichlet) problem `y 0 = y T = 0`.

## Main definitions

* `Positive.constant`: the comparison constant `3 L⁴`.
* `Positive.coeff`: the coefficient triple `(-q, p', p)` as continuous functions on `[0, T]`.
* `Positive.Admissible`: the conditions on a weight `w` (continuous, positive, almost increasing,
  `w / b` almost decreasing, with factor `L`) under which it may be used with `d : Positive T L`.
* `Positive.two_ends`: the two-endpoint `Datum` built from `d` and an admissible weight.

## Main results

* `Positive.slope`, `Positive.reg`: `|j'| ≤ 3 L⁴ j` on `[0, T]` for `j = 1 / (p b²)`.
* `Positive.coef`: `|q| ≤ 3 L⁴` and `|p'| ≤ 3 L⁴` on `[0, T]`.
* `Positive.Admissible.weight`: an admissible weight satisfies `Weight` with constant `3 L⁴`.

Companion: the choice `K₀ = 3 Λ⁴` and the bound `|j'| ≤ K₀ j` at the start of the subsection
"Bounding the endpoint adjustment" (Whole-plane-Boussinesq.pdf, p. 28), where `L` is `Λ`, `T` is
`S`, `b` is `B` and `w` is `λ`. The datum `Positive.two_ends` is used in `Extent` with the weight
`N + e b` (`floor_ok` there), the companion's `λ = σ + η B`.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
variable {m : Mode T} {A : ℝ}
open ContinuousLinearMap Endpoint
open scoped ContDiff
variable {L : ℝ}
namespace Positive
variable (d : Positive T L)

/-- The comparison constant `3 L⁴` (the companion's `K₀ = 3 Λ⁴`) with which data
`d : Positive T L` satisfy all hypotheses of the weighted scalar estimates. -/
def constant (L : ℝ) := 3*L^4

include d in
/-- For data `d : Positive T L` (only `1 ≤ L` is used), `L³ ≤ 3 L⁴`. -/
lemma cube : L^3 ≤ constant L := by
  unfold constant
  linarith [pow_le_pow_right₀ d.one (by decide : 3 ≤ 4),pow_nonneg d.lp.le 4]

include d in
/-- For data `d : Positive T L` (only `1 ≤ L` is used), `L ≤ 3 L⁴`. -/
lemma large : L ≤ constant L :=
  (le_self_pow₀ d.one (by norm_num : 3≠0)).trans d.cube

/-- Logarithmic slope of the integrating factor: for `d : Positive T L` and `t ∈ [0, T]`, the
derivative `d.derivJ t = -(p' b² + 2 u b) j²` of `j = 1 / (p b²)` satisfies `|j'(t)| ≤ 3 L⁴ j(t)`.
It uses `|p'| ≤ L`, `|u| ≤ L³ b` (`Positive.bound_u`) and `1 ≤ L p`. -/
lemma slope (t : ℝ) (ht : t ∈ Icc 0 T) :
    |d.derivJ t| ≤ constant L * d.data.j t := by
  have l := d.lp
  have k := d.hb t
  have r := d.hp t
  have j := d.data.jp t ht
  have a : |d.dp t*d.b t^2+2*d.u t*d.b t| ≤ 3*L^3*d.b t^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos k,abs_of_nonneg (sq_nonneg (d.b t)),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have s := (d.change _ ht).trans (le_self_pow₀ d.one (by norm_num : 3≠0))
    linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg (d.b t)),
      mul_le_mul_of_nonneg_right (d.bound_u _ ht) k.le]
  have b : d.b t^2 * d.data.j t ≤ L := by
    change d.b t^2 * (1/(d.p t*d.b t^2)) ≤ L
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (d.lower _ ht) (sq_nonneg (d.b t))]
  rw [derivJ,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (d.data.j t))]
  apply (mul_le_mul_of_nonneg_right a (sq_nonneg _)).trans
  unfold constant
  linarith only [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 3*L^3*d.data.j t)]

/-- For `d : Positive T L`, the integrating factor `j = 1 / (p b²)` of the mode `d.data` is
`regular` with constant `3 L⁴`: the function `d.derivJ`, continuous on `ℝ`, is the derivative of
`j` at every point of `[0, T]` and satisfies `|d.derivJ| ≤ 3 L⁴ j` there. This is the extra
hypothesis (field `extra` of `Datum`) of the two-endpoint problem. -/
lemma reg : regular d.data (constant L) :=
  ⟨d.derivJ,d.continuousJ,d.derivativeJ,d.slope⟩

/-- The coefficient triple `(-q, p', p)` of `d : Positive T L`, each entry restricted to a
continuous function on `[0, T]` (`p'` is the field `d.dp`). Paired with the jet `(y, y', y'')` it
gives the operator `-q y + p' y' + p y'' = (p y')' - q y`. -/
def coeff : Jet T := ![⟨_,d.cq.neg.continuousOn.domRestrict⟩,
  ⟨_,d.cd.continuousOn.domRestrict⟩,⟨_,d.cp.continuousOn.domRestrict⟩]

/-- For `d : Positive T L`, the mode `d.data` satisfies `Coefficients` with constant `3 L⁴`: on
`[0, T]`, `|q| ≤ 3 L⁴`, and `p` is differentiable with `|p'| ≤ 3 L⁴`. -/
lemma coef : Coefficients d.data (constant L) :=
  ⟨fun _ ht => (d.potential _ ht).trans d.large, fun _ ht =>
    ⟨_,d.deriv _ ht,(d.change _ ht).trans d.large⟩⟩

/-- `d.Admissible w`, for `d : Positive T L`, says that the function `w : ℝ → ℝ` can serve as the
weight of the two-endpoint problem for `d`: it is continuous on `ℝ`, positive on `[0, T]`, almost
increasing on `[0, T]` and `w / b` is almost decreasing there, both up to the factor `L`. Unlike
`Weight`, it only contains the conditions that involve `w`; the others follow from `d`. -/
structure Admissible (w : ℝ → ℝ) : Prop where
  /-- The weight `w` is continuous on all of `ℝ`. -/
  cw : Continuous w
  /-- The weight is positive on `[0, T]`. -/
  pos : ∀ t ∈ Icc 0 T, 0 < w t
  /-- The weight is almost increasing: `w s ≤ L * w t` for `0 ≤ s ≤ t ≤ T`. -/
  inc : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → w s ≤ L*w t
  /-- The quotient `w / b` is almost decreasing: `b t * w s ≤ L * (b s * w t)` for
  `0 ≤ t ≤ s ≤ T`, where `b = d.b` is the homogeneous solution. -/
  ratio : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, t ≤ s → d.b t*w s ≤ L*(d.b s*w t)

variable {d}

/-- The `Gauge` on `[0, T]` of an admissible weight `w` for `d : Positive T L`: the restriction
of `w` to a continuous function on `[0, T]`, together with its positivity there. -/
def Admissible.gauge (g : d.Admissible w) : Gauge T :=
  ⟨⟨_,g.cw.continuousOn.domRestrict⟩,fun t => g.pos _ t.property⟩

/-- If `w` is an admissible weight for `d : Positive T L`, then the mode `d.data` and the weight
`Endpoint.extend d.time g.gauge.w` (the restriction of `w` to `[0, T]`, extended to `ℝ` by its
endpoint values, hence equal to `w` on `[0, T]`) satisfy the comparison hypotheses `Weight` with
constant `3 L⁴`: `1 ≤ 3 L⁴` and, on `[0, T]`, `w ≥ 0`, `1 ≤ 3 L⁴ p`, `|u| ≤ 3 L⁴ b`, with `b` and
`w` almost increasing and `w / b` almost decreasing up to the factor `3 L⁴`. -/
lemma Admissible.weight (g : d.Admissible w) :
    Weight d.data (constant L) (Endpoint.extend d.time g.gauge.w) := by
  have v (t : ℝ) (ht : t ∈ Icc 0 T) : Endpoint.extend d.time g.gauge.w t=w t :=
    Endpoint.extend_eq d.time _ _ ht
  refine ⟨d.one.trans d.large,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [v _ ht]; exact (g.pos _ ht).le
  · exact fun t ht => (d.lower _ ht).trans
      (mul_le_mul_of_nonneg_right d.large (d.hp _).le)
  · exact fun t ht => (d.bound_u _ ht).trans
      (mul_le_mul_of_nonneg_right d.cube (d.hb _).le)
  · exact fun s hs t ht st => (d.compare _ hs _ ht st).trans
      (mul_le_mul_of_nonneg_right d.large (d.hb _).le)
  · intro s hs t ht st
    rw [v _ hs,v _ ht]
    exact (g.inc _ hs _ ht st).trans (mul_le_mul_of_nonneg_right d.large (g.pos _ ht).le)
  · intro s hs t ht st
    rw [v _ hs,v _ ht]
    exact (g.ratio _ hs _ ht st).trans
      (mul_le_mul_of_nonneg_right d.large (mul_nonneg (d.hb _).le (g.pos _ ht).le))

/-- The two-endpoint datum of `d : Positive T L` with an admissible weight `w`: the
`Datum T (3 L⁴) true` (boundary conditions `y 0 = y T = 0`) with mode `d.data`, coefficient triple
`d.coeff = (-q, p', p)` and gauge `w` restricted to `[0, T]`; its hypotheses are supplied by
`Positive.coef`, `Admissible.weight` and `Positive.reg`. -/
def two_ends (g : d.Admissible w) : Datum T (constant L) true :=
  ⟨d.data,d.coeff,g.gauge,fun _ => rfl,fun _ => rfl,fun s => d.deriv _ s.property,
    d.coef,g.weight,d.reg⟩

end Positive

end
end BoussinesqWholePlane.Transverse
