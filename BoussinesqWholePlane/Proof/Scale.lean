/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Layer

/-! # Choosing a profile and its scale

The transition layer of `Proof/Profile.lean` has primitive `anti G r x = -G r √(x² + r²) χ(x)`,
profile `layer G r = (anti G r)'` and slope `slopeLayer G r = (layer G r)'`, where `χ` is the fixed
even bump `chi` of `Proof/Bump.lean` (equal to `1` for `|x| ≤ 1/2` and to `0` for `|x| ≥ 1`). For
`r > 0` the slope is `-G` at the centre and, by `curvature`, at most `4 G r M` everywhere when
`G > 0` and `r ≤ 1`, with `M ≥ 1` a bound for the first two derivatives of `χ`. This module fixes
the width `r` so that the slope is at most a prescribed `η > 0`, collects all bounds in one constant
`K`, and then stretches the cutoff in the tangential variable to `w ↦ χ(ε w)` to obtain
the data `Seed` of the compact shear of `Proof/Seed.lean`.

The module is supplementary: it belongs to the study of the shear localization reachable only
through `Proof/Overview.lean`, and is used in `long_strip` of `Proof/Localization.lean`.

## Main definitions

* `Profile G η A`: a width `r > 0` and a constant `K ≥ max 1 A` bounding the layer of gain `G`, its
  primitive, its slope and three derivatives of `χ`, with the slope at most `η` from above.
* `Profile.scale`: the `Seed` with reciprocal length `ε` built from a profile.

## Main results

* `profile_exists`: for `G > 0`, `η > 0` and every real `A` a `Profile G η A` exists.
-/

namespace BoussinesqWholePlane
open Set Filter Topology ContDiff
noncomputable section

/-- A choice of width and of one bounding constant for the transition layer of gain `G`: a width
`r > 0` and a constant `K ≥ max 1 A` such that the layer profile `layer G r`, its primitive
`anti G r`, its derivative `slopeLayer G r` and the first three derivatives of the bump `chi` are
all bounded by `K` in absolute value on `ℝ`, and such that the slope `slopeLayer G r` is at most
`η` everywhere (a one-sided bound; the slope equals `-G` at the centre when `r > 0`). The
parameter `A` is a lower bound for `K` chosen by the user; no sign conditions on `G`, `η`, `A` are
part of the structure. This is `BoussinesqWholePlane.Profile`; it is unrelated to the
proposition `BoussinesqWholePlane.Fiber.Profile` of `Proof/Tone.lean`. -/
structure Profile (G η A : ℝ) where
  /-- The width of the layer, the parameter `r` of `rad r x = √(x² + r²)`. -/
  r : ℝ
  /-- The common bound for the layer, its primitive, its slope and the derivatives of `chi`. -/
  K : ℝ
  /-- The width is positive. -/
  rp : 0 < r
  /-- The constant satisfies `K ≥ 1`. -/
  cap : 1 ≤ K
  /-- The constant is at least the prescribed lower bound `A`. -/
  big : A ≤ K
  /-- The layer profile satisfies `|layer G r s| ≤ K` for all real `s`. -/
  f_b : ∀ s, |layer G r s| ≤ K
  /-- The primitive of the layer satisfies `|anti G r s| ≤ K` for all real `s`. -/
  F_b : ∀ s, |anti G r s| ≤ K
  /-- The slope of the layer satisfies `|slopeLayer G r s| ≤ K` for all real `s`. -/
  df_b : ∀ s, |slopeLayer G r s| ≤ K
  /-- The slope of the layer is at most `η` at every real `s` (upper bound only). -/
  df_u : ∀ s, slopeLayer G r s ≤ η
  /-- The first derivative of the bump satisfies `|χ'(s)| ≤ K` for all real `s`. -/
  c1 : ∀ s, |dchi s| ≤ K
  /-- The second derivative of the bump satisfies `|χ''(s)| ≤ K` for all real `s`. -/
  c2 : ∀ s, |ddchi s| ≤ K
  /-- The third derivative of the bump satisfies `|χ'''(s)| ≤ K` for all real `s`. -/
  c3 : ∀ s, |dddchi s| ≤ K

/-- For every gain `G > 0`, slope tolerance `η > 0` and real `A` there is a `Profile G η A`. With
`M ≥ 1` a common bound for the first three derivatives of `chi`, the proof takes the width
`r = min 1 (η / (4 G M))`, for which `curvature` gives `slopeLayer G r ≤ 4 G r M ≤ η`, and the
constant `K = max A (1 + M + 2G + G r (1 + 2M) + η)`. Used in `long_strip` with
`A = 1 + T + T²`. -/
theorem profile_exists {G η : ℝ} (hG : 0 < G) (hp : 0 < η) (A : ℝ) :
    Nonempty (Profile G η A) := by
  obtain ⟨M,hm,hd,he,hf⟩ := chi_bounds
  have m : 0 < M := zero_lt_one.trans_le hm
  let r := min 1 (η/(4*G*M))
  have rp : 0 < r := by unfold r; positivity
  have ru : r ≤ 1 := min_le_left _ _
  have hsmall : 4*G*r*M ≤ η := by
    have t : r ≤ η/(4*G*M) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 4*G*M)).mp t]
  let K := max A (1+M+2*G+G*r*(1+2*M)+η)
  have b : 1+M+2*G+G*r*(1+2*M)+η ≤ K := le_max_right _ _
  have t : 0 ≤ G*r*(1+2*M) := by positivity
  have km : M ≤ K := by linarith
  refine ⟨⟨r,K,rp,hm.trans km,le_max_left _ _,?_,?_,?_,?_,
    fun x => (hd x).trans km,fun x => (he x).trans km,fun x => (hf x).trans km⟩⟩
  · intro s
    refine (layer_bounds rp ru hG s).2.trans ?_
    have q : G*r*(1+2*|dchi s|) ≤ G*r*(1+2*M) := by gcongr; exact hd _
    linarith
  · intro s
    exact (layer_bounds rp ru hG s).1.trans (by linarith)
  · intro s
    obtain ⟨j,k⟩ := curvature rp ru hG hm hd he s
    rw [abs_le]
    constructor <;> linarith
  · exact fun s => (curvature rp ru hG hm hd he s).2.trans hsmall

namespace Profile
variable {G η A : ℝ} (P : Profile G η A)
  (ε : ℝ)

/-- The data `Seed` of the compact shear obtained from a profile `P : Profile G η A` and a
reciprocal length `ε`, under the hypotheses `0 < ε` and `ε K³ ≤ 1/2` with `K = P.K`. The normal
profile is `f = layer G P.r` with primitive `F = anti G P.r` and derivative `df = slopeLayer G P.r`;
the tangential cutoff is `g w = χ(ε w)` with derivatives `χ′(ε w) ε`, `χ″(ε w) ε²` and
`χ‴(ε w) ε³`. The constant of the seed is `K` and its reciprocal length is `ε`. The proof fields
check that `F`, `f`, `df`, `g` are bounded by `K` and `dg`, `ddg`, `dddg` by `ε K` (using `ε ≤ 1`),
that `F` and `f` vanish for `|s| ≥ 1`, that `g` and its three derivatives vanish for `ε |w| ≥ 1`,
and that `g = 1` with vanishing derivatives for `ε |w| ≤ 1/2`. -/
def scale (ep : 0 < ε) (sm : ε * P.K^3 ≤ 1/2) : Seed where
  ε := ε
  K := P.K
  eps := ep
  cap := P.cap
  small := sm
  F := anti G P.r
  f := layer G P.r
  df := slopeLayer G P.r
  g := fun w => chi (ε*w)
  dg := fun w => dchi (ε*w)*ε
  ddg := fun w => ddchi (ε*w)*ε^2
  dddg := fun w => dddchi (ε*w)*ε^3
  prim := smooth_jet (smooth_anti P.rp G)
  prof := ⟨smooth_jet (smooth_deriv (smooth_anti P.rp G)),P.f_b,P.df_b⟩
  cut := by
    refine ⟨fun w => ?_,fun w => ?_,fun w => ?_⟩
    · have h := (smooth_jet smooth_chi (ε*w)).comp w ((hasDerivAt_id' w).const_mul ε)
      rw [mul_one] at h
      exact h
    · rw [abs_of_nonneg (chi_rng _).1]
      exact (chi_rng _).2.trans P.cap
    · rw [abs_mul,abs_of_pos ep,mul_comm]
      exact mul_le_mul_of_nonneg_left (P.c1 _) ep.le
  cut2 := by
    intro w
    have h := ((smooth_jet smooth_dchi (ε*w)).comp w
      ((hasDerivAt_id' w).const_mul ε)).mul_const ε
    simpa [ddchi,Function.comp,pow_two,mul_assoc] using h
  cut3 := by
    intro w
    have h := ((smooth_jet smooth_ddchi (ε*w)).comp w
      ((hasDerivAt_id' w).const_mul ε)).mul_const (ε^2)
    convert h using 1
    · rfl
    unfold dddchi
    ring
  prim_b := P.F_b
  cut2_b := by
    intro w
    have h : ε ≤ 1 := by nlinarith [one_le_pow₀ P.cap (n:=3)]
    rw [abs_mul,abs_pow,abs_of_pos ep,mul_comm]
    exact mul_le_mul (by nlinarith : ε^2 ≤ ε) (P.c2 _) (abs_nonneg _) ep.le
  cut3_b := by
    intro w
    have h : ε ≤ 1 := by nlinarith [one_le_pow₀ P.cap (n:=3)]
    have h' : ε^3 ≤ ε := by nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr h)]
    rw [abs_mul,abs_pow,abs_of_pos ep,mul_comm]
    exact mul_le_mul h' (P.c3 _) (abs_nonneg _) ep.le
  prof_out := fun _ h => ⟨(layer_out P.rp G h).1,(layer_out P.rp G h).2.1⟩
  cut_out := by
    intro w h
    rw [← abs_of_pos ep,← abs_mul] at h
    obtain ⟨a,b,c,d⟩ := chi_out h
    simp [a,b,c,d]
  cut_in := by
    intro w h
    rw [← abs_of_pos ep,← abs_mul] at h
    obtain ⟨a,b,c,d⟩ := chi_in h
    simp [a,b,c,d]

end Profile
end
end BoussinesqWholePlane
