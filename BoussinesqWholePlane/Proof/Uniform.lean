/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Slow

/-!
# Uniform support and volume bounds for the sheets

A two-scale profile is a function `f (ε, t, x, X)` on `Box = ℝ × ℝ × Pt × Pt` (`Pt = ℝ × ℝ` with the
sup norm): modulation parameter `ε`, time `t`, fast variable `x` and slow variable `X`. It is
evaluated on the physical sheet `X = ε x` through `Slow.eval ε t x = (ε, t, x, ε • x)`. For a
profile that is `Nice L` with `L > 0` (smooth, `L`-periodic in both coordinates of `x`, vanishing
for `‖X‖ > 1`) and `Frozen T` (vanishing at `ε = 0` for `t ∈ [0, T]`), this module proves the
pointwise bound `|f| ≤ C ε` uniformly in `ε ∈ [0, 1]`, `t ∈ [0, T]`, `x` and `X`, and records that
for `ε > 0` the function `x ↦ f (eval ε t x)` vanishes outside the square `[-1/ε, 1/ε]²`, whose
area is `4/ε²`. These are the inputs of the fourth-power integral estimate `Slow.fourth_power` in
`Proof/Fourth.lean`.

## Main definitions

* `sheet`: the compact parameter set `[0, 1] × [0, T] × [0, L]² × {‖X‖ ≤ 1}`.
* `rectangle`: the square `[-1/ε, 1/ε]²` of fast variables.

## Main results

* `uniform`: `|f (ε, t, x, X)| ≤ C ε` for `ε ∈ [0, 1]`, `t ∈ [0, T]` and all `x`, `X`.
* `rectangle_vol`: for `ε > 0` the square `rectangle ε` has area `4/ε²`.
* `supported`: for `ε > 0` and `f` `Nice`, `f (eval ε t x) = 0` for `x` outside `rectangle ε`.
-/

namespace BoussinesqWholePlane.Slow
open Set Filter Topology ContDiff MeasureTheory
noncomputable section

/-- The compact parameter set `[0, 1] × [0, T] × ([0, L] × [0, L]) × {X : ‖X‖ ≤ 1}` in
`Box = ℝ × ℝ × Pt × Pt`, in the coordinate order `(ε, t, x, X)`: parameters `ε ∈ [0, 1]`, times
`t ∈ [0, T]`, one period cell of the fast variable `x`, and the closed unit ball of the slow
variable `X` in the sup norm of `ℝ × ℝ` (that is, the square `[-1, 1]²`). -/
def sheet (L T : ℝ) : Set Box :=
  Icc 0 1 ×ˢ Icc 0 T ×ˢ (Icc 0 L ×ˢ Icc 0 L) ×ˢ Metric.closedBall 0 1

/-- The parameter set `sheet L T` is compact, for all real `L` and `T`. -/
theorem compact (L T : ℝ) : IsCompact (sheet L T) :=
  isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _)))

/-- Reduction of the fast variable to a period cell: for `L > 0` and every point `x ∈ ℝ × ℝ`
there are integers `m`, `n` with `x + (m L, n L) ∈ [0, L] × [0, L]`. This is
`Int.sub_floor_div_mul_nonneg` and `Int.sub_floor_div_mul_lt` applied in each coordinate. -/
theorem fold_fast {L : ℝ} (l : 0 < L) (x : Pt) :
    ∃ m n : ℤ, x + ((m:ℝ)*L,(n:ℝ)*L) ∈ (Icc 0 L ×ˢ Icc 0 L) := by
  refine ⟨-⌊x.1/L⌋,-⌊x.2/L⌋,?_⟩
  simp only [mem_prod,Prod.fst_add,Prod.snd_add,Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact ⟨⟨Int.sub_floor_div_mul_nonneg _ l,(Int.sub_floor_div_mul_lt _ l).le⟩,
    ⟨Int.sub_floor_div_mul_nonneg _ l,(Int.sub_floor_div_mul_lt _ l).le⟩⟩

variable {L T : ℝ} {f : Scalar}

/-- Uniform linear bound in the modulation parameter `ε`. Let `L > 0`, let `f` be `Nice L`
(smooth on `Box`,
invariant under the shifts `x ↦ x + (m L, n L)` of the fast variable, and zero when the slow
variable has sup norm `‖X‖ > 1`) and `Frozen T` (zero at `ε = 0` for `t ∈ [0, T]`). Then there is a
constant `C > 0` with `|f (ε, t, x, X)| ≤ C ε` for all `ε ∈ [0, 1]`, `t ∈ [0, T]` and all
`x, X ∈ ℝ × ℝ`. The constant is `max 1 M`, with `M` a bound for `|∂f/∂ε|` on the compact set
`sheet L T`; it is the pointwise input of the estimate `fourth_power`. -/
theorem uniform (l : 0 < L) (h : Nice L f) (b : Frozen T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      ∀ x X, |f (ε,t,x,X)| ≤ C*ε := by
  let dir : Box := (1,0,0,0)
  let u := fun z => fderiv ℝ f z dir
  have c : Continuous u := (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,k⟩ := (compact L T).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro ε he t ht x X
  by_cases hn : 1 < ‖X‖
  · rw [h.support _ hn,abs_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) he.1
  obtain ⟨m,n,hx⟩ := fold_fast l x
  let y := x + ((m:ℝ)*L,(n:ℝ)*L)
  have der (s : ℝ) : HasDerivAt (fun r : ℝ => f (r,t,y,X)) (u (s,t,y,X)) s := by
    have v := (hasDerivAt_id' s).prodMk (hasDerivAt_const s (t,y,X))
    exact (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s v
  have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖u (s,t,y,X)‖ ≤ M := by
    apply k
    exact ⟨hs,ht,hx,by rw [Metric.mem_closedBall,dist_zero_right];exact le_of_not_gt hn⟩
  have t' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun r => f (r,t,y,X)) (f':=fun s => u (s,t,y,X))
    (fun s _ => (der s).hasDerivWithinAt) hu (left_mem_Icc.mpr zero_le_one) he
  rw [b t ht,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he.1] at t'
  have v : f (ε,t,y,X) = f (ε,t,x,X) := by
    simpa [off,Prod.mk_add_mk,y] using h.period (ε,t,x,X) m n
  rw [v] at t'
  exact t'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1)

/-- The closed square `[-1/ε, 1/ε] × [-1/ε, 1/ε]` in the plane of the fast variable `x`. For
`ε > 0` it is the set of `x` with sup norm `‖ε x‖ ≤ 1`, so it contains the `x`-support of the
restriction of a `Nice` profile to the sheet `X = ε x` (see `supported`). -/
def rectangle (ε : ℝ) := Icc (-ε⁻¹) ε⁻¹ ×ˢ Icc (-ε⁻¹) ε⁻¹

/-- For `ε > 0` the square `rectangle ε = [-1/ε, 1/ε]²` has Lebesgue measure `4/ε²` (stated
for the real-valued measure `volume.real`). This is `MeasureTheory.Measure.prod_prod` with
`Real.volume_Icc` specialized to this square. -/
theorem rectangle_vol {ε : ℝ} (ep : 0 < ε) : volume.real (rectangle ε) = 4/ε^2 := by
  have h := inv_pos.mpr ep
  rw [rectangle,measureReal_def,Measure.volume_eq_prod,Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Support of a profile restricted to the sheet: if `f` is `Nice L` and `ε > 0`, then for every
real `t` and every `x` outside `rectangle ε = [-1/ε, 1/ε]²` one has
`f (eval ε t x) = f (ε, t, x, ε • x) = 0`. Only the support clause of `Nice` is used: the slow
variable `ε • x` then has sup norm greater than `1`. -/
theorem supported (h : Nice L f) {ε : ℝ} (ep : 0 < ε) (t : ℝ) (x : Pt)
    (hx : x ∉ rectangle ε) : f (eval ε t x) = 0 := by
  apply h.support
  change 1 < ‖ε • x‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ep]
  by_contra! b
  apply hx
  have c : ‖x‖ ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ ep,mul_comm]; exact b
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at c
  exact ⟨abs_le.mp c.1,abs_le.mp c.2⟩

end
end BoussinesqWholePlane.Slow
