/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Residual

/-!
# An abstract quadratically convergent (Newton-type) iteration

A shrinking-radius iteration in a complete metric space `X`. The state can include both the
map and its determinant flux. The error functional `e n` and the admissible state space `G n`
are allowed to depend on the step `n`, while distance is measured in the single metric of `X`
(in the intended application, the norm at the final radius).

The scheme is purely metric: a one-step hypothesis producing, from an admissible state with
small weighted error `B * A^n * e n x`, a nearby admissible state at step `n + 1` whose error
is at most `B * A^n * (e n x)^2`, is iterated to a convergent sequence whose weighted errors
tend to zero. The loss factor `A^n` models the constants that deteriorate as the radius
shrinks; the quadratic gain beats it once `A * B * e 0 x₀ ≤ 1/2`.

## Main results

* `quadratic_iteration`: existence of the iterates, of their limit within distance
  `2 * B * e 0 x₀` of the starting point, and decay of the weighted errors.

The statement and proof use nothing specific to the Boussinesq system (only completeness and
geometric series in a metric space), although the file imports `Proof.Residual`. The remarks
above on the map, its determinant flux and shrinking radii describe the intended use and are
not part of the formal statement: `quadratic_iteration` is not invoked by any other module of
the library, and the only module importing this file is `Proof.Overview`.
-/
namespace BoussinesqWholePlane
open Filter Topology
noncomputable section

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Quadratic (Newton-type) iteration with step-dependent losses.** Let `X` be a complete
metric space, `G n` a family of admissible sets and `e n` error functionals that are nonnegative
on `G n`, and let `A, B ≥ 1`. Assume `x₀ ∈ G 0` with `A * (B * e 0 x₀) ≤ 1/2`, and the one-step
hypothesis: whenever `x ∈ G n`, `dist x₀ x ≤ 2 * (B * e 0 x₀)` and
`A * (B * A^n * e n x) ≤ 1/2`, there is `y ∈ G (n+1)` with `dist x y ≤ B * A^n * e n x` and
`e (n+1) y ≤ B * A^n * (e n x)^2`. Then there are a sequence `f` with `f 0 = x₀` and
`f n ∈ G n` for all `n`, and a point `x` with `f n → x`, `dist x₀ x ≤ 2 * (B * e 0 x₀)`, and
weighted errors `B * A^n * e n (f n) → 0`.

The proof shows by induction that `u n = B * A^n * e n (f n)` satisfies
`u n ≤ (B * e 0 x₀) * (1/2)^n` and `dist x₀ (f n) + 2 * u n ≤ 2 * (B * e 0 x₀)`, so the steps
are geometrically summable. The limit `x` is not asserted to lie in any `G n`. -/
theorem quadratic_iteration (G : ℕ → X → Prop) (e : ℕ → X → ℝ)
    (x₀ : X) (A B : ℝ) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (start : G 0 x₀) (pos : ∀ n x, G n x → 0 ≤ e n x)
    (small : A * (B * e 0 x₀) ≤ 1/2)
    (step : ∀ n x, G n x → dist x₀ x ≤ 2 * (B * e 0 x₀) →
       A * (B * A^n * e n x) ≤ 1/2 →
       ∃ y, G (n+1) y ∧ dist x y ≤ B * A^n * e n x ∧
          e (n+1) y ≤ B * A^n * (e n x)^2) :
    ∃ (f : ℕ → X) (x : X), f 0 = x₀ ∧ (∀ n, G n (f n)) ∧
       Tendsto f atTop (𝓝 x) ∧ dist x₀ x ≤ 2 * (B * e 0 x₀) ∧
       Tendsto (fun n => B * A^n * e n (f n)) atTop (𝓝 0) := by
  let u := fun n x => B * A^n * e n x
  let c := B * e 0 x₀
  have cpos : 0 ≤ c := mul_nonneg (by linarith) (pos 0 x₀ start)
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  have hpos (n x) (hx : G n x) : 0 ≤ u n x :=
    mul_nonneg (by positivity) (pos _ _ hx)
  let admissible := fun n x => G n x ∧ dist x₀ x + 2 * u n x ≤ 2 * c ∧
    u n x ≤ c * (1/2)^n
  have advance (n : ℕ) (x : {x // admissible n x}) :
      ∃ y : {y // admissible (n+1) y}, dist x.val y.val ≤ u n x.val := by
    obtain ⟨g,d,l⟩ := x.property
    have p := hpos _ _ g
    have ll : u n x.val ≤ c := l.trans (mul_le_of_le_one_right cpos
      (pow_le_one₀ (by norm_num) (by norm_num)))
    have s : A * u n x.val ≤ 1/2 := (mul_le_mul_of_nonneg_left ll ap.le).trans small
    obtain ⟨y,k,b,j⟩ := step n x.val g (by change dist x₀ x.val ≤ 2*c; linarith) s
    have q : u (n+1) y ≤ u n x.val / 2 := by
      calc
        _ ≤ B * A^(n+1) * (B * A^n * (e n x.val)^2) :=
          mul_le_mul_of_nonneg_left j (by positivity)
        _ = (A * u n x.val) * u n x.val := by unfold u; ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right s p]
    change dist x.val y ≤ u n x.val at b
    refine ⟨⟨y,k,?_,?_⟩,b⟩
    · linarith [dist_triangle x₀ x.val y]
    · rw [pow_succ]; linarith
  have init : admissible 0 x₀ := by simp [admissible,u,c,start]
  let t : (n : ℕ) → {x // admissible n x} := Nat.rec ⟨x₀,init⟩
    (fun n x => (advance n x).choose)
  let f := fun n => (t n).val
  have lim (n : ℕ) : dist (f n) (f (n+1)) ≤ c * (1/2)^n :=
    (advance n (t n)).choose_spec.trans (t n).property.2.2
  obtain ⟨x,l⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) c (by norm_num) lim)
  refine ⟨f,x,rfl,fun n => (t n).property.1,l,?_,?_⟩
  · have d := dist_le_of_le_geometric_of_tendsto (1/2) c (by norm_num) lim l 0
    change dist (f 0) x ≤ 2*c
    norm_num at d
    linarith
  · apply squeeze_zero (fun n => hpos n (f n) (t n).property.1) (fun n => (t n).property.2.2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul c

end
end BoussinesqWholePlane
