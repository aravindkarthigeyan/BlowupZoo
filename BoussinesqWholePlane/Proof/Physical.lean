/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Transport

/-! # Physical cutoffs and estimates for all orders of the residual

This module returns from two-scale profiles to physical space-time. A profile `F` of
`(ε,t,x,X)` (a `Scalar`, see `BoussinesqWholePlane.Proof.Slow`) has the physical trace
`pull ε F : (t,x) ↦ F (ε,t,x,εx)`, a function on `ℝ × ℝ²` with the time first and `ℝ² = ℝ × ℝ`
carrying the sup norm. For a smooth space-periodic Boussinesq solution `b : Flow L T` and a cutoff
`a` of the slow variable, the traces of the modulated trial profiles of
`BoussinesqWholePlane.Proof.Transport` form a velocity, pressure and buoyancy on the whole plane
that vanish where `‖εx‖ > 1`. The module shows that these physical fields are exactly divergence
free, that they solve the Boussinesq equations up to the traces of the residual profiles, that
they agree with `b` where `‖εx‖ < 1/2`, and that the fourth powers of all iterated spatial
derivatives of the residual traces have integral at most `C ε²` over `ℝ²` for `ε ∈ (0,1]`,
uniformly for `t ∈ [0,T]`. It also exhibits a concrete cutoff. Buoyancy enters the vertical
momentum equation with a plus sign: `D_t V + ∂_{x₂} P = H`.

The vanishing where `‖εx‖ > 1` is not restated here: it is the support clause of `Nice` for the
trial profiles (`Flow.niceU`, `Flow.niceV`, `modulated`). The module is supplementary: it is
imported only by `BoussinesqWholePlane.Proof.Stability`, none of its declarations is used by
another module, and it is not part of the proof of the blowup theorem. It has no entry in the
page index of the proof companion.

## Main definitions

* `realCut`: a smooth bump on `ℝ²` equal to `1` on `‖X‖ ≤ 1/2` and to `0` on `‖X‖ ≥ 1`.
* `pull`: the physical trace `(t,x) ↦ F (ε,t,x,εx)` of a profile `F`.

## Main results

* `realCut_good`: `realCut` is a `Cutoff`.
* `pull_d`, `pull_transport`: the trace intertwines the two-scale derivative `D` with the
  physical derivative `baseD`, and `transport` with `material`.
* `Flow.on_core`: where `‖εx‖ < 1/2` the physical trial fields coincide with the flow `b`.
* `Flow.physical`: the physical trial fields are divergence free and satisfy the Boussinesq
  equations with right-hand sides the traces of `errorX`, `errorY`, `errorH`.
* `Flow.all_residuals`: `∫ (∂_{v₁} ⋯ ∂_{vₙ} residual)⁴ dx ≤ C ε²` for `ε ∈ (0,1]`, `t ∈ [0,T]`.
-/

namespace BoussinesqWholePlane.Slow
open Filter Set ContDiff Topology MeasureTheory
noncomputable section

/-- A concrete smooth bump function on the plane `Pt = ℝ × ℝ` (sup norm), centred at the origin,
with inner radius `1/2` and outer radius `1`: Mathlib's `ContDiffBump` with these radii. Coerced
to a function `ℝ² → ℝ`, it is `C^∞`, takes values in `[0,1]`, equals `1` on the closed ball
`‖X‖ ≤ 1/2` and vanishes where `‖X‖ ≥ 1`. -/
def realCut : ContDiffBump (0 : Pt) := ⟨1/2,1,by norm_num,by norm_num⟩

/-- The bump function `realCut` is a `Cutoff`: it is `C^∞` on `ℝ²`, takes values in `[0,1]`,
equals `1` where `‖X‖ < 1/2` and `0` where `‖X‖ > 1` (sup norm). In particular cutoffs exist, so
the hypothesis `Cutoff a` of the results below can be met. -/
theorem realCut_good : Cutoff realCut := by
  refine ⟨realCut.contDiff,fun _ => ⟨realCut.nonneg,realCut.le_one⟩,?_,?_⟩
  · intro x h
    apply realCut.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h.le
  · intro x h
    apply realCut.zero_of_le_dist
    rw [dist_zero_right]
    exact h.le

/-- The physical trace at modulation parameter `ε` of a two-scale profile `F`: the space-time
field `pull ε F (t,x) = F (eval ε t x) = F (ε,t,x,εx)`, obtained by setting the slow variable to
`X = εx`. -/
def pull (ε : ℝ) (F : Scalar) : Field := fun z => F (eval ε z.1 z.2)

variable {L T : ℝ} {a : Pt → ℝ} {F G H : Scalar}

/-- The trace intertwines the two-scale and the physical derivative. If the profile `F` is
`Nice L` (only its smoothness is used), then for every `ε` and every axis `d` (`time`, `hor`,
`ver`, or any constant direction) `baseD d (pull ε F) = pull ε (D d F)` as functions on
`ℝ × ℝ²`: differentiating `(t,x) ↦ F (ε,t,x,εx)` along `d` gives the trace of `D d F`. -/
theorem pull_d (f : Nice L F) (ε : ℝ) (d : Axis) :
    baseD d (pull ε F) = pull ε (D d F) := by
  have s : ContDiff ℝ ∞ (pull ε F) := f.smooth.comp
    (show ContDiff ℝ ∞ (fun z : ℝ × Pt => eval ε z.1 z.2) by unfold eval; fun_prop)
  funext ⟨t,x⟩
  exact (base_line s t x d).unique (derivative_eval f ε t x d)

/-- The trace intertwines the two-scale transport operator with the material derivative. If the
transported profile `H` is `Nice L`, then for every `ε` and arbitrary profiles `F`, `G`,
`material (pull ε F) (pull ε G) (pull ε H) = pull ε (transport F G H)`, i.e.
`(∂_t + u ∂_{x₁} + v ∂_{x₂}) h` for the traces `u`, `v`, `h` is the trace of
`D time H + F * D hor H + G * D ver H`. -/
theorem pull_transport (h : Nice L H) (ε : ℝ) :
    material (pull ε F) (pull ε G) (pull ε H) = pull ε (transport F G H) := by
  unfold material
  rw [pull_d h,pull_d h,pull_d h]
  rfl

/-- On the core of the cutoff the trace of a modulated field has the derivatives of the field
itself. Let `a` be a `Cutoff`, `f` any space-time field, `k` any exponent and `d` any axis. If
`‖ε • x‖ < 1/2` (sup norm), then `baseD d (pull ε (modulate a k f)) (t,x) = baseD d f (t,x)`.
Indeed `pull ε (modulate a k f) (s,y) = a(εy)^k f(a(εy) s, y)` equals `f (s,y)` for `(s,y)` near
`(t,x)`, because `a = 1` where `‖X‖ < 1/2`. No smoothness of `f` is needed. -/
theorem pull_core (c : Cutoff a) (ε t : ℝ) {x : Pt} (hx : ‖ε • x‖ < 1/2) (d : Axis)
    (f : Field) (k : ℕ) :
    baseD d (pull ε (modulate a k f)) (t,x) = baseD d f (t,x) := by
  have e : pull ε (modulate a k f) =ᶠ[𝓝 (t,x)] f := by
    have con : Continuous (fun z : ℝ × Pt => ‖ε • z.2‖) := by fun_prop
    apply ((con.continuousAt (x:=(t,x))).eventually_lt continuousAt_const hx).mono
    rintro ⟨s,y⟩ hy
    change ‖ε • y‖ < 1/2 at hy
    simp [pull,modulate,eval,c.core _ hy]
  simp only [baseD,e.fderiv_eq]

namespace Flow
variable (b : Flow L T)

/-- Where the cutoff equals `1` the physical trial fields are the original flow. For a flow
`b : Flow L T`, a cutoff `a`, any `ε` and `t`, and any `x` with `‖ε • x‖ < 1/2` (sup norm), the
traces at `(t,x)` of the trial profiles `b.trialU a`, `b.trialV a`, `b.trialH a`, `b.trialP a`
equal `b.U (t,x)`, `b.V (t,x)`, `b.H (t,x)`, `b.P (t,x)` respectively. -/
theorem on_core (c : Cutoff a) (ε t : ℝ) {x : Pt} (hx : ‖ε • x‖ < 1/2) :
    pull ε (b.trialU a) (t,x) = b.U (t,x) ∧ pull ε (b.trialV a) (t,x) = b.V (t,x) ∧
    pull ε (b.trialH a) (t,x) = b.H (t,x) ∧ pull ε (b.trialP a) (t,x) = b.P (t,x) := by
  have e (d : Axis) : pull ε (D d (modulate a 1 b.S)) (t,x) = baseD d b.S (t,x) := by
    rw [← pull_d (modulated c b.hs 1 (by norm_num)),pull_core c ε t hx]
  refine ⟨?_,?_,?_,?_⟩
  · rw [b.horizontal]; exact congrArg Neg.neg (e ver)
  · rw [b.vertical]; exact e hor
  · simp [pull,trialH,modulate,eval,c.core _ hx]
  · simp [pull,trialP,modulate,eval,c.core _ hx]

/-- The physical trial fields are divergence free and solve the Boussinesq equations up to the
traces of the residual profiles. Let `b : Flow L T`, let `a` be a cutoff and `ε` any real, and
write `u`, `v`, `p`, `h` for the traces `pull ε` of `b.trialU a`, `b.trialV a`, `b.trialP a`,
`b.trialH a`. Then, as identities between functions on all of `ℝ × ℝ²` (every time and position):
`∂_{x₁} u + ∂_{x₂} v = 0`; `material u v u + ∂_{x₁} p = pull ε (b.errorX a)`;
`material u v v + ∂_{x₂} p - h = pull ε (b.errorY a)`; and
`material u v h = pull ε (b.errorH a)`, where `material u v f = ∂_t f + u ∂_{x₁} f + v ∂_{x₂} f`.
No restriction to `t ∈ [0,T]` is needed, since the residuals are defined as these expressions. -/
theorem physical (c : Cutoff a) (ε : ℝ) :
    baseD hor (pull ε (b.trialU a)) + baseD ver (pull ε (b.trialV a)) = 0 ∧
    material (pull ε (b.trialU a)) (pull ε (b.trialV a)) (pull ε (b.trialU a)) +
      baseD hor (pull ε (b.trialP a)) = pull ε (b.errorX a) ∧
    material (pull ε (b.trialU a)) (pull ε (b.trialV a)) (pull ε (b.trialV a)) +
      baseD ver (pull ε (b.trialP a)) - pull ε (b.trialH a) = pull ε (b.errorY a) ∧
    material (pull ε (b.trialU a)) (pull ε (b.trialV a)) (pull ε (b.trialH a)) =
      pull ε (b.errorH a) := by
  have p : Nice L (b.trialP a) := modulated c b.hp 2 (by norm_num)
  have h : Nice L (b.trialH a) := modulated c b.hh 2 (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rw [pull_d (b.niceU c),pull_d (b.niceV c)]
    funext z
    exact b.incompressible c _
  · rw [pull_transport (b.niceU c),pull_d p]; rfl
  · rw [pull_transport (b.niceV c),pull_d p]; rfl
  · exact pull_transport h ε

/-- Fourth-power smallness of every spatial derivative of the physical residuals. Let `0 < L`,
`b : Flow L T`, `a` a cutoff, `vs` a list of directions in the plane, and `f` one of the three
residual profiles `b.errorX a`, `b.errorY a`, `b.errorH a`. Then there is `C > 0` (which may
depend on `b`, `a`, `vs` and the residual, but not on `ε` or `t`) such that for every `ε ∈ (0,1]`
and `t ∈ [0,T]` the fourth power of the
iterated directional derivative `spatial vs` of the trace `x ↦ pull ε f (t,x)` is Lebesgue
integrable on `ℝ²` with integral at most `C ε²`. This is `all_orders` applied to the residuals,
which are `Nice L` and vanish at `ε = 0` on `[0,T]` by `Flow.equations`. -/
theorem all_residuals (l : 0 < L) (c : Cutoff a) (vs : List Pt)
    (f : Scalar) (hf : f = b.errorX a ∨ f = b.errorY a ∨ f = b.errorH a) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T,
      Integrable (fun x => spatial vs (fun z => pull ε f (t,z)) x ^ 4) ∧
      (∫ x, spatial vs (fun z => pull ε f (t,z)) x ^ 4) ≤ C * ε^2 := by
  obtain ⟨u,v,w⟩ := b.equations c
  rcases hf with rfl|rfl|rfl
  · exact all_orders l u.1 u.2 vs
  · exact all_orders l v.1 v.2 vs
  · exact all_orders l w.1 w.2 vs

end Flow
end
end BoussinesqWholePlane.Slow
