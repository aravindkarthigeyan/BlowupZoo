/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.RegularFlow

/-!
# Finite maximal lifespan, stated in terms of Mathlib alone

This module states the uniqueness and maximality part of the blowup theorem for the unforced
inviscid 2D Boussinesq equations on the whole plane without any project-specific definition:
the equations, the regularity class and the comparison class are written out with `fderiv`,
`ContDiffAt`, `Integrable` and Lebesgue integrals on space-time `ℝ × ℝ × ℝ`, whose points are
`(t,(x,y))` with time first.

The comparison class on a time interval `[0,b]` consists of quadruples `(u,v,θ,p)` that are `C¹`
at every point of the slab `[0,b] × ℝ²`, solve the equations there, have bounded velocity, and
whose `u`, `v`, `θ` and first spatial derivatives have spatial `L²` norms bounded uniformly in
`t ∈ [0,b]`. Nothing is required of the size of the pressure. The first part of the module shows
that this explicit class is the same as the structure `ClassicalOn` used by the weighted `L²`
uniqueness argument of `CompareFlow` and `RegularFlow`; the second part transfers the results of
`RegularFlow` (`regular_flow`, `same_flow`, `maximal`, `short`) to the explicit statement.

## Main definitions

* `Fiber.Uniqueness.size`: a uniform bound on `∫ f(t,x)² dx` for `t ∈ [0,b]`.
* `Fiber.Uniqueness.control`: `size` for a function and its two first spatial derivatives.
* `Fiber.Uniqueness.comparison`: the comparison class on `[0,b]` for a quadruple of fields.

## Main results

* `Fiber.Uniqueness.compare_iff`: `comparison b w ↔ ClassicalOn b w`.
* `no_global_solution`: there are `a > 0`, `0 < T < ∞` and fields that are `C^∞` on
  `(-a,T) × ℝ²`, lie in the comparison class on `[0,b]` for every `b ∈ [0,T)`, and satisfy
  `-∂ᵧθ(t,(0,0)) → +∞` as `t ↑ T`. Every member of the comparison class on some `[0,b]` with the
  same `u`, `v`, `θ` at `t = 0` has `b < T` and agrees with them on `[0,b] × ℝ²`, and one that
  is in the class on `[0,b]` for every `b ∈ [0,T)` has temperature not `C¹` at `(T,(0,0))`.

This formalizes the Sobolev comparison and maximal time statement of the companion
(`Whole-plane-Boussinesq.pdf`, page 83).
-/

namespace BoussinesqWholePlane.Fiber.Uniqueness
noncomputable section
open MeasureTheory Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

open Temporal Limit Atlas Piece
variable {s : Start} {f g : ST → ℝ} {a b c t K T M : ℝ} {w y : Fields} {z : ST}

/-- `size b f` says that the spatial `L²` norm of the space-time function `f` is bounded
uniformly on the time interval `[0,b]`: there is a real `R` such that for every `t ∈ [0,b]` the
function `x ↦ f(t,x)²` is Lebesgue integrable over the plane and `∫ f(t,x)² dx ≤ R`. No
continuity of `f` is required (compare `Band`); for `b < 0` the condition is vacuous. -/
def size (b : ℝ) (f : ST → ℝ) :=
  ∃ R : ℝ, ∀ t ∈ Icc 0 b,
    Integrable (fun x : Plane => f (t,x)^2) volume ∧
    (∫ x : Plane, f (t,x)^2) ≤ R

/-- `control b f` says that `f` and its two first spatial derivatives have spatial `L²` norms
bounded uniformly for `t ∈ [0,b]` (uniform `H¹` control): `size b` holds for `f`, for
`∂ₓ f = Df(·)(0,(1,0))` and for `∂ᵧ f = Df(·)(0,(0,1))`. The derivatives are components of the
space-time Fréchet derivative `fderiv`, so they are meaningful only where `f` is differentiable;
no time derivative is involved. -/
def control (b : ℝ) (f : ST → ℝ) :=
  size b f ∧ size b (column (0,ex) f) ∧ size b (column (0,ey) f)

/-- The comparison class on the time interval `[0,b]`, written with Mathlib notions only.
`comparison b w` says that the quadruple `w = (U,V,H,P)` (velocity, temperature, pressure)
satisfies, on the closed slab `{(t,x) | t ∈ [0,b]}`: (1) each of `U`, `V`, `H`, `P` is `C¹` at
every point of the slab (as a function on space-time, so in a neighbourhood of the point);
(2) `control b` holds for `U`, `V` and `H`; (3) `|U|` and `|V|` are bounded on the slab by one
constant; (4) the unforced inviscid Boussinesq equations `w.solvesAt` hold at every point of the
slab. Nothing is required of the size of the pressure, and no pointwise bound on any derivative
is required. -/
def comparison (b : ℝ) (w : Fields) :=
  (∀ z : ST, z.1 ∈ Icc 0 b → ContDiffAt ℝ 1 w.U z ∧ ContDiffAt ℝ 1 w.V z ∧
    ContDiffAt ℝ 1 w.H z ∧ ContDiffAt ℝ 1 w.P z) ∧
  (∀ f ∈ ({w.U,w.V,w.H} : Set (ST → ℝ)), control b f) ∧
  (∃ R : ℝ, ∀ z : ST, z.1 ∈ Icc 0 b → |w.U z| ≤ R ∧ |w.V z| ≤ R) ∧
  (∀ z : ST, z.1 ∈ Icc 0 b → w.solvesAt z)

/-- A function in `Band b f` (continuous at every point with time in `[0,b]`, with spatial `L²`
norm bounded uniformly in `t ∈ [0,b]`) satisfies `size b f`: the continuity is forgotten. -/
lemma Band.data (i : Band b f) : size b f := by
  obtain ⟨M,h⟩ := i.bound
  exact ⟨M,fun t k => ⟨i.int t k,h t k⟩⟩

/-- If `size b f` holds and `f` is continuous at every space-time point whose time lies in
`[0,b]`, then `Band b f` holds. Together with `Band.data` this says that `Band` is `size` plus
continuity on the slab. -/
lemma size.band (a : size b f) (h : ∀ z : ST, z.1 ∈ Icc 0 b → ContinuousAt f z) :
    Band b f := by
  obtain ⟨M,m⟩ := a
  exact ⟨h,fun _ k => (m _ k).1,M,fun _ k => (m _ k).2⟩

/-- For a function `f` that is `C¹` at every space-time point with time in `[0,b]`
(`smoothOn b f`), the uniform `H¹` control `control b f` is equivalent to `Component b f`, the
corresponding condition of the uniqueness argument, in which the spatial derivatives are taken
slice by slice (`horizontal`, `vertical`) and continuity on the slab is recorded. -/
lemma ctrl_iff (i : smoothOn b f) : control b f ↔ Component b f := by
  have h (d : ST) (z : ST) (a : z.1 ∈ Icc 0 b) :
      ContinuousAt (column d f) z :=
    ((i z a).continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y:=d))
  constructor
  · rintro ⟨q,u,v⟩
    exact ⟨i,q.band (fun z k => (i z k).continuousAt),
      (u.band (h _)).congr (fun _ k => (i.hor k).symm) (fun _ k => i.space_c k ex),
      (v.band (h _)).congr (fun _ k => (i.ver k).symm) (fun _ k => i.space_c k ey)⟩
  intro a
  exact ⟨a.value.data,(a.x.congr (fun _ k => i.hor k) (h _)).data,
    (a.y.congr (fun _ k => i.ver k) (h _)).data⟩

/-- The explicit comparison class coincides with the one used in the uniqueness argument: for
every real `b` and every quadruple of fields `w`, `comparison b w` holds if and only if
`ClassicalOn b w` holds. This is what lets `no_global_solution` be stated with Mathlib notions
only while its proof uses the results of `RegularFlow` for `ClassicalOn`; it is used in the same
way in the module `Solution`. -/
theorem compare_iff : comparison b w ↔ ClassicalOn b w := by
  constructor
  · rintro ⟨r,p,⟨M,m⟩,e⟩
    have u := (ctrl_iff (f:=w.U) (b:=b) (fun _ k => (r _ k).1)).mp (p _ (by simp))
    have v := (ctrl_iff (f:=w.V) (b:=b) (fun _ k => (r _ k).2.1)).mp (p _ (by simp))
    exact ⟨u,v,(ctrl_iff (fun _ k => (r _ k).2.2.1)).mp (p _ (by simp)),
      fun _ k => (r _ k).2.2.2,⟨u.value.cts,M,fun _ k => (m _ k).1⟩,
      ⟨v.value.cts,M,fun _ k => (m _ k).2⟩,e⟩
  intro a
  obtain ⟨A,i⟩ := a.bounded₁.2
  obtain ⟨B,j⟩ := a.bounded₂.2
  refine ⟨fun z h => ⟨a.first.smooth z h,a.second.smooth z h,a.temp.smooth z h,a.press z h⟩,
    ?_,⟨max A B,fun _ k => ⟨le_max_of_le_left (i _ k),le_max_of_le_right (j _ k)⟩⟩,a.eqs⟩
  intro g h
  simp only [mem_insert_iff,mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact (ctrl_iff a.first.smooth).mpr a.first
  · exact (ctrl_iff a.second.smooth).mpr a.second
  exact (ctrl_iff a.temp.smooth).mpr a.temp

end
end BoussinesqWholePlane.Fiber.Uniqueness

namespace BoussinesqWholePlane
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

open BoussinesqWholePlane.Fiber BoussinesqWholePlane.Fiber.Atlas
  BoussinesqWholePlane.Fiber.Uniqueness

/-- Finite maximal lifespan for the unforced inviscid 2D Boussinesq equations on the whole
plane, stated with Mathlib notions only. Space-time is `ℝ × ℝ × ℝ` with points `(t,(x,y))`, the
plane carries the sup norm, and the equations are `D_t u + ∂ₓ p = 0`, `D_t v + ∂ᵧ p = θ`,
`D_t θ = 0`, `∂ₓ u + ∂ᵧ v = 0` with `D_t = ∂_t + u ∂ₓ + v ∂ᵧ`.

For a real `b`, call `(u,v,θ,p)` *regular on `[0,b]`* if, at every point with time in `[0,b]`,
the four functions are `C¹` and the equations hold, `|u|` and `|v|` are bounded on that slab by
one constant, and each of `u`, `v`, `θ` and of their first derivatives in `x` and in `y` has
`∫ f(t,·)²` finite and bounded uniformly in `t ∈ [0,b]`. The pressure has no size constraint.

The theorem asserts, without hypotheses, that there exist `a > 0`, `T > 0` and functions
`u`, `v`, `θ`, `p` such that:
* `u`, `v`, `θ`, `p` are `C^∞` on the open slab `-a < t < T`;
* `(u,v,θ,p)` is regular on `[0,b]` for every `b ∈ [0,T)`;
* for every `t ∈ [0,T)` and every `n`, the norm of the `n`-th iterated space-time derivative of
  each of `u`, `v`, `θ` at `(t,·)` is square integrable over the plane;
* there is `R` such that `θ(t,x) = 0` whenever `t ∈ [0,T)` and `‖x‖ > R`;
* `-∂ᵧ θ(t,(0,0)) → +∞` as `t ↑ T`;
* for every quadruple `(U,V,Θ,P)` with `U = u`, `V = v`, `Θ = θ` at time `0` on the whole plane:
  if it is regular on `[0,b]` for some real `b`, then `b < T` and `U = u`, `V = v`, `Θ = θ` on
  `[0,b] × ℝ²`; and if it is regular on `[0,b]` for every `b ∈ [0,T)`, then `Θ` is not `C¹` at
  the point `(T,(0,0))`.

Thus the solution with these data is unique in the comparison class, and no solution in that
class exists on `[0,T]` or extends in a `C¹` way through the singular point. -/
theorem no_global_solution :
    let size := fun (b : ℝ) (f : ℝ × ℝ × ℝ → ℝ) =>
      ∃ R : ℝ, ∀ t ∈ Icc 0 b,
        Integrable (fun x : ℝ × ℝ => f (t,x)^2) volume ∧
        (∫ x : ℝ × ℝ, f (t,x)^2) ≤ R
    let regular := fun (b : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ) =>
      (∀ z : ℝ × ℝ × ℝ, z.1 ∈ Icc 0 b →
        ContDiffAt ℝ 1 u z ∧ ContDiffAt ℝ 1 v z ∧
        ContDiffAt ℝ 1 θ z ∧ ContDiffAt ℝ 1 p z) ∧
      (∀ f ∈ ({u,v,θ} : Set (ℝ × ℝ × ℝ → ℝ)),
        size b f ∧ size b (fun z => fderiv ℝ f z (0,1,0)) ∧
          size b (fun z => fderiv ℝ f z (0,0,1))) ∧
      (∃ R : ℝ, ∀ z : ℝ × ℝ × ℝ, z.1 ∈ Icc 0 b → |u z| ≤ R ∧ |v z| ≤ R) ∧
      (∀ z : ℝ × ℝ × ℝ, z.1 ∈ Icc 0 b →
        let D := fun f : ℝ × ℝ × ℝ → ℝ => fderiv ℝ f z
        let adv := fun f => D f (1,0,0) + u z * D f (0,1,0) + v z * D f (0,0,1)
        adv u + D p (0,1,0) = 0 ∧
        adv v + D p (0,0,1) = θ z ∧
        adv θ = 0 ∧
        D u (0,1,0) + D v (0,0,1) = 0)
    ∃ (a T : ℝ) (u v θ p : ℝ × ℝ × ℝ → ℝ),
      0 < a ∧ 0 < T ∧
      (∀ f ∈ ({u,v,θ,p} : Set (ℝ × ℝ × ℝ → ℝ)),
        ContDiffOn ℝ ∞ f {z | -a < z.1 ∧ z.1 < T}) ∧
      (∀ b ∈ Ico 0 T, regular b u v θ p) ∧
      (∀ t ∈ Ico 0 T, ∀ f ∈ ({u,v,θ} : Set (ℝ × ℝ × ℝ → ℝ)), ∀ n : ℕ,
        Integrable (fun x : ℝ × ℝ => ‖iteratedFDeriv ℝ n f (t,x)‖^2) volume) ∧
      (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : ℝ × ℝ, R < ‖x‖ → θ (t,x) = 0) ∧
      Tendsto (fun t => -(fderiv ℝ θ (t,0,0) (0,0,1))) (𝓝[<] T) atTop ∧
      ∀ U V Θ P : ℝ × ℝ × ℝ → ℝ,
        (∀ x : ℝ × ℝ, u (0,x) = U (0,x) ∧ v (0,x) = V (0,x) ∧ θ (0,x) = Θ (0,x)) →
        (∀ b : ℝ, regular b U V Θ P →
          b < T ∧ ∀ t ∈ Icc 0 b, ∀ x : ℝ × ℝ,
            u (t,x) = U (t,x) ∧ v (t,x) = V (t,x) ∧ θ (t,x) = Θ (t,x)) ∧
        ((∀ b ∈ Ico 0 T, regular b U V Θ P) → ¬ContDiffAt ℝ 1 Θ (T,0,0)) := by
  obtain ⟨s⟩ := Start.exists
  refine ⟨(offset s).1,lifespan s,(flow s).U,(flow s).V,(flow s).H,(flow s).P,
    offset_pos s,lifespan_pos s,?_,fun b i => compare_iff.mpr (regular_flow i.2).1,?_,
    ⟨1+width s,fun _ h x k => confinement h x k⟩,fixed_blowup s,?_⟩
  · intro f hf
    have hc := translate_c s (offset s)
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    exact hc.2.2.2
  · intro t h f hf n
    have k := (translated s _ (offset_pos s) h).1 n
    apply energy_iterated
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact k.1
    · exact k.2.1
    exact k.2.2
  intro U V Θ P e
  let y : Limit.Fields := ⟨U,V,Θ,P⟩
  have i : sameAt (flow s) y 0 := e
  constructor
  · intro b q
    have k : ClassicalOn b y := compare_iff.mp q
    have j := short s i k
    exact ⟨j,fun _ h => same_flow k i h (h.2.trans_lt j)⟩
  exact fun h => maximal s i (fun _ j => compare_iff.mp (h _ j))

end
end BoussinesqWholePlane
