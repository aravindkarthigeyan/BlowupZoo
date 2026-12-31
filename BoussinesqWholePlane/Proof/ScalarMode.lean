/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import Mathlib

/-! # Factoring the transverse equation by a positive solution

The scalar transverse problem is the second-order equation `(p y')' - q y = f` on `[0, T]`,
written as the first-order system `y' = z / p`, `z' = q y + f` for the value `y` and the flux
`z = p y'`. Given a positive solution `b` of the homogeneous equation (a `Mode`), reduction of
order solves the forced equation by two quadratures: with `j = 1 / (p b²)`,
`F(t) = ∫₀ᵗ b f` and `R_c(t) = ∫₀ᵗ j (F - c)`, the function `y = b R_c` solves the equation
for every constant `c`, with `y(0) = 0` and flux `z(0) = -c / b(0)`.

This module constructs these explicit solutions and verifies the boundary conditions of the two
problems used later: `c = 0` gives `y(0) = 0`, `z(0) = 0` (initial-value problem), and
`c = Mode.offset` gives `y(0) = 0`, `y(T) = 0` (two-point problem). This is the existence part
of the weighted scalar inverse of the companion subsection "An inverse that retains small early
values" (page 27); uniqueness is proved in `ScalarUnique` and the weighted bounds in
`ScalarBoundary`.

## Main definitions

* `Mode`: coefficients `p`, `q` with a positive homogeneous solution `b`, its flux `u` and
  the weight `j = 1 / (p b²)`.
* `Mode.Equation`: the forced first-order system on `[0, T]`.
* `Mode.first`, `Mode.length`, `Mode.second`, `Mode.reduced`: the quadratures `F`, `∫ j`,
  `∫ j F` and `R_c`.
* `Mode.value`, `Mode.flux`: the solution `y = b R_c` and its flux.
* `Mode.offset`: the constant `c` for which `y(T) = 0`.

## Main results

* `Mode.equation`: for continuous `f` and every `c`, `(Mode.value, Mode.flux)` solves the
  forced system.
* `Mode.left`, `Mode.initial`, `Mode.right`: the boundary values `y(0) = 0`, `z(0) = 0` (for
  `c = 0`) and `y(T) = 0` (for `c = Mode.offset`).
-/
namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}

/-- Data for reduction of order on `[0, T]`: coefficients `p`, `q` of the operator
`y ↦ (p y')' - q y`, a positive solution `b` of the homogeneous equation together with its
flux `u = p b'`, and the weight `j = 1/(p b²)`. All functions are defined on the whole real
line, but positivity, the differential equations and the formula for `j` are only required at
points of `[0, T]` (with two-sided derivatives there, including at the endpoints). -/
structure Mode (T : ℝ) where
  /-- The leading coefficient `p` of the operator `y ↦ (p y')' - q y`. -/
  p : ℝ → ℝ
  /-- The zeroth-order coefficient `q` of the operator `y ↦ (p y')' - q y`. -/
  q : ℝ → ℝ
  /-- The homogeneous solution `b`, i.e. `(p b')' = q b` on `[0, T]`. -/
  b : ℝ → ℝ
  /-- The flux `u = p b'` of the homogeneous solution. -/
  u : ℝ → ℝ
  /-- The weight `j`, equal to `1/(p b²)` on `[0, T]`. -/
  j : ℝ → ℝ
  /-- The interval `[0, T]` is nondegenerate: `0 < T`. -/
  time : 0 < T
  /-- The homogeneous solution `b` is continuous on all of `ℝ`. -/
  cb : Continuous b
  /-- The weight `j` is continuous on all of `ℝ`. -/
  cj : Continuous j
  /-- The leading coefficient is positive on `[0, T]`. -/
  pp : ∀ t ∈ Icc 0 T, 0 < p t
  /-- The homogeneous solution is positive on `[0, T]`. -/
  bp : ∀ t ∈ Icc 0 T, 0 < b t
  /-- First half of the homogeneous system: `b' = u / p` at every point of `[0, T]`. -/
  db : ∀ t ∈ Icc 0 T, HasDerivAt b (u t/p t) t
  /-- Second half of the homogeneous system: `u' = q b` at every point of `[0, T]`. -/
  du : ∀ t ∈ Icc 0 T, HasDerivAt u (q t*b t) t
  /-- On `[0, T]` the weight is `j = 1/(p b²)`. -/
  factor : ∀ t ∈ Icc 0 T, j t = 1/(p t * b t^2)

namespace Mode
variable (m : Mode T)

/-- The forced transverse equation `(p y')' - q y = f` on `[0, T]` as a first-order system for
the value `y` and the flux `z = p y'`: at every `t ∈ [0, T]`, `y` has derivative `z t / p t`
and `z` has derivative `q t * y t + f t` (two-sided derivatives, also at the endpoints). -/
def Equation (f y z : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivAt y (z t/m.p t) t ∧ HasDerivAt z (m.q t*y t+f t) t

/-- The first quadrature `F(t) = ∫₀ᵗ b(s) f(s) ds` of the forcing `f` against the homogeneous
solution. -/
def first (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, m.b s * f s
/-- The integrated weight `L(t) = ∫₀ᵗ j(s) ds`, where `j = 1/(p b²)` on `[0, T]`. -/
def length (t : ℝ) := ∫ s in (0:ℝ)..t, m.j s
/-- The second quadrature `∫₀ᵗ j(s) F(s) ds`, where `F = m.first f`. -/
def second (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, m.j s * m.first f s
/-- The constant `c = (∫₀ᵀ j F) / (∫₀ᵀ j)`, with `F = m.first f`, for which the reduced
unknown `m.reduced f c`, and hence the solution `m.value f c`, vanishes at `t = T`. -/
def offset (f : ℝ → ℝ) := m.second f T / m.length T
/-- The reduced unknown `R_c(t) = ∫₀ᵗ j F - c ∫₀ᵗ j`, with `F = m.first f` (for continuous `f`
this is `∫₀ᵗ j (F - c)`); it is the quotient `y / b` of `y = m.value f c` by the homogeneous
solution wherever `b ≠ 0`, in particular on `[0, T]`. -/
def reduced (f : ℝ → ℝ) (c t : ℝ) := m.second f t - m.length t * c
/-- The reduction-of-order candidate `y(t) = b(t) R_c(t)`, where `R_c = m.reduced f c` and `c`
is a free real constant. For continuous `f` it solves the forced equation on `[0, T]`
(`Mode.equation`), and it vanishes at `t = 0` for every `c` (`Mode.left`). -/
def value (f : ℝ → ℝ) (c t : ℝ) := m.b t * m.reduced f c t
/-- The closed formula `z(t) = u(t) R_c(t) + (F(t) - c) / b(t)`, with `R_c = m.reduced f c` and
`F = m.first f`. For continuous `f` it is the flux `z = p y'` of `y = m.value f c` at every
point of `[0, T]` (first half of `Mode.equation`). -/
def flux (f : ℝ → ℝ) (c t : ℝ) := m.u t * m.reduced f c t + (m.first f t - c) / m.b t

/-- The weight `j` is positive at every point of `[0, T]`. -/
lemma jp (t : ℝ) (h : t ∈ Icc 0 T) : 0 < m.j t := by
  have := m.pp t h
  have := m.bp t h
  rw [m.factor _ h]
  positivity

/-- The total integrated weight is positive: `0 < ∫₀ᵀ j`. This makes `m.offset` well
defined. -/
lemma total : 0 < m.length T :=
  integral_pos m.time m.cj.continuousOn (fun _ h => (m.jp _ (Ioc_subset_Icc_self h)).le)
    ⟨0,⟨le_rfl,m.time.le⟩,m.jp 0 ⟨le_rfl,m.time.le⟩⟩

/-- For continuous `f`, the first quadrature `F = m.first f` has derivative `b(t) f(t)` at
every real `t`. -/
lemma first_d (cf : Continuous f) (t : ℝ) :
    HasDerivAt (m.first f) (m.b t*f t) t :=
  integral_hasDerivAt_right ((m.cb.mul cf).intervalIntegrable 0 t)
    ((m.cb.mul cf).stronglyMeasurableAtFilter _ _) (m.cb.mul cf).continuousAt

/-- The integrated weight `m.length` has derivative `j(t)` at every real `t`. -/
lemma length_d (t : ℝ) : HasDerivAt m.length (m.j t) t :=
  integral_hasDerivAt_right (m.cj.intervalIntegrable 0 t)
    (m.cj.stronglyMeasurableAtFilter _ _) m.cj.continuousAt

/-- For continuous `f`, the first quadrature `m.first f` is continuous on `ℝ`. -/
lemma first_c (cf : Continuous f) : Continuous (m.first f) :=
  continuous_iff_continuousAt.mpr fun t => (m.first_d cf t).continuousAt

/-- For continuous `f`, the second quadrature `m.second f` has derivative `j(t) F(t)` at every
real `t`, where `F = m.first f`. -/
lemma second_d (cf : Continuous f) (t : ℝ) :
    HasDerivAt (m.second f) (m.j t*m.first f t) t := by
  have c := m.cj.mul (m.first_c cf)
  exact integral_hasDerivAt_right (c.intervalIntegrable 0 t) (c.stronglyMeasurableAtFilter _ _)
    c.continuousAt

/-- For continuous `f` and any constant `c`, the reduced unknown `m.reduced f c` has derivative
`j(t) (F(t) - c)` at every real `t`, where `F = m.first f`. -/
lemma reduced_d (cf : Continuous f) (c t : ℝ) :
    HasDerivAt (m.reduced f c) (m.j t * (m.first f t-c)) t := by
  rw [mul_sub]
  exact (m.second_d cf t).sub ((m.length_d t).mul_const c)

/-- Reduction of order: for continuous forcing `f` and every constant `c`, the pair
`(m.value f c, m.flux f c)` solves the forced system `y' = z / p`, `z' = q y + f` on `[0, T]`.
This is the existence half of the scalar inverse, for both the initial-value problem (`c = 0`)
and the two-point problem (`c = m.offset f`). -/
theorem equation (cf : Continuous f) (c : ℝ) :
    m.Equation f (m.value f c) (m.flux f c) := by
  intro t h
  have hb := m.bp t h
  have hp := m.pp t h
  have d := m.reduced_d cf c t
  constructor
  · convert (m.db t h).fun_mul d using 1 <;> try rfl
    rw [flux, m.factor _ h]
    field_simp
  · convert ((m.du t h).fun_mul d).add
      (((m.first_d cf t).sub_const c).div (m.db t h) hb.ne') using 1 <;> try rfl
    rw [value, m.factor _ h]
    field_simp
    ring

/-- The reduced unknown vanishes at the left endpoint: `m.reduced f c 0 = 0` for every `f`
and `c`. -/
lemma zero (f : ℝ → ℝ) (c : ℝ) : m.reduced f c 0=0 := by
  simp [reduced,second,length]

/-- Left boundary condition: `m.value f c 0 = 0` for every forcing `f` and constant `c`. -/
lemma left (f : ℝ → ℝ) (c : ℝ) : m.value f c 0=0 := by
  rw [value,m.zero,mul_zero]

/-- With `c = 0` the flux vanishes at the left endpoint: `m.flux f 0 0 = 0`. Together with
`Mode.left` this gives the initial conditions `y(0) = 0`, `p(0) y'(0) = 0`. -/
lemma initial (f : ℝ → ℝ) : m.flux f 0 0=0 := by
  rw [flux,m.zero]
  simp [first]

/-- With the constant `c = m.offset f`, the reduced unknown vanishes at the right endpoint:
`m.reduced f (m.offset f) T = 0`. -/
lemma terminal (f : ℝ → ℝ) : m.reduced f (m.offset f) T=0 := by
  rw [reduced,offset,mul_div_cancel₀ _ m.total.ne',sub_self]

/-- Right boundary condition of the two-point problem: `m.value f (m.offset f) T = 0`. -/
lemma right (f : ℝ → ℝ) : m.value f (m.offset f) T=0 := by
  rw [value,m.terminal,mul_zero]

end Mode

end
end BoussinesqWholePlane.Transverse
