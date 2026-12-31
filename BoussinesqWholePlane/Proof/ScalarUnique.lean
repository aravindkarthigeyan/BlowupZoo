/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.ScalarMode

/-! # Uniqueness from initial and endpoint conditions

For a `Mode` `m` on `[0,T]` (coefficients `p > 0`, `q`, a positive homogeneous solution `b` with
flux `u = p b'`, and `j = 1/(p b²)`), `ScalarMode` constructs, for continuous forcing `f` and a
constant `c`, the explicit solution `(m.value f c, m.flux f c)` of the first-order system
`y' = z/p`, `z' = q y + f` (`Mode.Equation`). This module proves the converse, again for
continuous `f`: any solution `(y, z)` of that system on `[0,T]` with `y 0 = 0` coincides on
`[0,T]` with one of these explicit solutions, with `c` fixed by the second boundary condition.
This is reduction of order: the weighted Wronskian `b z - u y = p (b y' - b' y)` has derivative
`b f`, hence is an explicit primitive, and then `y/b` is determined by its derivative.

## Main results

* `Mode.invariant`: the Wronskian identity `b z - u y = ∫₀ᵗ b f + (b z - u y)(0)` on `[0,T]`.
* `Mode.recover`: a solution with `y 0 = 0` and `b 0 * z 0 = -c` equals
  `(m.value f c, m.flux f c)` on `[0,T]`.
* `Mode.unique_initial`: the initial-value problem `y 0 = 0`, `z 0 = 0` has only the solution
  with `c = 0`.
* `Mode.unique_endpoints`: the two-point problem `y 0 = 0`, `y T = 0` has only the solution with
  `c = m.offset f`.

The two uniqueness theorems are used in `ScalarBoundary`. Companion: the uniqueness assertion of
the weighted scalar inverse in the subsection "An inverse that retains small early values"
(page 27 of the proof companion), whose proof ends with exactly this Wronskian argument.
-/

namespace BoussinesqWholePlane.Transverse
open Set MeasureTheory intervalIntegral
noncomputable section

variable {T K : ℝ} {w f : ℝ → ℝ}
namespace Mode
variable (m : Mode T)

variable {y z : ℝ → ℝ}

/-- Wronskian identity. Let `m` be a `Mode` on `[0,T]`, `f` continuous, and `(y, z)` a solution of
`y' = z/p`, `z' = q y + f` on `[0,T]` (`m.Equation f y z`). Then for every `t ∈ [0,T]`,
`b t * z t - u t * y t = ∫₀ᵗ b s * f s ds + (b 0 * z 0 - u 0 * y 0)`, where `b` is the positive
homogeneous solution of the mode, `u = p b'` its flux, and the integral is `m.first f t`. No
boundary condition on `(y, z)` is assumed. -/
lemma invariant (cf : Continuous f) (h : m.Equation f y z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    m.b t*z t - m.u t*y t = m.first f t + (m.b 0*z 0 - m.u 0*y 0) := by
  let W := fun s => m.b s*z s - m.u s*y s
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt W (m.b s*f s) s := by
    rw [uIcc_of_le ht.1] at hs
    have a : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    obtain ⟨e,g⟩ := h _ a
    convert ((m.db _ a).fun_mul g).sub ((m.du _ a).fun_mul e) using 1
    have := m.pp _ a
    field_simp
    ring
  have k := integral_eq_sub_of_hasDerivAt d ((m.cb.mul cf).intervalIntegrable 0 t)
  exact sub_eq_iff_eq_add.mp k.symm

/-- Reduction of order. Let `m` be a `Mode` on `[0,T]`, `f` continuous, and `(y, z)` a solution of
`y' = z/p`, `z' = q y + f` on `[0,T]` with `y 0 = 0` and `b 0 * z 0 = -c` for a real `c`. Then
for every `t ∈ [0,T]` the pair coincides with the explicit solution of parameter `c`:
`y t = m.value f c t = b t * R t` and `z t = m.flux f c t = u t * R t + (∫₀ᵗ b f - c) / b t`,
where `R t = m.reduced f c t = ∫₀ᵗ j s * (∫₀ˢ b f) ds - c * ∫₀ᵗ j`. -/
lemma recover (cf : Continuous f) (h : m.Equation f y z)
    (left : y 0=0) (c : ℝ) (init : m.b 0*z 0 = -c)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t = m.value f c t ∧ z t = m.flux f c t := by
  have eq (s : ℝ) (hs : s ∈ Icc 0 T) :
      m.b s*z s - m.u s*y s = m.first f s - c := by
    rw [m.invariant cf h s hs,left,mul_zero,sub_zero,init,sub_eq_add_neg]
  let R := y / m.b - m.reduced f c
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt R 0 s := by
    rw [uIcc_of_le ht.1] at hs
    have a : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have hb := m.bp s a
    have hp := m.pp s a
    convert (((h s a).1.div (m.db _ a) hb.ne').sub (m.reduced_d cf c s)) using 1
    rw [←eq s a,m.factor _ a]
    field_simp
    ring
  have k := integral_eq_sub_of_hasDerivAt (f':=fun _ => 0) d
    (continuous_const.intervalIntegrable 0 t)
  have e : y t/m.b t = m.reduced f c t := by
    simp [R,left,m.zero] at k
    exact sub_eq_zero.mp k.symm
  have hb := m.bp t ht
  have l := (div_eq_iff hb.ne').mp e
  refine ⟨by rw [value,l,mul_comm],?_⟩
  rw [flux,←eq t ht,l]
  field_simp
  ring

/-- Uniqueness for the initial-value problem. Let `m` be a `Mode` on `[0,T]`, `f` continuous, and
`(y, z)` a solution of `y' = z/p`, `z' = q y + f` on `[0,T]` with `y 0 = 0` and `z 0 = 0`. Then
for every `t ∈ [0,T]`, `y t = m.value f 0 t` and `z t = m.flux f 0 t`, the explicit solution
with parameter `c = 0`. -/
theorem unique_initial (cf : Continuous f) (h : m.Equation f y z)
    (left : y 0=0) (init : z 0=0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t = m.value f 0 t ∧ z t = m.flux f 0 t :=
  m.recover cf h left 0 (by rw [init,mul_zero,neg_zero]) t ht

/-- Uniqueness for the two-point (Dirichlet) problem. Let `m` be a `Mode` on `[0,T]`, `f`
continuous, and `(y, z)` a solution of `y' = z/p`, `z' = q y + f` on `[0,T]` with `y 0 = 0` and
`y T = 0`. Then for every `t ∈ [0,T]`, `y t = m.value f c t` and `z t = m.flux f c t` with
`c = m.offset f = (∫₀ᵀ j s * (∫₀ˢ b f) ds) / ∫₀ᵀ j`, the unique parameter for which the
explicit solution vanishes at `T`. -/
theorem unique_endpoints (cf : Continuous f) (h : m.Equation f y z)
    (left : y 0=0) (right : y T=0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t = m.value f (m.offset f) t ∧ z t = m.flux f (m.offset f) t := by
  let c := -(m.b 0*z 0)
  have g := m.recover cf h left c (by simp [c])
  have p := (g T ⟨m.time.le,le_rfl⟩).1
  rw [right,value,reduced] at p
  have l := sub_eq_zero.mp ((mul_eq_zero.mp p.symm).resolve_left
    (m.bp T ⟨m.time.le,le_rfl⟩).ne')
  have b : m.offset f = c := by
    rw [offset,l,mul_comm,mul_div_cancel_right₀ _ m.total.ne']
  rw [b]
  exact g _ ht
end Mode

end
end BoussinesqWholePlane.Transverse
