/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Span
import BoussinesqWholePlane.Proof.Jacobi

/-! # Poincaré inequality in time for vector-valued paths

For a path `Y : ℝ → V` in a complete real normed space `V` (in particular a Hilbert space) with
continuous derivative `v`, this module proves the elementary Cauchy–Schwarz bounds that control
`Y` by the kinetic integral `∫ ‖v‖²`, ending with the Poincaré inequality
`6 ∫₀ᵀ ‖Y‖² ≤ T² ∫₀ᵀ ‖v‖²` for paths vanishing at both ends of `[0,T]`. The constants depend
only on the length of the time interval, not on `V` (so neither on its dimension nor on any
spatial volume). The inequality is the time estimate behind the coercivity of the Jacobi
operator (`Endpoint.Curve.energy` in `Proof.JacobiEnergy`; companion page 18, "Coercivity and
surjectivity").

## Main results

* `kinetic_interval`: `‖Y b - Y a‖² ≤ (b-a) ∫_a^b ‖v‖²`.
* `kinetic_point`: `T ‖Y x‖² ≤ x (T-x) ∫₀ᵀ ‖v‖²` for a path with `Y 0 = Y T = 0`.
* `time_poincare`: `6 ∫₀ᵀ ‖Y‖² ≤ T² ∫₀ᵀ ‖v‖²` for a path with `Y 0 = Y T = 0`.
-/
namespace BoussinesqWholePlane
open MeasureTheory Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
variable {Y v : ℝ → V} {a b T : ℝ}

/-- Cauchy–Schwarz bound for the increment of a path: if `a ≤ b`, `v : ℝ → V` is continuous
(`V` a complete real normed space) and `Y` has derivative `v t` at every `t ∈ [a,b]`, then
`‖Y b - Y a‖² ≤ (b-a) ∫_a^b ‖v t‖² dt`. -/
theorem kinetic_interval (h : a ≤ b) (c : Continuous v)
    (d : ∀ t ∈ Icc a b, HasDerivAt Y (v t) t) :
    ‖Y b - Y a‖^2 ≤ (b-a) * ∫ t in a..b, ‖v t‖^2 := by
  have e : (∫ t in a..b, v t) = Y b - Y a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le h])
      (c.intervalIntegrable _ _)
  rw [← e]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm h) 2).trans
  have cs := sq_integral_mul (μ:=volume.restrict (Icc a b))
    (f:=fun _ => 1) (g:=fun t => ‖v t‖)
    continuous_const.integrableOn_Icc
    ((continuous_const.mul c.norm).integrableOn_Icc) ((c.norm.pow 2).integrableOn_Icc)
  simp only [one_mul,one_pow,setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul,
    mul_one] at cs
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    setIntegral_congr_set Ioc_ae_eq_Icc,setIntegral_congr_set Ioc_ae_eq_Icc]
  exact cs

/-- Pointwise bound for a path pinned at both ends, in a complete real normed space: if `v` is
continuous, `Y` has derivative `v t` at every `t ∈ [0,T]` and `Y 0 = Y T = 0`, then for every
`x ∈ [0,T]`
`T ‖Y x‖² ≤ x (T-x) ∫₀ᵀ ‖v t‖² dt`. It is obtained by applying `kinetic_interval` on `[0,x]`
and on `[x,T]` and combining the two bounds with weights `T-x` and `x`. -/
theorem kinetic_point (c : Continuous v) (d : ∀ t ∈ Icc 0 T, HasDerivAt Y (v t) t)
    (a₀ : Y 0 = 0) (aT : Y T = 0) (x : ℝ) (hx : x ∈ Icc 0 T) :
    T * ‖Y x‖^2 ≤ x*(T-x) * ∫ t in (0:ℝ)..T, ‖v t‖^2 := by
  have p := kinetic_interval hx.1 c (Y:=Y)
    (fun t ht => d t ⟨ht.1,ht.2.trans hx.2⟩)
  have q := kinetic_interval hx.2 c (Y:=Y)
    (fun t ht => d t ⟨hx.1.trans ht.1,ht.2⟩)
  rw [a₀,sub_zero,sub_zero] at p
  rw [aT,zero_sub,norm_neg] at q
  rw [← intervalIntegral.integral_add_adjacent_intervals (f:=fun t => ‖v t‖^2)
    ((c.norm.pow 2).intervalIntegrable 0 x) ((c.norm.pow 2).intervalIntegrable x T)]
  linarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hx.2),mul_le_mul_of_nonneg_left q hx.1]

/-- Poincaré inequality in time with constant `T²/6`: if `0 < T`, `Y` and `v` are continuous
paths in a complete real normed space, `Y` has derivative `v t` at every `t ∈ [0,T]` and
`Y 0 = Y T = 0`, then `6 ∫₀ᵀ ‖Y t‖² dt ≤ T² ∫₀ᵀ ‖v t‖² dt`. It follows by integrating
`kinetic_point` over `[0,T]`, using `∫₀ᵀ x (T-x) dx = T³/6`; it is the time estimate used in
the coercivity bound `Endpoint.Curve.energy`. -/
theorem time_poincare (ht : 0 < T) (c : Continuous v) (s : Continuous Y)
    (d : ∀ t ∈ Icc 0 T, HasDerivAt Y (v t) t) (a₀ : Y 0 = 0) (aT : Y T = 0) :
    6 * (∫ t in (0:ℝ)..T, ‖Y t‖^2) ≤ T^2 * ∫ t in (0:ℝ)..T, ‖v t‖^2 := by
  have h := intervalIntegral.integral_mono_on (f:=fun t => T * ‖Y t‖^2) (μ:=volume) ht.le
    ((continuous_const.mul (s.norm.pow 2)).intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x*(T-x)*(∫ t in (0:ℝ)..T, ‖v t‖^2)) by fun_prop
       ).intervalIntegrable _ _) (kinetic_point c d a₀ aT)
  have i : (∫ x in (0:ℝ)..T, x*(T-x)) = T^3/6 := by
    simp_rw [show ∀ x : ℝ, x*(T-x) = x*T - x^2 by intro x; ring]
    rw [intervalIntegral.integral_sub (f:=fun x => x*T) (g:=fun x => x^2)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,integral_id,integral_pow]
    norm_num
    ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,i] at h
  apply le_of_mul_le_mul_left _ ht
  linarith

end BoussinesqWholePlane
