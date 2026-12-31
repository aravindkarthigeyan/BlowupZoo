/-
Copyright (c) 2026 aravindkarthigeyan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aravindkarthigeyan
-/
import BoussinesqWholePlane.Proof.Window

/-! # Advancing the return clock

A `ShearWindow m s δ L ρ` (see `BoussinesqWholePlane.Proof.Window`) places a nearly nilpotent
shear on the stretch `[s, s + 3/(δρ)]` of a trajectory `m : Motion T M H β`, parametrized by the
window variable `x ∈ [0, 3]` through the affine clock `t = clock s δ ρ x = s + x/(δρ)`. This
module pulls the abstract return event of `LocalShear.Incident.occurrence` back along the clock
and states it in the physical time of the trajectory: the angular amplitude `m.A` vanishes at a
time `t` strictly between `s + 1` and `s + 3/(δρ)`, and the gradient amplitude `m.gain = |k| B`
at `t` is at least `exp (1/(32 √δ))/2` times each of its values on `[0, s + 1]` and at least
`1/12` of each of its values on `[0, s + 3/(δρ)]` (before or after `t`).

## Main results

* `ShearWindow.clock_strict`: the clock `x ↦ s + x/(δρ)` is strictly increasing.
* `ShearWindow.next`: existence of the return time, with its location, the vanishing of `m.A`
  and the two comparisons of `m.gain`.
-/

namespace BoussinesqWholePlane.Return
open Set
noncomputable section
variable {T M H β : ℝ}
variable {δ L ρ s : ℝ} {m : Motion T M H β}
namespace ShearWindow
variable (h : ShearWindow m s δ L ρ)

open LocalShear.Incident

include h

/-- For a shear window `h : ShearWindow m s δ L ρ` (which gives `0 < δρ`), the clock
`x ↦ clock s δ ρ x = s + x/(δρ)` from the window variable to trajectory time is strictly
increasing on `ℝ`. -/
lemma clock_strict : StrictMono (clock s δ ρ) :=
  clock_strictMono h.a_pos

/-- The normalized return, including the early gain relative to every
time up to `s + 1`. No hypothesis beyond the window `h` is needed: positivity of `B` on `[0, T]`
follows from the trajectory itself (`Motion.positive`), and nothing is assumed about the angular
amplitude `m.A` at the start of the window.

Precisely: for a shear window `h : ShearWindow m s δ L ρ` on a trajectory `m : Motion T M H β`
there is a window variable `x` such that, writing `t = clock s δ ρ x = s + x/(δρ)`,
* `x` is a return `Event` of the local shear `h.localData` for the pair `(m.A, m.B)` read in
  the window variable (so `x ∈ (19/10, 21/10)` is a simple zero of `m.A ∘ clock s δ ρ` with a
  sign change from positive to negative, together with the inclination, size and pressure-sign
  information recorded in `LocalShear.Incident.Event`);
* `s + 1 < t < s + 3/(δρ)` and `m.A t = 0`;
* `exp (1/(32 √δ)) * m.gain y ≤ 2 * m.gain t` for every `y ∈ [0, s + 1]`;
* `m.gain y ≤ 12 * m.gain t` for every `y ∈ [0, s + 3/(δρ)]`.
Here `m.gain = |k| B` is the gradient amplitude of the trajectory. The only hypotheses are those
packaged in `h` and `m`. -/
theorem next :
    ∃ x, Event h.localData (m.A ∘ clock s δ ρ) (m.B ∘ clock s δ ρ) x ∧
      s+1 < clock s δ ρ x ∧ clock s δ ρ x < s+3/(δ*ρ) ∧
      m.A (clock s δ ρ x)=0 ∧
      (∀ y ∈ Icc 0 (s+1), Real.exp (1/(32*Real.sqrt δ))*m.gain y ≤
        2*m.gain (clock s δ ρ x)) ∧
      (∀ y ∈ Icc 0 (s+3/(δ*ρ)), m.gain y ≤ 12*m.gain (clock s δ ρ x)) := by
  obtain ⟨x,e⟩ := h.incident.occurrence h.small
  have s₁ : δ*ρ ≤ 1 := by
    have a := (h.incident.to_shear h.small).toAmplitude
    exact a.width.trans a.short
  have m₁ : δ*ρ < x := by linarith [e.time.1]
  have m₂ : x < 3 := by linarith [e.time.2]
  have r : clock s δ ρ (δ*ρ) = s+1 := by rw [clock,div_self h.a_pos.ne']
  have c := h.clock_strict m₁
  rw [r] at c
  have d := h.clock_strict m₂
  have i := h.map_time x ⟨h.a_pos.le.trans m₁.le,m₂.le⟩
  have q : s+1 ∈ Icc (0:ℝ) T :=
    ⟨add_nonneg h.start zero_le_one,c.le.trans i.2⟩
  refine ⟨x,e,c,d,e.root,?_,?_⟩
  · intro y hy
    have g := e.gain
    change Real.exp _ * m.gain (clock s δ ρ (δ*ρ)) ≤ m.gain (clock s δ ρ x) at g
    rw [r] at g
    have o := m.growth y (s+1) ⟨hy.1,hy.2.trans q.2⟩ q hy.2
    linarith only [g,mul_le_mul_of_nonneg_left o
      (Real.exp_pos (1/(32*Real.sqrt δ))).le]
  intro y hy
  rcases le_total y (clock s δ ρ x) with l|l
  · have u := m.growth _ _ ⟨hy.1,hy.2.trans h.finish⟩ i l
    linarith only [u,m.compare.positive _ i]
  let z := (y-s)*(δ*ρ)
  have j : clock s δ ρ z = y := by
    unfold clock z
    rw [mul_div_cancel_right₀ _ h.a_pos.ne']
    ring
  have k : z ∈ Icc x 3 := by
    have l' : clock s δ ρ x ≤ clock s δ ρ z := by rw [j]; exact l
    have m' : clock s δ ρ z ≤ clock s δ ρ 3 := by rw [j]; exact hy.2
    exact ⟨h.clock_strict.le_iff_le.mp l',h.clock_strict.le_iff_le.mp m'⟩
  have a := e.later z k
  change m.gain (clock s δ ρ z) ≤ 12*m.gain (clock s δ ρ x) at a
  rwa [j] at a

end ShearWindow

end
end BoussinesqWholePlane.Return
