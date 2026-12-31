import FastBounds
import Circular

/-!
# Additive constants for the circular model

At the width and period used for finite transforms, the loss is
at most 121/(27m²). The last two results separate this comparison
from the implementation of inexact projection.
-/
noncomputable section
namespace Lag.Circle
open Finset

theorem loss {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ sSup allLevels - cyclic m (2*m^2) (4*m^2) ∧
    sSup allLevels - cyclic m (2*m^2) (4*m^2) ≤ 121/(27*(m:ℝ)^2) := by
  have mp : 0 < m := by omega
  have q : 2*(2*m^2) ≤ 4*m^2+1 := by omega
  have a := (sandwich hm le_rfl q).1
  refine ⟨sub_nonneg.mpr a,?_⟩
  rw [full_value]
  have u := above mp le_rfl q
  push_cast at u
  have e : 121/(27*(m:ℝ)^2) = 31/(27*(m:ℝ)^2) +
      40*(m:ℝ)^2/(3*(2*(m:ℝ)^2)^2) := by field_simp; ring
  rw [e]
  linarith [Quick.grid_gap hm]

theorem rounding {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (iter : 0 ≤ cyclic m (2*m^2) (4*m^2)/m - a)
    (err : cyclic m (2*m^2) (4*m^2)/m - a ≤ 1/(4*(m:ℝ)^3))
    (rnd : |b-a| ≤ 1/(8*(m:ℝ)^3)) :
    0 ≤ 2*sSup allLevels - 2*m*(b-1/(8*(m:ℝ)^3)) ∧
    2*sSup allLevels - 2*m*(b-1/(8*(m:ℝ)^3)) < 10/(m:ℝ)^2 := by
  have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨l,u⟩ := loss hm
  obtain ⟨r,s⟩ := abs_le.mp rnd
  constructor
  · rw [sub_nonneg,le_div_iff₀ p] at iter
    linarith [mul_le_mul_of_nonneg_left s p.le]
  · have h : 2*(m:ℝ)*(1/(4*(m:ℝ)^3)+2*(1/(8*(m:ℝ)^3))) +
        2*(121/(27*(m:ℝ)^2)) < 10/(m:ℝ)^2 := by
      field_simp
      norm_num
    rw [sub_le_iff_le_add,div_le_iff₀ p] at err
    linarith [mul_le_mul_of_nonneg_left r p.le]

theorem step_budget (m : ℝ) (hm : 0 < m) :
    8/(4096*m^4*(1/(64*m)))+20*(1/(16384*m^4))/(1/(64*m)) < 1/(4*m^3) := by
  field_simp
  norm_num

#print axioms loss
#print axioms rounding
#print axioms step_budget
end Lag.Circle
