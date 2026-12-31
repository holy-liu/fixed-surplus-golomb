import DataP

/-!
# Window test row and upper bound

The integer coefficients are divided into blocks of 64.
The data and all final inequalities can also be checked by
verify_narrow.py independently of the Lean definitions.
-/
namespace Lag.Narrow
open Lag.Packing
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 85000000

def multiply := decide
  (highBase*blocksBack highBase 64 wData * blocks highBase 64 pData =
   blocks highBase 64 lowwpData + highBase^(64*lowwpData.length) * blocks highBase 64 wpData)
theorem computed : multiply = true := by decide +kernel

theorem mulwp : highBase*horner highBase 0 w * pack highBase p =
    pack highBase (lowwp ++ wp) := by
  apply chunks (k := 64) (A := wData) (C := pData) (L := lowwpData) (Z := wpData)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact of_decide_eq_true computed

theorem sizewp : wp.length = w.length := by decide +kernel

theorem corrwp : wp.length = w.length ∧
    ∀ j < w.length, izero w p j = entry wp j := by
  refine ⟨sizewp,quick (M := highCap) (B := highBase) (l := lowwp) ?_ ?_ sizewp ?_
    ?_ ?_ ?_ ?_ mulwp⟩ <;> decide +kernel

#print axioms corrwp


def testUpper := decide
  (2*D*((mw:ℤ)^2*idot w w + 2*(Q*withIndex 0 w + idot p p - 2*Q*p.sum + 4*parts wp)) <
   U*mw*Q^2)
theorem checkedAbove :
    2*D*((mw:ℤ)^2*idot w w + 2*charge Q w p) < U*mw*Q^2 := by
  rw [charge,total corrwp.1 corrwp.2,efficient]
  exact of_decide_eq_true (show testUpper = true by decide +kernel)

theorem upper : kappa < (U:ℝ)/D := by
  exact from_signed (m := mw) (a := w) (b := p) (Q := Q)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ac_nonneg
    (by decide +kernel) checkedAbove

#print axioms upper
end Lag.Narrow
