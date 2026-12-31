import DataW

/-!
# Signed window and its autocorrelations

The integer coefficients are divided into blocks of 64.
The data and all final inequalities can also be checked by
verify_narrow.py independently of the Lean definitions.
-/
namespace Lag.Narrow
open Lag.Packing
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 85000000

def testww :=
  matchBlocks 64 highBase highCap wData wData lowwwData wwData

theorem checkedww : testww = true := by decide +kernel

theorem corrww : ww.length = w.length ∧
    ∀ j < w.length, izero w w j = entry ww j :=
  match_exact (k := 64) (B := highBase) (M := highCap)
    (A := wData) (C := wData) (L := lowwwData) (Z := wwData) checkedww

#print axioms corrww


def testPos := ww.all fun v => decide (0 ≤ v)
theorem ac_nonneg : ∀ i < w.length, 0 ≤ izero w w i := by
  apply positive_acs corrww.1 corrww.2
  exact (show testPos = true by decide +kernel)

#print axioms ac_nonneg
end Lag.Narrow
