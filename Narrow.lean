import NarrowV
import NarrowP

/-!
# A narrower interval for the full variational value

The integer coefficients are divided into blocks of 64.
The data and all final inequalities can also be checked by
verify_narrow.py independently of the Lean definitions.
-/
namespace Lag.Narrow
open Lag.Packing
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 85000000


theorem bounds : (3099021085:ℝ)/1000000000 < kappa ∧ kappa < (3099029788:ℝ)/1000000000 := by
  simpa only [L,D,U,Int.cast_ofNat] using And.intro lower upper

theorem full_bounds : (3099021085:ℝ)/1000000000 < 2*sSup allLevels ∧
    2*sSup allLevels < (3099029788:ℝ)/1000000000 := by
  rw [full_value]
  exact bounds

#print axioms bounds
#print axioms full_bounds
end Lag.Narrow
