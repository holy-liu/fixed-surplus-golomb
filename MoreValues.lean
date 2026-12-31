import Values
import MoreMarks

/-!
# Six further exact values and one interval
-/
namespace Rulers
open Exact Site.Details

theorem interval27 : 91 ≤ diameter 27 ∧ diameter 27 ≤ 92 :=
  ⟨Nat.succ_le_of_lt bound27,upper27⟩

#print axioms interval27

theorem exact24 : diameter 24 = 80 :=
  Nat.le_antisymm upper24 (Nat.succ_le_of_lt bound24)

#print axioms exact24

theorem exact25 : diameter 25 = 84 :=
  Nat.le_antisymm upper25 (Nat.succ_le_of_lt bound25)

#print axioms exact25

theorem exact26 : diameter 26 = 88 :=
  Nat.le_antisymm upper26 (Nat.succ_le_of_lt bound26)

#print axioms exact26

theorem exact28 : diameter 28 = 95 :=
  Nat.le_antisymm upper28 (Nat.succ_le_of_lt bound28)

#print axioms exact28

theorem exact29 : diameter 29 = 99 :=
  Nat.le_antisymm upper29 (Nat.succ_le_of_lt bound29)

#print axioms exact29

theorem exact30 : diameter 30 = 103 :=
  Nat.le_antisymm upper30 (Nat.succ_le_of_lt bound30)

#print axioms exact30
end Rulers
