import SiteCases
import SiteNext
import Seven
import Witness

/-!
# Exact values obtained by meeting upper and lower certificates
-/
namespace Rulers
open Exact Site.Details

theorem one : diameter 1 = 1 := by
  apply Nat.le_antisymm upper1
  obtain ⟨g,A,pos,size,sub,_⟩ := (minimum (by decide : 0 < 1)).1
  have h := Finset.card_le_card sub
  rw [Finset.card_range,size] at h
  omega

#print axioms one

theorem exact2 : diameter 2 = 3 :=
  Nat.le_antisymm upper2 (Nat.succ_le_of_lt bound2)

#print axioms exact2

theorem exact3 : diameter 3 = 6 :=
  Nat.le_antisymm upper3 (Nat.succ_le_of_lt bound3)

#print axioms exact3

theorem exact4 : diameter 4 = 9 :=
  Nat.le_antisymm upper4 (Nat.succ_le_of_lt bound4)

#print axioms exact4

theorem exact5 : diameter 5 = 13 :=
  Nat.le_antisymm upper5 (Nat.succ_le_of_lt bound5)

#print axioms exact5

theorem exact6 : diameter 6 = 16 :=
  Nat.le_antisymm upper6 (Nat.succ_le_of_lt bound6)

#print axioms exact6

theorem exact7 : diameter 7 = 20 :=
  Nat.le_antisymm upper7 (Nat.succ_le_of_lt Seven.lower)

#print axioms exact7

theorem exact8 : diameter 8 = 23 :=
  Nat.le_antisymm upper8 (Nat.succ_le_of_lt bound8)

#print axioms exact8

theorem exact9 : diameter 9 = 26 :=
  Nat.le_antisymm upper9 (Nat.succ_le_of_lt bound9)

#print axioms exact9

theorem exact10 : diameter 10 = 30 :=
  Nat.le_antisymm upper10 (Nat.succ_le_of_lt bound10)

#print axioms exact10

theorem exact11 : diameter 11 = 33 :=
  Nat.le_antisymm upper11 (Nat.succ_le_of_lt bound11)

#print axioms exact11

theorem exact12 : diameter 12 = 37 :=
  Nat.le_antisymm upper12 (Nat.succ_le_of_lt bound12)

#print axioms exact12

theorem exact13 : diameter 13 = 40 :=
  Nat.le_antisymm upper13 (Nat.succ_le_of_lt bound13)

#print axioms exact13

theorem exact14 : diameter 14 = 44 :=
  Nat.le_antisymm upper14 (Nat.succ_le_of_lt bound14)

#print axioms exact14

theorem exact15 : diameter 15 = 48 :=
  Nat.le_antisymm upper15 (Nat.succ_le_of_lt bound15)

#print axioms exact15

theorem exact16 : diameter 16 = 51 :=
  Nat.le_antisymm upper16 (Nat.succ_le_of_lt bound16)

#print axioms exact16

theorem exact17 : diameter 17 = 55 :=
  Nat.le_antisymm upper17 (Nat.succ_le_of_lt bound17)

#print axioms exact17

theorem exact18 : diameter 18 = 58 :=
  Nat.le_antisymm upper18 (Nat.succ_le_of_lt bound18)

#print axioms exact18

theorem exact19 : diameter 19 = 62 :=
  Nat.le_antisymm upper19 (Nat.succ_le_of_lt bound19)

#print axioms exact19

theorem exact20 : diameter 20 = 66 :=
  Nat.le_antisymm upper20 (Nat.succ_le_of_lt bound20)

#print axioms exact20

theorem exact21 : diameter 21 = 69 :=
  Nat.le_antisymm upper21 (Nat.succ_le_of_lt bound21)

#print axioms exact21

theorem exact22 : diameter 22 = 73 :=
  Nat.le_antisymm upper22 (Nat.succ_le_of_lt bound22)

#print axioms exact22

theorem exact23 : diameter 23 = 77 :=
  Nat.le_antisymm upper23 (Nat.succ_le_of_lt bound23)

#print axioms exact23
end Rulers
