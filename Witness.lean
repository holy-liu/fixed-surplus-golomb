import Exact

/-!
# Concrete diameter witnesses
-/
namespace Rulers
open Finset Exact
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 20000000

def flagged (z i : ℕ) := (z / 2^i) % 2 == 1

def check (b n z : ℕ) (a : List ℕ) : Bool :=
  decide (0 < b) && decide (b < a.length) && decide a.Nodup &&
  a.all (fun i => decide (i ≤ n)) &&
  a.all (flagged z) &&
  (List.range n).all (fun j =>
    decide ((a.filter (fun i => flagged z (i + (j+1)))).length + b ≤ a.length))

theorem sound {b n z : ℕ} {a : List ℕ} (h : check b n z a = true) :
    diameter b ≤ n := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hb,size⟩,nod⟩,sub⟩,mark⟩,lag⟩ := h
  apply (allDiameters hb n).mp
  refine ⟨a.length-b,a.toFinset,by omega,?_,?_,?_⟩
  · rw [List.toFinset_card_of_nodup nod]
    omega
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (sub i (List.mem_toFinset.mp hi)))
  rintro (_|j) pos
  · omega
  by_cases hj : j < n
  · let t := a.filter (fun i => flagged z (i + (j+1)))
    have e : hits a.toFinset (j+1) ⊆ t.toFinset := by
      intro i hi
      obtain ⟨p,q⟩ := mem_filter.mp hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp p,mark _ (List.mem_toFinset.mp q)⟩)
    apply le_trans (card_le_card e)
    rw [List.toFinset_card_of_nodup (nod.filter _)]
    exact Nat.le_sub_of_add_le (lag j hj)
  · have e : hits a.toFinset (j+1) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro i hi
      have := sub _ (List.mem_toFinset.mp (mem_filter.mp hi).2)
      omega
    simp [e]

#print axioms sound

def a1 : List ℕ := [0, 1]

theorem upper1 : diameter 1 ≤ 1 :=
  sound (z := 3) (a := a1) (by decide +kernel)

#print axioms upper1

def a2 : List ℕ := [0, 2, 3]

theorem upper2 : diameter 2 ≤ 3 :=
  sound (z := 13) (a := a2) (by decide +kernel)

#print axioms upper2

def a3 : List ℕ := [0, 1, 3, 5, 6]

theorem upper3 : diameter 3 ≤ 6 :=
  sound (z := 107) (a := a3) (by decide +kernel)

#print axioms upper3

def a4 : List ℕ := [0, 1, 3, 5, 8, 9]

theorem upper4 : diameter 4 ≤ 9 :=
  sound (z := 811) (a := a4) (by decide +kernel)

#print axioms upper4

def a5 : List ℕ := [0, 1, 3, 5, 6, 7, 10, 12, 13]

theorem upper5 : diameter 5 ≤ 13 :=
  sound (z := 13547) (a := a5) (by decide +kernel)

#print axioms upper5

def a6 : List ℕ := [0, 1, 3, 4, 7, 9, 11, 14, 15, 16]

theorem upper6 : diameter 6 ≤ 16 :=
  sound (z := 117403) (a := a6) (by decide +kernel)

#print axioms upper6

def a7 : List ℕ := [0, 1, 2, 6, 8, 10, 11, 13, 16, 17, 20]

theorem upper7 : diameter 7 ≤ 20 :=
  sound (z := 1256775) (a := a7) (by decide +kernel)

#print axioms upper7

def a8 : List ℕ := [0, 1, 2, 4, 6, 9, 11, 12, 15, 16, 18, 21, 22, 23]

theorem upper8 : diameter 8 ≤ 23 :=
  sound (z := 15047255) (a := a8) (by decide +kernel)

#print axioms upper8

def a9 : List ℕ := [0, 1, 3, 4, 8, 9, 11, 14, 15, 17, 19, 21, 24, 25, 26]

theorem upper9 : diameter 9 ≤ 26 :=
  sound (z := 120245019) (a := a9) (by decide +kernel)

#print axioms upper9

def a10 : List ℕ := [0, 1, 2, 3, 6, 8, 9, 11, 12, 15, 16, 19, 21, 23, 25, 28, 29, 30]

theorem upper10 : diameter 10 ≤ 30 :=
  sound (z := 1923717967) (a := a10) (by decide +kernel)

#print axioms upper10

def a11 : List ℕ := [0, 1, 2, 4, 7, 9, 10, 13, 15, 17, 20, 21, 22, 25, 26, 29, 31, 32, 33]

theorem upper11 : diameter 11 ≤ 33 :=
  sound (z := 15677433495) (a := a11) (by decide +kernel)

#print axioms upper11

def a12 : List ℕ := [0, 1, 2, 4, 5, 7, 10, 12, 14, 16, 19, 20, 23, 25, 26, 29, 30, 34, 35, 36, 37]

theorem upper12 : diameter 12 ≤ 37 :=
  sound (z := 259419362487) (a := a12) (by decide +kernel)

#print axioms upper12

def a13 : List ℕ := [0, 1, 2, 4, 7, 9, 10, 12, 15, 16, 19, 20, 22, 24, 26, 28, 29, 32, 33, 37, 38, 39, 40]

theorem upper13 : diameter 13 ≤ 40 :=
  sound (z := 2075364267671) (a := a13) (by decide +kernel)

#print axioms upper13

def a14 : List ℕ := [0, 1, 3, 4, 7, 10, 11, 12, 15, 16, 17, 20, 23, 25, 26, 28, 30, 32, 34, 36, 37, 41, 42, 43, 44]

theorem upper14 : diameter 14 ≤ 44 :=
  sound (z := 33214434614427) (a := a14) (by decide +kernel)

#print axioms upper14

def a15 : List ℕ := [0, 1, 2, 3, 6, 7, 11, 12, 14, 15, 18, 19, 22, 24, 25, 27, 30, 32, 34, 36, 38, 40, 41, 45, 46, 47, 48]

theorem upper15 : diameter 15 ≤ 48 :=
  sound (z := 531430451763407) (a := a15) (by decide +kernel)

#print axioms upper15

def a16 : List ℕ := [0, 1, 2, 3, 5, 8, 10, 12, 14, 16, 17, 20, 22, 23, 25, 29, 30, 33, 34, 37, 39, 40, 43, 44, 48, 49, 50, 51]

theorem upper16 : diameter 16 ≤ 51 :=
  sound (z := 4250327063942447) (a := a16) (by decide +kernel)

#print axioms upper16

def a17 : List ℕ := [0, 1, 2, 3, 5, 8, 9, 11, 14, 16, 18, 20, 25, 26, 28, 30, 33, 34, 37, 38, 41, 43, 44, 47, 48, 52, 53, 54, 55]

theorem upper17 : diameter 17 ≤ 55 :=
  sound (z := 68005233708845871) (a := a17) (by decide +kernel)

#print axioms upper17

def a18 : List ℕ := [0, 1, 2, 3, 5, 9, 10, 12, 14, 16, 19, 20, 22, 25, 26, 27, 31, 32, 34, 36, 37, 40, 42, 44, 45, 48, 49, 52, 55, 56, 57, 58]

theorem upper18 : diameter 18 ≤ 58 :=
  sound (z := 545838483979720239) (a := a18) (by decide +kernel)

#print axioms upper18

def a19 : List ℕ := [0, 1, 2, 5, 6, 7, 10, 13, 14, 17, 19, 20, 22, 24, 27, 29, 30, 33, 34, 35, 38, 40, 42, 44, 46, 49, 50, 52, 53, 58, 59, 60, 61, 62]

theorem upper19 : diameter 19 ≤ 62 :=
  sound (z := 8950435104708781287) (a := a19) (by decide +kernel)

#print axioms upper19

def a20 : List ℕ := [0, 1, 2, 3, 4, 7, 9, 11, 13, 16, 17, 18, 21, 22, 26, 28, 29, 30, 33, 35, 36, 39, 42, 43, 44, 47, 48, 50, 53, 54, 56, 58, 61, 63, 64, 65, 66]

theorem upper20 : diameter 20 ≤ 66 :=
  sound (z := 141045312692064561823) (a := a20) (by decide +kernel)

#print axioms upper20

def a21 : List ℕ := [0, 1, 2, 3, 5, 8, 10, 12, 13, 16, 17, 19, 23, 24, 25, 29, 30, 32, 34, 35, 38, 40, 42, 43, 46, 47, 49, 52, 53, 56, 57, 59, 61, 65, 66, 67, 68, 69]

theorem upper21 : diameter 21 ≤ 69 :=
  sound (z := 1146810908594724877615) (a := a21) (by decide +kernel)

#print axioms upper21

def a22 : List ℕ := [0, 1, 2, 3, 4, 7, 10, 11, 13, 14, 16, 20, 21, 22, 26, 28, 29, 32, 34, 36, 37, 39, 40, 44, 45, 47, 49, 51, 53, 54, 56, 58, 61, 62, 66, 67, 70, 71, 72, 73]

theorem upper22 : diameter 22 ≤ 73 :=
  sound (z := 17937543088382873267359) (a := a22) (by decide +kernel)

#print axioms upper22

def a23 : List ℕ := [0, 1, 2, 3, 5, 8, 10, 11, 14, 15, 17, 18, 23, 24, 25, 26, 28, 30, 32, 34, 38, 39, 41, 42, 45, 46, 49, 50, 52, 54, 55, 58, 60, 63, 64, 65, 69, 70, 72, 74, 75, 76, 77]

theorem upper23 : diameter 23 ≤ 77 :=
  sound (z := 289901307990905996102959) (a := a23) (by decide +kernel)

#print axioms upper23
end Rulers
