import Refine

/-!
# Finite repetitions of a circular auxiliary row

On each lag up to the period only the last copy differs from
circular correlation, and at lag zero the two expressions agree.
-/
noncomputable section
namespace Lag.Circle
open Finset

def circ (q : ℕ) (y : Row) (j : ℕ) :=
  ∑ i ∈ range q, y i * y ((i+j)%q)

def copies (q k : ℕ) (y : Row) : Row :=
  trunc ((k+1)*q) (fun i => y (i%q))

variable {h q k : ℕ} {y : Row}

theorem copies_cut (y : Row) (q k : ℕ) :
    Cut ((k+1)*q) (copies q k y) := trunc_cut _ _

theorem pad (hy : Cut h y) (p : 2*h ≤ q+1) {j : ℕ} (hj : j < h) :
    circ q y j = ac y j := by
  rw [(hy.mono (show h ≤ q by omega)).expand]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < h
  · rw [Nat.mod_eq_of_lt (by omega : i+j < q)]
  · rw [hy i (by omega),zero_mul,zero_mul]

theorem zero (hy : Cut q y) : circ q y 0 = ac y 0 := by
  rw [hy.expand]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem residue (a i q : ℕ) : (a*q+i)%q = i%q := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_right]

theorem repeated (hy : Cut q y) (k : ℕ) {j : ℕ} (hj : j ≤ q) :
    ac (copies q k y) j = (k:ℝ)*circ q y j + ac y j := by
  have at_last (i) : copies q k y (k*q+i) = y i := by
    rw [copies,trunc,Nat.succ_mul]
    by_cases hi : i < q
    · rw [if_pos (by omega : k*q+i < k*q+q),residue,Nat.mod_eq_of_lt hi]
    · rw [if_neg (by omega : ¬k*q+i < k*q+q),hy i (by omega)]
  rw [(copies_cut y q k).expand,Nat.succ_mul,sum_range_add,rectangles,hy.expand]
  congr 1
  · have e (a) (ha : a ∈ range k) :
        ∑ i ∈ range q, copies q k y (a*q+i)*copies q k y (a*q+i+j) =
          circ q y j := by
      have le := Nat.mul_le_mul_right q (show a+1 ≤ k from mem_range.mp ha)
      rw [Nat.succ_mul] at le
      apply sum_congr rfl
      intro i hi
      have ih := mem_range.mp hi
      unfold copies trunc
      rw [Nat.succ_mul,if_pos (show a*q+i < k*q+q by omega),
        if_pos (show a*q+i+j < k*q+q by omega),Nat.add_assoc (a*q)]
      dsimp only
      rw [residue,residue,
        Nat.mod_eq_of_lt ih]
    rw [sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  · apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc (k*q),at_last,at_last]

theorem scale_copies (hy : Cut q y) (k : ℕ) :
    ∃ z, Cut ((k+1)*q) z ∧ ac z 0 = ac y 0 ∧
      ∀ j ≤ q, ac z j = circ q y j + (ac y j - circ q y j) / ((k:ℝ)+1) := by
  have p : 0 < (k:ℝ)+1 := by positivity
  let a := Real.sqrt ((k:ℝ)+1)⁻¹
  have e (j) (hj : j ≤ q) :
      ac (scale a (copies q k y)) j =
        circ q y j + (ac y j - circ q y j) / ((k:ℝ)+1) := by
    rw [(copies_cut y q k).scale_ac,repeated hy k hj]
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  exact ⟨_,(copies_cut y q k).scale a,
    by rw [e 0 (Nat.zero_le _),zero hy,sub_self,zero_div,add_zero],e⟩

#print axioms pad
#print axioms repeated
#print axioms scale_copies
end Lag.Circle
