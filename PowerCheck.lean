import SignedBound

/-!
# Certifying a complete list of signed correlations by one product

An integer base exceeds twice the absolute bound on the diagonal sums.
Matching the packed integers therefore identifies every coefficient.
Only the nonnegative shifts are used, but we check the entire product.
-/

namespace Lag.Packing
open Finset
variable {n : ℕ} {B M : ℤ} {a b z : List ℤ}

def pack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x + B * pack B xs

def back (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | x::xs => x*B^xs.length + back B xs

def digits (B : ℤ) (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range n, f j * B^j

theorem pack_eq (B : ℤ) (z : List ℤ) : pack B z = digits B z.length (entry z) := by
  induction z with
  | nil => simp [pack,digits]
  | cons x xs ih =>
    rw [pack,ih]
    simp only [digits,List.length_cons,sum_range_succ',entry,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,pow_zero,mul_one,pow_succ,mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem back_eq (B : ℤ) (a : List ℤ) :
    B * back B a = ∑ i ∈ range a.length, entry a i * B^(a.length-i) := by
  induction a with
  | nil => simp [back]
  | cons x xs ih =>
    rw [back,mul_add,ih,List.length_cons,sum_range_succ']
    simp only [entry,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      Nat.add_sub_add_right,Nat.sub_zero,pow_succ]
    ring

theorem digits_zero (hB : 0 < B) (f : ℕ → ℤ)
    (sm : ∀ j < n, |f j| < B) (eq : digits B n f = 0) :
    ∀ j < n, f j = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : digits B n (fun j => f (j+1)) * B + f 0 = 0 := by
      unfold digits at eq ⊢
      rw [sum_range_succ'] at eq
      simpa only [pow_zero,mul_one,pow_succ,mul_assoc,sum_mul] using eq
    have head : f 0 = 0 := by
      have x := abs_lt.mp (sm 0 (by omega))
      let t := digits B n (fun j => f (j+1))
      change t*B + f 0 = 0 at e
      rcases lt_trichotomy t 0 with hn|hz|hp
      · have := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hB.le
        linarith
      · rw [hz,zero_mul,zero_add] at e
        exact e
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hB.le
        linarith
    rw [head,add_zero] at e
    intro j hj
    cases j with
    | zero => exact head
    | succ j =>
      exact ih (fun k => f (k+1)) (fun k hk => sm _ (by omega))
        ((mul_eq_zero.mp e).resolve_right hB.ne') j (by omega)

theorem digits_unique (hB : 0 < B) (f g : ℕ → ℤ)
    (sm : ∀ j < n, 2*|f j| < B) (sn : ∀ j < n, 2*|g j| < B)
    (eq : digits B n f = digits B n g) :
    ∀ j < n, f j = g j := by
  have e : digits B n (fun j => f j - g j) = 0 := by
    simp only [digits, sub_mul,sum_sub_distrib] at eq ⊢
    exact sub_eq_zero.mpr eq
  have small (j) (hj : j < n) : |f j-g j| < B := by
    linarith [abs_sub (f j) (g j),sm j hj,sn j hj]
  exact fun j hj => sub_eq_zero.mp (digits_zero hB _ small e j hj)

def diagonal (a b : List ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ range a.length, ∑ j ∈ range b.length,
      if a.length - i + j = r then entry a i * entry b j else 0

theorem product (B : ℤ) (hb : b.length = a.length) :
    B*back B a * pack B b = digits B (2*a.length) (diagonal a b) := by
  rw [back_eq,pack_eq]
  unfold digits diagonal
  rw [sum_mul]
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s := range (2*a.length))]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (2*a.length))]
  refine sum_congr rfl fun j hj => ?_
  have h : a.length-i+j ∈ range (2*a.length) := by
    simp only [mem_range] at hi hj ⊢
    omega
  simp only [ite_mul,zero_mul,sum_ite_eq,h,if_true,pow_add]
  ring

theorem diag_high (hb : b.length = a.length) (j : ℕ) :
    diagonal a b (a.length+j) = izero a b j := by
  rw [izero,← list_dot,diagonal]
  refine sum_congr rfl fun i hi => ?_
  have e (k : ℕ) : a.length-i+k=a.length+j ↔ k=j+i := by
    simp only [mem_range] at hi
    omega
  simp only [e,sum_ite_eq',entry,List.getElem?_drop,mem_range]
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (by omega : b.length ≤ j+i)]
    simp

theorem diagonal_bound (hm : 0 ≤ M) (hb : b.length = a.length)
    (ha : ∀ x ∈ a, |x| ≤ M) (hc : ∀ x ∈ b, |x| ≤ M)
    (r : ℕ) : |diagonal a b r| ≤ (a.length:ℤ)^2 * M^2 := by
  have fixed : (∑ _i ∈ range a.length, ∑ _j ∈ range b.length, M*M) =
      (a.length:ℤ)^2*M^2 := by simp [hb]; ring
  rw [← fixed,diagonal]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i hi => le_trans (abs_sum_le_sum_abs _ _) ?_
  refine sum_le_sum fun j hj => ?_
  split
  · rw [abs_mul]
    exact mul_le_mul (ha _ (entry_mem _ (mem_range.mp hi)))
      (hc _ (entry_mem _ (mem_range.mp hj))) (abs_nonneg _) hm
  · rw [abs_zero]
    exact mul_nonneg hm hm

theorem certificate {l : List ℤ}
    (hm : 0 ≤ M) (hb : b.length = a.length)
    (hz : z.length = a.length) (hl : l.length = a.length)
    (ha : ∀ x ∈ a, |x| ≤ M) (hc : ∀ x ∈ b, |x| ≤ M)
    (big : 2*(a.length:ℤ)^2*M^2 < B)
    (tiny : ∀ x ∈ l ++ z, 2*|x| < B)
    (eq : B*back B a * pack B b = pack B (l ++ z)) :
    ∀ j < a.length, izero a b j = entry z j := by
  have hB : 0 < B := lt_of_le_of_lt (by positivity) big
  have size : (l++z).length = 2*a.length := by simp [hl,hz,two_mul]
  rw [product B hb,pack_eq,size] at eq
  have high (r) (_ : r < 2*a.length) : 2*|diagonal a b r| < B := by
    linarith [diagonal_bound hm hb ha hc r]
  have low (r) (hr : r < 2*a.length) : 2*|entry (l++z) r| < B :=
    tiny _ (entry_mem _ (by omega))
  intro j hj
  have e := digits_unique hB _ _ high low eq (a.length+j) (by omega)
  rw [diag_high hb] at e
  rw [e,entry,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
  rfl

#print axioms digits_unique
#print axioms certificate
end Lag.Packing
