import Blocks

/-!
# Verifying autocorrelation data a block at a time

Keep coefficient bounds, length checks and the large multiplication
in separate proofs. This avoids reducing several flattened lists inside
one decision procedure.
-/
namespace Lag.Packing

theorem uniform_length {A : List (List ℤ)} {n k : ℕ}
    (sizes : regular k A = true) (len : k*A.length = n) :
    A.flatten.length = n := by
  subst n
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [regular,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at sizes
    rw [List.flatten_cons,List.length_append,sizes.1,ih sizes.2,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem every_block {A : List (List ℤ)} {f : ℤ → Bool}
    (ok : (A.all fun a => a.all f) = true) : (A.flatten.all f) = true := by
  refine List.all_eq_true.mpr ?_
  intro i hi
  obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hi
  exact List.all_eq_true.mp (List.all_eq_true.mp ok l hl) i h

theorem block_id {A L Z : List (List ℤ)} {B M : ℤ} {n k : ℕ}
    (ha : regular k A = true) (hl : regular k L = true) (hz : regular k Z = true)
    (na : k*A.length = n) (nl : k*L.length = n) (nz : k*Z.length = n)
    (hm : 0 ≤ M) (big : 2*(n:ℤ)^2*M^2 < B)
    (da : (A.all (bounded M)) = true) (dl : (L.all (small B)) = true)
    (dz : (Z.all (small B)) = true)
    (eq : B*blocksBack B k A * blocks B k A =
      blocks B k L + B^n * blocks B k Z) :
    Z.flatten.length = A.flatten.length ∧
       ∀ j < A.flatten.length, izero A.flatten A.flatten j = entry Z.flatten j := by
  have ca := uniform_length ha na
  have cl := uniform_length hl nl
  have cz := uniform_length hz nz
  have a : bounded M A.flatten = true := every_block (A := A)
    (f := fun i => decide (|i| ≤ M)) da
  have l : small B L.flatten = true := every_block (A := L)
    (f := fun i => decide (2*|i| < B)) dl
  have z : small B Z.flatten = true := every_block (A := Z)
    (f := fun i => decide (2*|i| < B)) dz
  have t : small B (L.flatten ++ Z.flatten) = true := by
    unfold small at *
    rw [List.all_append,l,z]
    rfl
  rw [← nl] at eq
  rw [← ca] at big
  exact ⟨cz.trans ca.symm,quick hm rfl (cz.trans ca.symm) (cl.trans ca.symm)
    a a big t (chunks ha ha hl hz eq)⟩

#print axioms block_id
end Lag.Packing
