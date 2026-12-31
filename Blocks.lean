import Passes

/-!
# Chunked evaluation of the coefficient identity

A short list of rows encodes each integer polynomial. Products only
need one large multiplication per pair of lists. The proof identifies
these polynomials with the ordinary lists used by the score formula.
-/
namespace Lag.Packing
variable {B : ℤ} {k : ℕ}

def blocks (B : ℤ) (k : ℕ) (d : List (List ℤ)) : ℤ :=
  pack (B^k) (d.map (pack B))

def blocksBack (B : ℤ) (k : ℕ) (d : List (List ℤ)) : ℤ :=
  horner (B^k) 0 (d.map (horner B 0))

theorem pack_append (B : ℤ) (a b : List ℤ) :
    pack B (a ++ b) = pack B a + B^a.length*pack B b := by
  induction a with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append,pack,ih,pack,List.length_cons,pow_succ]
    ring

theorem horner_append (B t : ℤ) (a b : List ℤ) :
    horner B t (a ++ b) = horner B (horner B t a) b := by
  induction a generalizing t with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,horner,horner,ih]

def regular (k : ℕ) (d : List (List ℤ)) : Bool :=
  d.all fun a => decide (a.length = k)

theorem blocks_eq {d : List (List ℤ)} (B : ℤ) (hd : regular k d = true) :
    pack B d.flatten = blocks B k d := by
  unfold blocks
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp only [regular,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hd
    rw [List.flatten_cons,pack_append,List.map_cons,pack,hd.1,ih hd.2]

theorem horner_chunks {d : List (List ℤ)} (B t : ℤ) (hd : regular k d = true) :
    horner B t d.flatten = horner (B^k) t (d.map (horner B 0)) := by
  induction d generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [regular,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hd
    rw [List.flatten_cons,horner_append,ih _ hd.2,List.map_cons,horner,
      horner_eq B t x,horner_eq B 0 x,zero_mul,zero_add,hd.1]

theorem chunks {A C L Z : List (List ℤ)} (hA : regular k A = true)
    (hC : regular k C = true) (hL : regular k L = true)
    (hZ : regular k Z = true)
    (eq : B*blocksBack B k A * blocks B k C =
      blocks B k L + B^(k*L.length) * blocks B k Z) :
    B*horner B 0 A.flatten * pack B C.flatten = pack B (L.flatten ++ Z.flatten) := by
  have len : L.flatten.length = k * L.length := by
    clear eq
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [regular,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hL
      rw [List.flatten_cons,List.length_append,hL.1,ih hL.2,List.length_cons,Nat.mul_succ,add_comm]
  rw [horner_chunks B 0 hA,blocks_eq B hC,pack_append,blocks_eq B hL,blocks_eq B hZ,len]
  exact eq


def matchBlocks (k : ℕ) (B M : ℤ) (A C L Z : List (List ℤ)) : Bool :=
  decide (regular k A = true ∧ regular k C = true ∧
    regular k L = true ∧ regular k Z = true ∧
    0 ≤ M ∧ C.flatten.length = A.flatten.length ∧
    Z.flatten.length = A.flatten.length ∧ L.flatten.length = A.flatten.length ∧
    bounded M A.flatten = true ∧ bounded M C.flatten = true ∧
    2*(A.flatten.length:ℤ)^2*M^2 < B ∧
    small B (L.flatten ++ Z.flatten) = true ∧
    B*blocksBack B k A * blocks B k C =
      blocks B k L + B^(k*L.length) * blocks B k Z)

theorem match_exact {A C L Z : List (List ℤ)} {M : ℤ}
    (t : matchBlocks k B M A C L Z = true) :
    Z.flatten.length = A.flatten.length ∧
    ∀ j < A.flatten.length, izero A.flatten C.flatten j = entry Z.flatten j := by
  unfold matchBlocks at t
  obtain ⟨hA,hC,hL,hZ,hm,hb,hz,hl,ha,hc,big,tiny,eq⟩ := of_decide_eq_true t
  exact ⟨hz, quick hm hb hz hl ha hc big tiny (chunks hA hC hL hZ eq)⟩

#print axioms chunks
#print axioms match_exact
end Lag.Packing
