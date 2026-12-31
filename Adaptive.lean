import Exact

/-!
# Exact diameter by a pruned recurrence

At level d+1 count the branch before the last constraint. Only if
its count is positive do we need to count the subfamily violating
this additional constraint. Tail evaluation uses a count, never an
assumption about how many distances can fail.
-/
namespace Adaptive
open Finset Exact
abbrev Tags := Finset ℕ

def prune (base : Tags → ℕ) : ℕ → Tags → ℕ
  | 0, S => base S
  | d+1, S =>
    let z := prune base d S
    if z = 0 then 0 else z - prune base d (insert (d+1) S)

variable {α : Type*}
def restricted (W : Finset α) (V : α → Tags) (d : ℕ) (S : Tags) :=
  W.filter (fun a => S ⊆ V a ∧ ∀ j ∈ V a, d < j)

theorem split (W : Finset α) (V : α → Tags) (d : ℕ) (S : Tags) :
    (restricted W V (d+1) S).card + (restricted W V d (insert (d+1) S)).card =
    (restricted W V d S).card := by
  classical
  have e : restricted W V (d+1) S =
      (restricted W V d S).filter (fun a => d+1 ∉ V a) := by
    ext a
    simp only [restricted,mem_filter]
    constructor
    · rintro ⟨ha,hs,h⟩
      refine ⟨⟨ha,hs,fun j hj => Nat.lt_trans (Nat.lt_succ_self d) (h j hj)⟩,?_⟩
      exact fun bad => lt_irrefl _ (h _ bad)
    · rintro ⟨⟨ha,hs,h⟩,ne⟩
      refine ⟨ha,hs,fun j hj => ?_⟩
      have neq : j ≠ d+1 := by rintro rfl; exact ne hj
      have := h j hj
      omega
  have f : restricted W V d (insert (d+1) S) =
      (restricted W V d S).filter (fun a => d+1 ∈ V a) := by
    ext a
    simp only [restricted,mem_filter,insert_subset_iff]
    tauto
  rw [e,f,Nat.add_comm]
  exact card_filter_add_card_filter_not (s := restricted W V d S) (fun a => d+1 ∈ V a)

theorem prune_count {W : Finset α} {V : α → Tags} {base : Tags → ℕ}
    (hb : ∀ S, base S = (restricted W V 0 S).card) (d : ℕ) (S : Tags) :
    prune base d S = (restricted W V d S).card := by
  induction d generalizing S with
  | zero => exact hb _
  | succ d ih =>
    have sum := split W V d S
    rw [prune,ih,ih]
    split <;> omega

/-- The test that justifies a call forcing distance d+1. -/
theorem branch_witness {W : Finset α} {V : α → Tags} {base : Tags → ℕ}
    (hb : ∀ S, base S = (restricted W V 0 S).card)
    {d : ℕ} {S : Tags} (pos : prune base d S ≠ 0) :
    ∃ a ∈ W, S ⊆ V a ∧ ∀ j ∈ V a, d < j := by
  rw [prune_count hb] at pos
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  exact ⟨a,mem_filter.mp ha⟩

def candidates (b n : ℕ) : Finset Tags :=
  (range (n+1)).powerset.filter fun A => b < A.card

def violations (b n : ℕ) (A : Tags) : Tags :=
  (range (n+1)).filter fun d => 0 < d ∧ A.card < (hits A d).card+b

def forced (b n : ℕ) (S : Tags) :=
  ((candidates b n).filter (fun A => S ⊆ violations b n A)).card

theorem init (b n : ℕ) (S : Tags) :
    forced b n S = (restricted (candidates b n) (violations b n) 0 S).card := by
  unfold forced
  congr 1
  ext A
  simp only [restricted,mem_filter]
  exact ⟨fun ⟨a,c⟩ => ⟨a,c,fun _ h => (mem_filter.mp h).2.1⟩,
    fun ⟨a,c,_⟩ => ⟨a,c⟩⟩

theorem last (b n : ℕ) :
    restricted (candidates b n) (violations b n) n ∅ = family b n := by
  ext A
  simp only [restricted,candidates,family,mem_filter,empty_subset,true_and]
  change (_ ∧ _) ∧ (∀ d ∈ violations b n A, n < d) ↔ _ ∧ _ ∧ violations b n A = ∅
  constructor
  · rintro ⟨⟨e,f⟩,g⟩
    refine ⟨e,f,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro d hd
    have := mem_range.mp (mem_filter.mp hd).1
    have := g d hd
    omega
  · rintro ⟨e,f,g⟩
    exact ⟨⟨e,f⟩,by simp [g]⟩

def count (b n : ℕ) := prune (forced b n) n ∅

theorem count_eq (b n : ℕ) : count b n = (family b n).card := by
  rw [count,prune_count (init b n),last]

theorem positive (b n : ℕ) : 0 < count b n ↔ Fits b n := by
  rw [count_eq,card_pos,test]

def seek (cnt : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n+1 => if cnt i = 0 then 1 + seek cnt (i+1) n else 0

theorem seek_eq {cnt : ℕ → ℕ} {s : ℕ} (h : ∀ i, 0 < cnt i ↔ s ≤ i)
    (i n : ℕ) (lo : i ≤ s) (hi : s ≤ i+n) : i + seek cnt i n = s := by
  induction n generalizing i with
  | zero => rw [seek]; omega
  | succ n ih =>
    have := h i
    rw [seek]
    split
    · have e := ih (i+1) (by omega) (by omega)
      omega
    · omega

def answer (b : ℕ) := seek (count b) 0 (b*b)

theorem answer_eq {b : ℕ} (hb : 0 < b) : answer b = diameter b := by
  have h (i) : 0 < count b i ↔ diameter b ≤ i := (positive b i).trans (allDiameters hb i)
  have e := seek_eq h 0 (b*b) (Nat.zero_le _) (by simpa using (minimum hb).2 _ (cutoff hb))
  simpa [answer] using e

theorem exact_minimum {b : ℕ} (hb : 0 < b) :
    Fits b (answer b) ∧ ∀ n, Fits b n → answer b ≤ n := by
  rw [answer_eq hb]
  exact minimum hb

#print axioms split
#print axioms prune_count
#print axioms branch_witness
#print axioms count_eq
#print axioms answer_eq
#print axioms exact_minimum
end Adaptive
