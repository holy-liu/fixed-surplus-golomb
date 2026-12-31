import Visit

/-!
# Witnesses forcing an inclusion-exclusion branch

The support condition in Visit is also sufficient. We then give an
order-free version. A pivot can depend on the current subproblem.
-/
namespace Adaptive
open Finset

variable {α : Type*} {W : Finset α} {V : α → Tags} {base : Tags → ℕ}
    {n d : ℕ} {S : Tags}

theorem supported_visit (hb : ∀ S, base S = (restricted W V 0 S).card)
    (hn : d ≤ n) (rangeS : ∀ k ∈ S, d < k ∧ k ≤ n)
    (supp : Supported W V S) : Visit base n d S := by
  generalize ht : n - d = t
  induction t generalizing d S with
  | zero =>
    have eq : d = n := by omega
    have emp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk => by
      have := rangeS k hk
      omega
    rw [eq,emp]
    exact .start
  | succ t ih =>
    have inc : d+1 ≤ n := by omega
    have dif : n-(d+1) = t := by omega
    by_cases h : d+1 ∈ S
    · have upper : ∀ k ∈ S.erase (d+1), d+1 < k ∧ k ≤ n := by
        intro k hk
        obtain ⟨ne,hit⟩ := mem_erase.mp hk
        have := rangeS k hit
        omega
      have old : Supported W V (S.erase (d+1)) := by
        intro k hk
        obtain ⟨a,ha,low,big⟩ := supp k (mem_erase.mp hk).2
        exact ⟨a,ha,low,fun j hj => big j (mem_erase.mp hj).2⟩
      have pos : prune base d (S.erase (d+1)) ≠ 0 := by
        rw [prune_count hb]
        refine card_ne_zero.mpr ?_
        obtain ⟨a,ha,low,big⟩ := supp _ h
        exact ⟨a,mem_filter.mpr ⟨ha,fun k hk => big k (mem_erase.mp hk).2
          (upper k hk).1,fun j hj => low j hj⟩⟩
      have path := Visit.right (ih inc upper old dif) pos
      rwa [insert_erase h] at path
    · apply Visit.left
      apply ih inc _ supp dif
      intro k hk
      have ne : k ≠ d+1 := by rintro rfl; exact h hk
      have := rangeS k hk
      omega

theorem visit_iff (hb : ∀ S, base S = (restricted W V 0 S).card) (hn : d ≤ n) :
    Visit base n d S ↔ (∀ k ∈ S, d < k ∧ k ≤ n) ∧ Supported W V S :=
  ⟨visit_supported hb,fun h => supported_visit hb hn h.1 h.2⟩

/-- Every subset can occur as the *entire* set of failures. -/
def ExactPatterns (W : Finset α) (V : α → Tags) (S : Tags) :=
  ∀ U ⊆ S, ∃ a ∈ W, V a = U

theorem forced_visit {b n : ℕ}
    (hr : ∀ k ∈ S, 0 < k ∧ k ≤ n)
    (hx : ExactPatterns (candidates b n) (violations b n) S) :
    Visit (forced b n) n 0 S := by
  apply supported_visit (init b n) (Nat.zero_le _) hr
  intro d hd
  obtain ⟨a,ha,eq⟩ := hx (S.filter (d < ·)) (filter_subset _ S)
  refine ⟨a,ha,?_,?_⟩ <;> rw [eq]
  · exact fun k hk => (mem_filter.mp hk).2.le
  · exact fun k hk gt => mem_filter.mpr ⟨hk,gt⟩

/-- R contains the undecided distances. The left child ignores i, and
the right child forces i. Only a zero left count skips a right child. -/
inductive Reached (W : Finset α) (V : α → Tags) (pivot : Tags → Tags → ℕ)
    (D : Tags) : Tags → Tags → Prop
  | start : Reached W V pivot D D ∅
  | left {R F i} : Reached W V pivot D R F → i = pivot R F → i ∈ R →
      Reached W V pivot D (R.erase i) F
  | right {R F i} : Reached W V pivot D R F → i = pivot R F → i ∈ R →
      (∃ a ∈ W, F ⊆ V a ∧ Disjoint (R.erase i) (V a)) →
      Reached W V pivot D (R.erase i) (insert i F)

theorem reach_any_order {D : Tags} {pivot : Tags → Tags → ℕ}
    (choose : ∀ R F, R.Nonempty → pivot R F ∈ R)
    (hs : S ⊆ D) (hx : ExactPatterns W V S) :
    Reached W V pivot D ∅ S := by
  suffices aux : ∀ k : ℕ, ∀ R : Tags, R.card = k →
      Reached W V pivot D R (S \ R) → Reached W V pivot D ∅ S by
    exact aux D.card D rfl (by rw [sdiff_eq_empty_iff_subset.mpr hs]; exact .start)
  intro k
  induction k with
  | zero =>
    intro R h path
    rw [card_eq_zero.mp h,sdiff_empty] at path
    exact path
  | succ k ih =>
    intro R h path
    let i := pivot R (S \ R)
    have hi : i ∈ R := choose _ _ (card_pos.mp (by omega))
    apply ih (R.erase i) (by rw [card_erase_of_mem hi]; omega)
    by_cases keep : i ∈ S
    · have eq : S \ (R.erase i) = insert i (S \ R) := by
        ext j
        by_cases hj : j = i <;> simp [hj,keep]
      rw [eq]
      refine .right path rfl hi ?_
      obtain ⟨a,ha,eq⟩ := hx (S \ R) sdiff_subset
      refine ⟨a,ha,?_⟩
      rw [eq]
      exact ⟨Subset.rfl,disjoint_left.mpr fun j hj hit =>
        (mem_sdiff.mp hit).2 (mem_erase.mp hj).2⟩
    · have eq : S \ (R.erase i) = S \ R := by
        ext j
        by_cases hj : j = i <;> simp [hj,keep]
      rw [eq]
      exact .left path rfl hi

#print axioms visit_iff
#print axioms forced_visit
#print axioms reach_any_order
end Adaptive
