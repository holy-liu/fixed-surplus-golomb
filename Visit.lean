import Adaptive
import Mathlib.Data.Finset.Max

/-!
# Every term visited by the pruned count is thin

For each chosen tag d, a witness has all smaller tags absent and
all larger chosen tags present. Therefore a packing estimate for
simultaneous violations gives a bound on the selected tags of each
band, with at most one extra tag.
-/
namespace Adaptive
open Finset

inductive Visit (base : Tags → ℕ) (n : ℕ) : ℕ → Tags → Prop
  | start : Visit base n n ∅
  | left {d S} : Visit base n (d+1) S → Visit base n d S
  | right {d S} : Visit base n (d+1) S → prune base d S ≠ 0 →
      Visit base n d (insert (d+1) S)

variable {α : Type*} {W : Finset α} {V : α → Tags} {base : Tags → ℕ}
  {n d : ℕ} {S : Tags}

def Supported (W : Finset α) (V : α → Tags) (S : Tags) : Prop :=
  ∀ d ∈ S, ∃ a ∈ W, (∀ k ∈ V a, d ≤ k) ∧ (∀ k ∈ S, d < k → k ∈ V a)

theorem visit_le (path : Visit base n d S) : d ≤ n := by
  induction path <;> omega

theorem visit_supported (hb : ∀ S, base S = (restricted W V 0 S).card)
    (path : Visit base n d S) :
    (∀ k ∈ S, d < k ∧ k ≤ n) ∧ Supported W V S := by
  induction path with
  | start => simp [Supported]
  | @left i s _ ih =>
    obtain ⟨lo,supp⟩ := ih
    exact ⟨fun k hk => ⟨Nat.lt_of_succ_lt (lo k hk).1,(lo k hk).2⟩,supp⟩
  | @right i s prev pos ih =>
    obtain ⟨lo,supp⟩ := ih
    obtain ⟨a,ha,sub,low⟩ := branch_witness hb pos
    have le : i+1 ≤ n := visit_le prev
    constructor
    · intro k hk
      rcases mem_insert.mp hk with rfl|old
      · omega
      · have := lo _ old; omega
    · intro k hk
      rcases mem_insert.mp hk with rfl|old
      · refine ⟨a,ha,low,fun j hj gt => ?_⟩
        exact sub ((mem_insert.mp hj).resolve_left (ne_of_gt gt))
      obtain ⟨b,hb,bot,top⟩ := supp k old
      refine ⟨b,hb,bot,fun j hj gt => ?_⟩
      apply top j _ gt
      apply (mem_insert.mp hj).resolve_left
      have := lo k old
      omega

theorem supported_band {I : Tags} {K D : ℕ}
    (hi : ∀ j ∈ I, D ≤ j)
    (pack : ∀ a ∈ W, (∀ k ∈ V a, D ≤ k) → (V a ∩ I).card ≤ K)
    (supp : Supported W V S) :
    (S ∩ I).card ≤ K+1 := by
  by_cases h : (S ∩ I).Nonempty
  · let i := (S ∩ I).min' h
    have small (j) (hj : j ∈ S ∩ I) : i ≤ j := min'_le _ _ hj
    obtain ⟨hs,hit⟩ := mem_inter.mp (min'_mem _ h)
    obtain ⟨a,ha,low,top⟩ := supp i hs
    have size := pack a ha (fun k hk => (hi i hit).trans (low k hk))
    have incl : S ∩ I ⊆ insert i (V a ∩ I) := by
      intro j hj
      rcases (small j hj).eq_or_lt with eq|lt
      · exact mem_insert.mpr (Or.inl eq.symm)
      obtain ⟨sj,ij⟩ := mem_inter.mp hj
      exact mem_insert_of_mem (mem_inter.mpr ⟨top j sj lt,ij⟩)
    exact (card_le_card incl).trans ((card_insert_le _ _).trans (Nat.add_le_add_right size _))
  · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms visit_supported
#print axioms supported_band
end Adaptive
