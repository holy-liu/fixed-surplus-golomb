import Adaptive
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Counting forced bad distances with a dynamic program

Representatives can be merged when they have equal weight and equal
pair counts at the selected distances, and agree at all sites on the
boundary with the unread positions. Every continuation then has the
same acceptance test. Arbitrary permutations of the sites are allowed.
-/
namespace Adaptive
open Finset Exact

abbrev Entry := Tags × ℕ
abbrev Table := List Entry

def Agree (S V A B : Tags) : Prop :=
  A.card = B.card ∧ (∀ i ∈ V, i ∈ A ↔ i ∈ B) ∧
  (∀ d ∈ S, (hits A d).card = (hits B d).card ∧
    ∀ i ∈ V, (i+d ∈ A ↔ i+d ∈ B) ∧ (i-d ∈ A ↔ i-d ∈ B))

instance (S V A B : Tags) : Decidable (Agree S V A B) := by
  unfold Agree
  infer_instance

variable {S V A B T : Tags} {d : ℕ}

theorem union_card (e : Agree S V A B) (h : T ⊆ V) :
    (A ∪ T).card = (B ∪ T).card := by
  have f : (A ∪ T) \ A = (B ∪ T) \ B := by
    ext i
    by_cases b : i ∈ T
    · simp [b,e.2.1 i (h b)]
    · simp [b]
  rw [← card_sdiff_add_card_eq_card (show A ⊆ A ∪ T from subset_union_left),
    ← card_sdiff_add_card_eq_card (show B ⊆ B ∪ T from subset_union_left),f,e.1]

theorem hits_more (A T : Tags) (d : ℕ) : hits A d ⊆ hits (A ∪ T) d := by
  intro x hx
  obtain ⟨m,n⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_union_left _ m,mem_union_left _ n⟩

theorem union_hits (e : Agree S V A B) (h : T ⊆ V) (hd : d ∈ S) :
    (hits (A ∪ T) d).card = (hits (B ∪ T) d).card := by
  obtain ⟨old,bd⟩ := e.2.2 d hd
  have f : hits (A ∪ T) d \ hits A d = hits (B ∪ T) d \ hits B d := by
    ext i
    by_cases a : i ∈ T
    · simp only [hits,mem_sdiff,mem_filter,mem_union,e.2.1 i (h a),(bd i (h a)).1]
    by_cases b : i+d ∈ T
    · have r := (bd (i+d) (h b)).2
      rw [Nat.add_sub_cancel] at r
      simp only [hits,mem_sdiff,mem_filter,mem_union,r,e.2.1 _ (h b)]
    · simp [hits,a,b]
      tauto
  rw [← card_sdiff_add_card_eq_card (hits_more A T d),
    ← card_sdiff_add_card_eq_card (hits_more B T d), f,old]

def accept (b n : ℕ) (S A : Tags) : ℕ :=
  if b < A.card ∧ S ⊆ violations b n A then 1 else 0

theorem accept_eq (b n : ℕ) (e : Agree S V A B) (h : T ⊆ V) :
    accept b n S (A ∪ T) = accept b n S (B ∪ T) := by
  have same (i) (hi : i ∈ S) :
      i ∈ violations b n (A ∪ T) ↔ i ∈ violations b n (B ∪ T) := by
    simp only [violations,mem_filter,union_card e h,union_hits e h hi]
  have f : S ⊆ violations b n (A ∪ T) ↔ S ⊆ violations b n (B ∪ T) :=
    ⟨fun h i hi => (same i hi).mp (h hi),fun h i hi => (same i hi).mpr (h hi)⟩
  simp only [accept,union_card e h,f]

def value (f : Tags → ℕ) : Table → ℕ
  | [] => 0
  | (A,k)::rest => k*f A + value f rest

def put (S V : Tags) (t : Entry) : Table → Table
  | [] => [t]
  | (A,k)::rest =>
    if Agree S V t.1 A then (A,k+t.2)::rest else (A,k)::put S V t rest

def pack (S V : Tags) : Table → Table
  | [] => []
  | t::rest => put S V t (pack S V rest)

def extend (i : ℕ) : Table → Table
  | [] => []
  | (A,k)::rest => (A,k)::(insert i A,k)::extend i rest

def run (S : Tags) : List ℕ → Table → Table
  | [], tab => tab
  | i::is, tab => run S is (pack S is.toFinset (extend i tab))

theorem value_put {f : Tags → ℕ} (h : ∀ A B, Agree S V A B → f A = f B)
    (t : Entry) (tab : Table) :
    value f (put S V t tab) = t.2*f t.1 + value f tab := by
  obtain ⟨A,k⟩ := t
  induction tab with
  | nil => simp [put,value]
  | cons s rest ih =>
    obtain ⟨B,l⟩ := s
    rw [put]
    split
    · next g =>
      simp only [value,add_mul,h A B g]
      omega
    · rw [value,ih,value]
      omega

theorem value_pack {f : Tags → ℕ} (h : ∀ A B, Agree S V A B → f A = f B)
    (tab : Table) : value f (pack S V tab) = value f tab := by
  induction tab with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨A,k⟩ := s
    rw [pack,value_put h,ih,value]

theorem value_extend (f : Tags → ℕ) (i : ℕ) (tab : Table) :
    value f (extend i tab) = value f tab + value (fun A => f (insert i A)) tab := by
  induction tab with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨A,k⟩ := s
    simp only [extend,value,ih]
    omega

theorem run_eq (b n : ℕ) (S : Tags) (sites : List ℕ) (hs : sites.Nodup)
    (tab : Table) :
    value (accept b n S) (run S sites tab) =
      ∑ T ∈ sites.toFinset.powerset, value (fun A => accept b n S (A ∪ T)) tab := by
  induction sites generalizing tab with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨hi,hr⟩ := List.nodup_cons.mp hs
    rw [run,ih hr,List.toFinset_cons,sum_powerset_insert (by simpa using hi),← sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    rw [value_pack (S := S) (V := is.toFinset) (f := fun A => accept b n S (A ∪ T))
      (fun _ _ g => accept_eq _ _ g (mem_powerset.mp ht)),value_extend]
    have e (A : Tags) : insert i A ∪ T = A ∪ insert i T := by
      ext j; simp [or_comm]
    simp only [e]

def scan (b n : ℕ) (sites : List ℕ) (S : Tags) : ℕ :=
  value (accept b n S) (run S sites [(∅,1)])

theorem scan_eq (b n : ℕ) {sites : List ℕ}
    (hs : sites.Nodup) (hv : sites.toFinset = range (n+1)) (S : Tags) :
    scan b n sites S = forced b n S := by
  rw [scan,run_eq _ _ _ sites hs,hv]
  simp only [value,one_mul,add_zero,empty_union,forced,candidates,filter_filter,
    accept,← sum_filter,sum_const]
  simp

abbrev Order := ℕ → Tags → List ℕ

def GoodOrder (o : Order) : Prop := ∀ n S,
  (o n S).Nodup ∧ (o n S).toFinset = range (n+1)

def countDP (o : Order) (b n : ℕ) :=
  prune (fun S => scan b n (o n S) S) n ∅

theorem countDP_eq {o : Order} (h : GoodOrder o) (b n : ℕ) :
    countDP o b n = (family b n).card := by
  have e : (fun S => scan b n (o n S) S) = forced b n :=
    funext (fun S => scan_eq b n (h n S).1 (h n S).2 S)
  rw [countDP,e,← count_eq]
  rfl

def minimumDP (o : Order) (b : ℕ) : ℕ := seek (countDP o b) 0 (b*b)

theorem diameterDP {o : Order} (h : GoodOrder o) {b : ℕ} (hb : 0 < b) :
    minimumDP o b = diameter b := by
  have e : countDP o b = count b := funext fun n => (countDP_eq h b n).trans (count_eq b n).symm
  rw [minimumDP,e]
  exact answer_eq hb

theorem minimumDP_spec {o : Order} (h : GoodOrder o) {b : ℕ} (hb : 0 < b) :
    Fits b (minimumDP o b) ∧ ∀ n, Fits b n → minimumDP o b ≤ n := by
  rw [diameterDP h hb]
  exact minimum hb

def naturalOrder : Order := fun n _ => List.range (n+1)

theorem natural_good : GoodOrder naturalOrder := by
  intro n _
  simp [naturalOrder,List.nodup_range]
  ext
  simp

#print axioms union_hits
#print axioms accept_eq
#print axioms value_pack
#print axioms run_eq
#print axioms scan_eq
#print axioms minimumDP_spec
#print axioms natural_good
end Adaptive
