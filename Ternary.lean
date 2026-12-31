import Splice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting nearly saturated words in a rectangle

The positions R are sent literally. At distance d we send a ternary
symbol on each selected crossing edge and one sparse correction set.
The representative used to compute this set depends only on the
previously decoded data and the ternary symbols at d.
-/
noncomputable section
namespace Exchange
open Finset

def Previous (S R : Word) (M : ℕ → Word) (d i : ℕ) : Prop :=
  i ∈ R ∨ ∃ j ∈ S, j < d ∧ ∃ l ∈ M j, i = l ∨ i = l+j

structure Layout (N : ℕ) (C X S R : Word) (M : ℕ → Word) : Prop where
  cover : ∀ i ∈ C, i ∈ R ∨ ∃ j ∈ S, ∃ l ∈ M j, i = l ∨ i = l+j
  valid : ∀ j ∈ S, M j ⊆ range N
  edge : ∀ j ∈ S, ∀ i ∈ M j, across X j i
  protect : ∀ d ∈ S, ∀ i ∈ range N, i ∉ M d → across X d i →
    i ∈ C → i+d ∈ C → Previous S R M d i ∨ Previous S R M d (i+d)

structure Slice (N b h : ℕ) (s : ℤ) (C X S : Word) (F : Finset Word) : Prop where
  sign : s = 1 ∨ s = -1
  sites : ∀ A ∈ F, A ⊆ range N
  outside : ∀ A ∈ F, ∀ B ∈ F, ∀ i ∉ C, bit A i = bit B i
  near : ∀ A ∈ F, ∀ d ∈ S, s * score b d A ≤ (h : ℤ)
  rectangle : ∀ A ∈ F, ∀ B ∈ F, ∀ d ∈ S, 0 ≤ s * score b d (mix X A B)

def smallSets (N h : ℕ) :=
  (range N).powerset.filter fun T => T.card ≤ 2*h

variable {C X S R : Word} {N b h : ℕ} {s : ℤ} {M : ℕ → Word}
    {F : Finset Word} {A B : Word} {i d : ℕ}

def trit (s : ℤ) (A : Word) (d i : ℕ) : Fin 3 :=
  if code s A d i = 0 then 0 else if code s A d i = 1 then 1 else 2

theorem same_trit (hs : s = 1 ∨ s = -1)
    (ht : trit s A d i = trit s B d i) : code s A d i = code s B d i := by
  rcases hs with rfl|rfl <;>
    simp only [trit,code,bit] at ht ⊢ <;> split_ifs at * <;> omega

def history (S R : Word) (M : ℕ → Word) (s : ℤ) (d : ℕ) (A B : Word) :=
  (∀ i, Previous S R M d i → bit A i = bit B i) ∧
  (∀ i ∈ M d, code s A d i = code s B d i)

def options (S R : Word) (M : ℕ → Word) (s : ℤ) (F : Finset Word) (d : ℕ) (A : Word) :=
  {B : Word | B ∈ F ∧ history S R M s d A B}

def select (U : Set Word) : Word := by
  classical
  exact if h : U.Nonempty then h.choose else ∅

def refWord (S R : Word) (M : ℕ → Word) (s : ℤ) (F : Finset Word)
    (d : ℕ) (A : Word) := select (options S R M s F d A)

theorem refWord_spec (ha : A ∈ F) :
    refWord S R M s F d A ∈ F ∧ history S R M s d A (refWord S R M s F d A) := by
  have ex : (options S R M s F d A).Nonempty :=
    ⟨A,ha,fun _ _ => rfl,fun _ _ => rfl⟩
  unfold refWord select
  rw [dif_pos ex]
  exact ex.choose_spec

theorem common_ref (F : Finset Word) (eq : history S R M s d A B) :
    refWord S R M s F d A = refWord S R M s F d B := by
  unfold refWord
  congr 1
  ext T
  change (_ ∧ history _ _ _ _ _ A T) ↔ (_ ∧ history _ _ _ _ _ B T)
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun ht => ⟨fun i h => (eq.1 i h).symm.trans (ht.1 i h),
      fun i h => (eq.2 i h).symm.trans (ht.2 i h)⟩
  · exact fun ht => ⟨fun i h => (eq.1 i h).trans (ht.1 i h),
      fun i h => (eq.2 i h).trans (ht.2 i h)⟩

def correction (S R : Word) (M : ℕ → Word) (s : ℤ) (F : Finset Word)
    (d : ℕ) (A : Word) := altered A (refWord S R M s F d A) (M d)

theorem short (p : Layout N C X S R M) (q : Slice N b h s C X S F)
    (ha : A ∈ F) (hd : d ∈ S) :
    correction S R M s F d A ∈ smallSets N h := by
  let B := refWord S R M s F d A
  obtain ⟨hb,prior,same⟩ := refWord_spec (S := S) (R := R) (M := M) (s := s)
    (d := d) ha
  have off : FixedOff X A B (M d) N d := by
    intro i hi no he
    by_cases x : i ∈ C
    · by_cases y : i+d ∈ C
      · exact (p.protect d hd i hi no he x y).imp (prior i) (prior (i+d))
      · exact Or.inr (q.outside A ha B hb _ y)
    · exact Or.inl (q.outside A ha B hb _ x)
  have cap := orientation_bound (q.sites _ ha) (q.sites _ hb)
    (p.valid d hd) (p.edge d hd) same off (q.near _ ha d hd) (q.near _ hb d hd)
    (q.rectangle _ ha _ hb d hd) (q.rectangle _ hb _ ha d hd)
  refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans (p.valid d hd)),?_⟩
  unfold correction
  omega

theorem decode (hs : s = 1 ∨ s = -1) (eq : history S R M s d A B)
    (hc : correction S R M s F d A = correction S R M s F d B) (hi : i ∈ M d) :
    bit A i = bit B i ∧ bit A (i+d) = bit B (i+d) := by
  unfold correction at hc
  rw [common_ref F eq] at hc
  have same : (i ∈ altered A (refWord S R M s F d B) (M d)) ↔
      i ∈ altered B (refWord S R M s F d B) (M d) := by rw [hc]
  simp only [altered,mem_filter,hi,true_and] at same
  have u : bit A i = bit B i := by
    simp only [bit] at same ⊢
    split_ifs at * <;> omega
  have e := eq.2 i hi
  unfold code at e
  rw [u] at e
  exact ⟨u,by rcases hs with rfl|rfl <;> omega⟩

theorem decode_all (p : Layout N C X S R M) (q : Slice N b h s C X S F)
    (ha : A ∈ F) (hb : B ∈ F)
    (hr : ∀ i ∈ R, bit A i = bit B i)
    (hc : ∀ d ∈ S, ∀ i ∈ M d, trit s A d i = trit s B d i)
    (ht : ∀ d ∈ S, correction S R M s F d A = correction S R M s F d B) : A = B := by
  have groups (d : ℕ) (hd : d ∈ S) : ∀ i ∈ M d,
      bit A i = bit B i ∧ bit A (i+d) = bit B (i+d) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi
      apply decode q.sign _ (ht d hd) hi
      refine ⟨?_,fun j hj => same_trit q.sign (hc d hd j hj)⟩
      intro j hj
      rcases hj with r|⟨k,hk,lt,l,hl,rfl|rfl⟩
      · exact hr _ r
      · exact (ih k lt hk _ hl).1
      · exact (ih k lt hk l hl).2
  ext i
  have e : bit A i = bit B i := by
    by_cases h : i ∈ C
    · rcases p.cover i h with r|⟨d,hd,l,hl,rfl|rfl⟩
      · exact hr i r
      · exact (groups d hd _ hl).1
      · exact (groups d hd l hl).2
    · exact q.outside _ ha _ hb i h
  simp only [bit] at e
  split_ifs at e <;> first | omega | tauto


/-- An exact finite upper bound for one rectangle, allowing any partition. -/
theorem slice_size (p : Layout N C X S R M) (q : Slice N b h s C X S F) :
    F.card ≤ 2 ^ R.card * (3 ^ (∑ d ∈ S, (M d).card) * (smallSets N h).card ^ S.card) := by
  let send : F → (R → Bool) × ((j : S) → M j → Fin 3) × (S → ↥(smallSets N h)) :=
    fun a => (fun i => decide (i.val ∈ a.val),fun j i => trit s a.val j.val i.val,
      fun j => ⟨correction S R M s F j a, short p q a.property j.property⟩)
  have one : Function.Injective send := by
    intro a a' e
    simp only [send,Prod.mk.injEq] at e
    refine Subtype.ext (decode_all p q a.property a'.property ?_ ?_ ?_)
    · intro i hi
      have eq := congrFun e.1 ⟨i,hi⟩
      simp only [decide_eq_decide] at eq
      simp only [bit,eq]
    · intro d hd i hi
      exact congrFun (congrFun e.2.1 ⟨d,hd⟩) ⟨i,hi⟩
    · intro d hd
      exact congrArg Subtype.val (congrFun e.2.2 ⟨d,hd⟩)
  have le := Fintype.card_le_of_injective send one
  have eq : Fintype.card ((j : S) → M j → Fin 3) = 3 ^ (∑ d ∈ S, (M d).card) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_attach S (fun j => (3:ℕ) ^ (M j).card)]
    rfl
  simpa only [Fintype.card_prod,eq,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using le

#print axioms slice_size
#print axioms short
#print axioms decode_all
end Exchange
