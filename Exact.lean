import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# A finite, unconditional formula for the minimum fixed-surplus diameter

The integer ruler has been translated into the interval [0,n].
No asymptotic estimate enters the definition of the cutoff.
-/
namespace Exact
open Finset

def hits (A : Finset ℕ) (d : ℕ) := A.filter fun x => x+d ∈ A

def Fits (b n : ℕ) : Prop :=
  ∃ (g : ℕ) (A : Finset ℕ), 0 < g ∧ A.card = g+b ∧
    A ⊆ range (n+1) ∧ ∀ d : ℕ, 0 < d → (hits A d).card ≤ g

def family (b n : ℕ) : Finset (Finset ℕ) :=
  (range (n+1)).powerset.filter fun A =>
    b < A.card ∧ ((range (n+1)).filter fun d => 0 < d ∧ A.card < (hits A d).card+b) = ∅

theorem test (b n : ℕ) : (family b n).Nonempty ↔ Fits b n := by
  constructor
  · rintro ⟨A,h⟩
    obtain ⟨ha,hb,hd⟩ := mem_filter.mp h
    have sub := mem_powerset.mp ha
    refine ⟨A.card-b,A,by omega,by omega,sub,?_⟩
    intro d pos
    by_cases small : d < n+1
    · have le : (hits A d).card+b ≤ A.card := by
        by_contra! bad
        exact (eq_empty_iff_forall_notMem.mp hd d) (mem_filter.mpr ⟨mem_range.mpr small,pos,bad⟩)
      omega
    · have emp : hits A d = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have := mem_range.mp (sub (mem_filter.mp hx).2)
        omega
      simp [emp]
  · rintro ⟨g,A,hg,hn,hs,hd⟩
    refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr hs,by omega,?_⟩⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro d h
    obtain ⟨_,pos,bad⟩ := mem_filter.mp h
    have := hd d pos
    omega

theorem monotone {b n k : ℕ} (h : Fits b n) (hk : n ≤ k) : Fits b k := by
  obtain ⟨g,A,hg,hn,hs,hd⟩ := h
  exact ⟨g,A,hg,hn,hs.trans (range_mono (by omega)),hd⟩

def tailMarks (b : ℕ) := (range b).image fun i => b*(i+1)

theorem cutoff {b : ℕ} (pos : 0 < b) : Fits b (b*b) := by
  have big {x} (hx : x ∈ tailMarks b) : b ≤ x ∧ x ≤ b*b := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact ⟨by nlinarith, Nat.mul_le_mul_left b (by omega)⟩
  have count : (tailMarks b).card = b := by
    unfold tailMarks
    rw [card_image_of_injective, card_range]
    intro i j h
    have : i+1 = j+1 := Nat.eq_of_mul_eq_mul_left pos h
    omega
  have dis : Disjoint (range b) (tailMarks b) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (not_le.mpr (mem_range.mp hx)) (big hy).1
  let A := range b ∪ tailMarks b
  refine ⟨b,A,pos,by simp [A,card_union_of_disjoint dis,count],?_,?_⟩
  · intro x hx
    apply mem_range.mpr
    rcases mem_union.mp hx with hx | hx
    · have := mem_range.mp hx
      nlinarith
    · exact Nat.lt_succ_of_le (big hx).2
  intro d hd
  by_cases h : d < b
  · have sub : hits A d ⊆ range b := by
      intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      rcases mem_union.mp hx with small | large
      · exact small
      have bx := (big large).1
      rcases mem_union.mp hy with small | hy
      · have := mem_range.mp small
        omega
      obtain ⟨i,_,rfl⟩ := mem_image.mp large
      obtain ⟨j,_,hj⟩ := mem_image.mp hy
      change b*(j+1) = b*(i+1)+d at hj
      by_cases ij : j ≤ i
      · have := Nat.mul_le_mul_left b (show j+1 ≤ i+1 by omega)
        omega
      · have := Nat.mul_le_mul_left b (show i+1+1 ≤ j+1 by omega)
        nlinarith
    simpa using card_le_card sub
  · have sub : (hits A d).image (fun x => x+d) ⊆ tailMarks b := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rcases mem_union.mp (mem_filter.mp hx).2 with small | large
      · have := mem_range.mp small
        omega
      · exact large
    have le := card_le_card sub
    rw [card_image_of_injective _ (fun _ _ he => Nat.add_right_cancel he),count] at le
    exact le

/-- Each rejected diameter contributes exactly one. -/
def diameter (b : ℕ) : ℕ :=
  ∑ n ∈ range (b*b), if (family b n).Nonempty then 0 else 1

theorem minimum {b : ℕ} (pos : 0 < b) :
    Fits b (diameter b) ∧ ∀ n, Fits b n → diameter b ≤ n := by
  classical
  have existsCut : ∃ n, Fits b n := ⟨_,cutoff pos⟩
  let m := Nat.find existsCut
  have ok : Fits b m := Nat.find_spec existsCut
  have least : ∀ n, Fits b n → m ≤ n := fun _ h => Nat.find_min' existsCut h
  have sub : range m ⊆ range (b*b) := range_mono (least _ (cutoff pos))
  have e : diameter b = m := by
    unfold diameter
    rw [← sum_subset sub]
    · rw [sum_congr (s₂ := range m) (g := fun _ => 1) rfl]
      · simp
      · intro n hn
        exact if_neg (fun h => (not_le.mpr (mem_range.mp hn)) (least n ((test b n).mp h)))
    · intro n _ hn
      have le : m ≤ n := le_of_not_gt (fun h => hn (mem_range.mpr h))
      exact if_pos ((test b n).mpr (monotone ok le))
  rw [e]
  exact ⟨ok,least⟩

theorem allDiameters {b : ℕ} (pos : 0 < b) (n : ℕ) :
    Fits b n ↔ diameter b ≤ n :=
  ⟨(minimum pos).2 n, monotone (minimum pos).1⟩

#print axioms test
#print axioms cutoff
#print axioms minimum
#print axioms allDiameters
end Exact
