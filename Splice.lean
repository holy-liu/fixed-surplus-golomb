import Exact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# How swapping sides of a partition changes a distance constraint

We work in marks, with the integer score |A| - r_A(d) - b.
The sign is 1 for feasibility and -1 for a forced failure.
For one distance, a ternary code replaces the bits of each selected
edge. If two words in a rectangle have the same codes, they differ
on few orientations. Other edges can touch earlier fixed vertices.
-/
namespace Exchange
open Exact Finset
abbrev Word := Finset ℕ
variable {A B X M : Word} {N d b : ℕ} {s h : ℤ}

def bit (A : Word) (i : ℕ) : ℤ := if i ∈ A then 1 else 0

def score (b d : ℕ) (A : Word) : ℤ := A.card - ((hits A d).card : ℤ) - b

def mix (X A B : Word) : Word := (A ∩ X) ∪ (B \ X)

def across (X : Word) (d i : ℕ) : Prop := ¬ (i ∈ X ↔ i+d ∈ X)

instance (X : Word) (d i : ℕ) : Decidable (across X d i) := by
  unfold across
  infer_instance

def term (A : Word) (d i : ℕ) := bit A i - bit A i * bit A (i+d)

def change (X A B : Word) (d i : ℕ) : ℤ :=
  if across X d i then (bit A i - bit B i) * (bit A (i+d) - bit B (i+d)) else 0

theorem sum_bit (hA : A ⊆ range N) :
    ∑ i ∈ range N, bit A i = (A.card : ℤ) := by
  have eq : (range N).filter (· ∈ A) = A := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨hA hx,hx⟩⟩
  simp only [bit,←sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]

theorem sum_term (b d : ℕ) (hA : A ⊆ range N) :
    score b d A = (∑ i ∈ range N, term A d i) - b := by
  have pr (i : ℕ) : bit A i * bit A (i+d) = bit (hits A d) i := by
    by_cases hi : i ∈ A <;> simp [bit,hits,hi]
  have sub : hits A d ⊆ range N := (filter_subset _ A).trans hA
  simp only [term,sum_sub_distrib,pr,sum_bit hA,sum_bit sub,score]

theorem bound_mix (X : Word) (hA : A ⊆ range N) (hB : B ⊆ range N) :
    mix X A B ⊆ range N := by
  intro i hi
  rcases mem_union.mp hi with u|v
  · exact hA (mem_inter.mp u).1
  · exact hB (mem_sdiff.mp v).1

theorem bit_mix (X A B : Word) (i : ℕ) :
    bit (mix X A B) i = if i ∈ X then bit A i else bit B i := by
  by_cases hi : i ∈ X <;> simp [mix,bit,hi]

theorem step (X A B : Word) (d i : ℕ) :
    term (mix X A B) d i + term (mix X B A) d i -
      term A d i - term B d i = change X A B d i := by
  by_cases hi : i ∈ X <;> by_cases hj : i+d ∈ X <;>
    simp [term,bit_mix,change,across,hi,hj] <;> ring

theorem splice (X : Word) (b d : ℕ) (hA : A ⊆ range N) (hB : B ⊆ range N) :
    score b d (mix X A B) + score b d (mix X B A) - score b d A - score b d B =
      ∑ i ∈ range N, change X A B d i := by
  rw [sum_term b d (bound_mix X hA hB),sum_term b d (bound_mix X hB hA),
    sum_term b d hA,sum_term b d hB]
  simp only [←step,sum_sub_distrib,sum_add_distrib]
  ring

/-- This takes the values 0, 1, 2 for s = 1 and -1, 0, 1 for s = -1. -/
def code (s : ℤ) (A : Word) (d i : ℕ) := bit A i + s * bit A (i+d)

def altered (A B M : Word) := M.filter fun i => bit A i ≠ bit B i

theorem code_loss {i : ℕ} (he : across X d i)
    (hc : code s A d i = code s B d i) :
    s * change X A B d i = if bit A i ≠ bit B i then -1 else 0 := by
  rw [change,if_pos he]
  unfold code at hc
  have id : s*(bit A (i+d)-bit B (i+d)) = -(bit A i-bit B i) := by linarith
  rw [←mul_assoc,mul_comm s, mul_assoc,id]
  by_cases a : i ∈ A <;> by_cases v : i ∈ B <;> simp [bit,a,v]

/-- Remaining crossing edges have at least one fixed endpoint. -/
def FixedOff (X A B M : Word) (N d : ℕ) : Prop :=
  ∀ i ∈ range N, i ∉ M → across X d i →
    bit A i = bit B i ∨ bit A (i+d) = bit B (i+d)

theorem loss_sum (hm : M ⊆ range N)
    (edges : ∀ i ∈ M, across X d i)
    (same : ∀ i ∈ M, code s A d i = code s B d i)
    (off : FixedOff X A B M N d) :
    s * (∑ i ∈ range N, change X A B d i) = -((altered A B M).card : ℤ) := by
  rw [mul_sum,←sum_subset hm]
  · apply Eq.trans (sum_congr rfl fun i hi => code_loss (edges i hi) (same i hi))
    simp only [←sum_filter,altered,sum_const,nsmul_eq_mul,mul_neg,mul_one]
  · intro i hi no
    by_cases he : across X d i
    · rcases off i hi no he with eq|eq <;> simp [change,he,eq]
    · simp [change,he]

theorem orientation_bound
    (hA : A ⊆ range N) (hB : B ⊆ range N) (hm : M ⊆ range N)
    (edges : ∀ i ∈ M, across X d i)
    (same : ∀ i ∈ M, code s A d i = code s B d i)
    (off : FixedOff X A B M N d)
    (low : s * score b d A ≤ h) (low' : s * score b d B ≤ h)
    (pass : 0 ≤ s * score b d (mix X A B))
    (pass' : 0 ≤ s * score b d (mix X B A)) :
    ((altered A B M).card : ℤ) ≤ 2 * h := by
  have e := loss_sum hm edges same off
  rw [←splice X b d hA hB] at e
  linarith

#print axioms splice
#print axioms code_loss
#print axioms orientation_bound
end Exchange
