import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed window inequality

The rows are translated signs on a common enlarged interval. The hypothesis
on their scalar products groups pairs by lag. The individual windows need
not have positive correlations. Only their combined lag weights are tested.
-/
namespace SignedWindows
open Finset
variable {ι α κ : Type*} [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq κ]

theorem gram (a : ι → ℝ) (s : ι → α → ℝ) :
    (∑ x, (∑ i, a i * s i x)^2) =
      ∑ i, ∑ j, (a i * a j) * (∑ x, s i x*s j x) := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

noncomputable def weight (lag : ι → ι → κ) (a b : ι → ℝ) (k : κ) :=
  ∑ i, ∑ j, if lag i j = k then a i*a j + b i*b j else 0

theorem groupByLag (lag : ι → ι → κ) (a b : ι → ℝ) (g : κ → ℝ) :
    ∑ k, weight lag a b k * g k =
      ∑ i, ∑ j, (a i*a j + b i*b j) * g (lag i j) := by
  simp only [weight, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul]

theorem signedBound (lag : ι → ι → κ) (z : κ)
    (a b : ι → ℝ) (s : ι → α → ℝ) (M B : ℝ) (d : κ → ℝ)
    (ma : ∑ i, a i = 1) (mb : ∑ i, b i = 0)
    (ip : ∀ i j, ∑ x, s i x*s j x = M-4*d (lag i j))
    (diag : d z = 0) (lb : ∀ k, k ≠ z → B ≤ d k)
    (pos : ∀ k, 0 ≤ weight lag a b k) :
    ∑ x, ((∑ i, a i*s i x)^2 + (∑ i, b i*s i x)^2)
      ≤ M - 4*B*(1 - weight lag a b z) := by
  have total : ∑ k, weight lag a b k = 1 := by
    have h := groupByLag lag a b (fun _ => 1)
    simp only [mul_one,sum_add_distrib,← sum_mul,← mul_sum,ma,mb] at h
    linarith
  have loss : B*(1 - weight lag a b z) ≤ ∑ k, weight lag a b k*d k := by
    calc
      _ = ∑ k, (weight lag a b k * B - if k = z then weight lag a b z*B else 0) := by
        rw [sum_sub_distrib,← sum_mul,total]
        simp
        ring
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro k _
        by_cases hk : k = z
        · subst k
          simp [diag]
        · rw [if_neg hk,sub_zero]
          exact mul_le_mul_of_nonneg_left (lb k hk) (pos k)
  calc
    _ = ∑ k, weight lag a b k * (M-4*d k) := by
      rw [sum_add_distrib, gram, gram, groupByLag lag a b (fun k => M-4*d k)]
      simp only [ip,add_mul,sum_add_distrib]
    _ ≤ _ := by
      simp only [mul_sub,mul_left_comm (weight lag a b _) 4,sum_sub_distrib,← sum_mul,
        ← mul_sum,total]
      linarith

#print axioms gram
#print axioms groupByLag
#print axioms signedBound
end SignedWindows
