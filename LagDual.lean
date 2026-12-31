import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite separation underlying the Fourier minimization formula

All functions of the lag are real vectors. The separation lemma applies
to an arbitrary collection of scores under a no-improvement hypothesis
on its convex hull. Auxiliary autocorrelations then force positivity.
-/
namespace LagDual
open Finset
variable {ι : Type} [Fintype ι]

theorem probabilities (T : Set (ι → ℝ)) (hT : Convex ℝ T) (non : T.Nonempty)
    (c : ℝ) (cap : ∀ x ∈ T, ¬ ∀ i, c < x i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ x ∈ T, ∑ i, p i * x i ≤ c := by
  classical
  let U : Set (ι → ℝ) := {x | ∀ i, c < x i}
  have hU : Convex ℝ U := by
    intro x hx y hy a b ha hb hs i
    change c < a*x i + b*y i
    have h := hx i
    have k := hy i
    rcases lt_or_eq_of_le ha with hp|hp
    · nlinarith [mul_lt_mul_of_pos_left h hp,mul_le_mul_of_nonneg_left k.le hb,
        congrArg (fun z => z*c) hs]
    · have hb1 : b = 1 := by linarith
      simpa [← hp,hb1] using k
  have ou : IsOpen U := by
    have e : U = ⋂ i : ι, {x : ι → ℝ | c < x i} := by
      ext x; simp [U]
    rw [e]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have dis : Disjoint U T :=
    Set.disjoint_left.mpr (fun {x} hx ht => cap x ht hx)
  obtain ⟨F,r,lo,hi⟩ := geometric_hahn_banach_open hU ou hT dis
  let e (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
  let v : ι → ℝ := fun i => -F (e i)
  have repr (x : ι → ℝ) : ∑ i, v i * x i = -F x := by
    have hx : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply,e]
    calc
      _ = -F (∑ i, x i • e i) := by
        rw [map_sum,← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        simp [v, mul_comm]
      _ = _ := by rw [hx]
  let z : ι → ℝ := fun _ => c+1
  have pos (i : ι) : 0 ≤ v i := by
    by_contra! bad
    have he : 0 < F (e i) := neg_neg_iff_pos.mp bad
    have hz := lo z (by intro j; exact lt_add_one _)
    let a := (r - F z)/(F (e i))
    have hp : 0 < a := div_pos (sub_pos.mpr hz) he
    have h := lo (z + a • e i) (by
      intro j
      change c < c+1+a*(if i=j then 1 else 0)
      split <;> linarith)
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ he.ne'] at h
    linarith
  let m := ∑ i, v i
  have hm : 0 < m := by
    by_contra! h
    have allzero (x : ι → ℝ) : F x = 0 := by
      have hv : ∀ i, v i = 0 := by
        intro i
        exact le_antisymm ((single_le_sum (f:=v) (fun j _ => pos j) (mem_univ i)).trans h) (pos i)
      simpa [hv] using (repr x).symm
    obtain ⟨x,hx⟩ := non
    have h1 := hi x hx
    have h2 := lo z (by intro j; exact lt_add_one _)
    rw [allzero] at h1 h2
    linarith
  have sd (l : ι → ℝ) : (∑ i, l i / m) = (∑ i, l i) / m := by
    simp only [div_eq_mul_inv, sum_mul]
  refine ⟨fun i => v i / m, fun i => div_nonneg (pos i) hm.le,?_,?_⟩
  · exact (sd v).trans (div_self hm.ne')
  intro x hx
  have hle := hi x hx
  simp only [div_mul_eq_mul_div, sd]
  apply (div_le_iff₀ hm).mpr
  by_contra! bad
  let t := (∑ i, v i*x i)/m
  have ht : c < t := (lt_div_iff₀ hm).mpr bad
  have h1 := lo (fun _ => t) (by intro i; exact ht)
  have h2 := repr (fun _ => t)
  rw [← sum_mul] at h2
  change m * ((∑ i, v i * x i) / m) = _ at h2
  rw [mul_div_cancel₀ _ hm.ne', repr] at h2
  linarith

/-- The auxiliary directions force the quadratic form on the lag weights
to be positive semidefinite. Each direction can be subtracted at every
nonnegative scale. The cap on mixtures is a separate hypothesis. -/
theorem separateScores {α β : Type} [Nonempty α] (score : α → ι → ℝ)
    (R : β → ι → ℝ) (c : ℝ)
    (T : Set (ι → ℝ)) (conv : Convex ℝ T)
    (base : ∀ a, score a ∈ T)
    (aux : ∀ a b (t : ℝ), 0 ≤ t → (fun i => score a i - t * R b i) ∈ T)
    (cap : ∀ x ∈ T, ¬ ∀ i, c < x i) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ a, ∑ i, p i * score a i ≤ c) ∧ (∀ b, 0 ≤ ∑ i, p i * R b i) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨p,hp,one,ub⟩ := probabilities T conv ⟨_,base a⟩ c cap
  refine ⟨p,hp,one,fun a => ub _ (base a),?_⟩
  intro b
  by_contra! bad
  let s := ∑ i, p i * score a i
  let r := ∑ i, p i * R b i
  have hs : s ≤ c := ub _ (base a)
  have hr : r < 0 := bad
  let t := (s-c-1)/r
  have ht : 0 < t := div_pos_of_neg_of_neg (by linarith) hr
  have h := ub _ (aux a b t ht.le)
  simp only [mul_sub, mul_left_comm (p _) t, sum_sub_distrib, ← mul_sum] at h
  change s - t*r ≤ c at h
  have e : t*r = s-c-1 := div_mul_cancel₀ _ hr.ne
  linarith

/-- Scaling a candidate by u>0 changes the two terms reciprocally.
At an optimum the terms coincide. -/
theorem balance (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (optimal : ∀ u : ℝ, 0 < u → x+y ≤ x/u + y*u) : x = y := by
  let r := (x+y)/(2*y)
  have hr : 0 < r := by unfold r; positivity
  have h := optimal r hr
  unfold r at h
  field_simp at h
  nlinarith [sq_nonneg (x-y)]

open Real

/-- Autocorrelation of a word supported on 0,...,n-1. -/
noncomputable def R (n : ℕ) (v : ℕ → ℝ) (j : Fin (n+1)) :=
  ∑ k ∈ range (n-j.val), v k * v (k+j.val)

/-- Cosine and sine tests on a finite positive quadratic form. This is
the nonnegative trigonometric polynomial used in the weak limit. -/
theorem fourier (n : ℕ) (p : Fin (n+1) → ℝ)
    (pos : ∀ v : ℕ → ℝ, 0 ≤ ∑ j, p j * R n v j) (t : ℝ) :
    0 ≤ ∑ j, p j * ((n-j.val : ℕ) : ℝ) * cos (j.val*t) := by
  let x := fun k : ℕ => cos ((k:ℝ)*t)
  let y := fun k : ℕ => sin ((k:ℝ)*t)
  have eq (j : Fin (n+1)) : R n x j + R n y j =
      ((n-j.val : ℕ) : ℝ) * cos (j.val*t) := by
    unfold R
    rw [← sum_add_distrib]
    calc
      _ = ∑ _k ∈ range (n-j.val), cos (j.val*t) := by
        apply sum_congr rfl
        intro i _
        unfold x y
        rw [← cos_sub, Nat.cast_add, show (i:ℝ)*t - (i+j.val)*t = -(j.val*t) by ring,
          cos_neg]
      _ = _ := by simp [nsmul_eq_mul]
  have h := add_nonneg (pos x) (pos y)
  rw [← sum_add_distrib] at h
  simp only [← mul_add,eq,← mul_assoc] at h
  exact h

#print axioms fourier
#print axioms probabilities
#print axioms separateScores
#print axioms balance
end LagDual
