import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The approximation argument

The analytic estimates are hypotheses here. The last theorem proves
the existence of the limit and the specified error interval from them.
-/
namespace Approximation
open Finset

/-- At one lag, the contribution of the taper is small under the two
energy bounds and the pointwise comparison of weights. -/
theorem taper {ι : Type*} [Fintype ι] (x y a b : ι → ℝ) (r M : ℝ)
    (hr : 0 ≤ r) (w : ∀ i, |a i - b i| ≤ r)
    (xx : ∑ i, (x i)^2 ≤ M) (yy : ∑ i, (y i)^2 ≤ M) :
    |∑ i, (a i-b i)*(x i*y i)| ≤ r*M := by
  calc
    _ ≤ ∑ i, |(a i-b i)*(x i*y i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (r/2) * ((x i)^2 + (y i)^2) := by
      refine sum_le_sum ?_
      intro i _
      rw [abs_mul]
      have h : |x i*y i| ≤ ((x i)^2+(y i)^2)/2 := by
        apply abs_le.mpr
        constructor <;> nlinarith [sq_nonneg (x i+y i), sq_nonneg (x i-y i)]
      have hy := mul_le_mul (w i) h (abs_nonneg _) hr
      linarith
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add xx yy) hr]

/-- The averaged weight and geometric mean both stay close to the first
weight. z represents the nonnegative square root of s*t. -/
theorem weight (s t r z : ℝ) (hs : s ≤ 1) (ht : 0 ≤ t) (hts : t ≤ s)
    (hd : s-t ≤ r) (hz : 0 ≤ z) (root : z^2 = s*t) :
    |min (1-r) t - z| ≤ r := by
  have tz : t ≤ z := by nlinarith
  have zs : z ≤ s := by nlinarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith
  · linarith [min_le_right (1-r) t]

noncomputable def lower (A : ℕ → ℝ) (m : ℕ) := A m - 1 / (m : ℝ)
noncomputable def upper (A : ℕ → ℝ) (m : ℕ) := A m + 5 / (m : ℝ)

def Estimates (x A : ℕ → ℝ) : Prop :=
  ∀ m, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, lower A m - ε ≤ x n ∧ x n ≤ upper A m + ε

def Converges (x : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |x n - c| < ε

theorem limitFromEstimates (x A : ℕ → ℝ) (estimate : Estimates x A) :
    ∃ c, Converges x c ∧ ∀ m, 2 ≤ m → lower A m ≤ c ∧ c ≤ upper A m := by
  have cross (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
      lower A m ≤ upper A k := by
    by_contra! bad
    let e := (lower A m - upper A k)/3
    have he : 0 < e := by unfold e; linarith
    obtain ⟨N,u⟩ := estimate m hm e he
    obtain ⟨M,v⟩ := estimate k hk e he
    have h1 := (u (max N M) (le_max_left _ _)).1
    have h2 := (v (max N M) (le_max_right _ _)).2
    unfold e at h1 h2
    linarith
  let S : Set ℝ := {t | ∃ m, 2 ≤ m ∧ t = lower A m}
  have non : S.Nonempty := ⟨lower A 2,2,le_rfl,rfl⟩
  have bound (k : ℕ) (hk : 2 ≤ k) : upper A k ∈ upperBounds S := by
    rintro _ ⟨m,hm,rfl⟩
    exact cross m k hm hk
  have bdd : BddAbove S := ⟨_,bound 2 le_rfl⟩
  have bracket (m : ℕ) (hm : 2 ≤ m) :
      lower A m ≤ sSup S ∧ sSup S ≤ upper A m :=
    ⟨le_csSup bdd ⟨m,hm,rfl⟩, csSup_le non (bound m hm)⟩
  refine ⟨sSup S,?_,bracket⟩
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (12/ε)
  let m := k+2
  have hm : 2 ≤ m := by unfold m; omega
  have hk' : 12/ε < (m : ℝ) := by
    have h : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by unfold m; omega)
    exact hk.trans_le h
  have pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have gap : upper A m - lower A m < ε/2 := by
    have h := (div_lt_iff₀ hε).mp hk'
    unfold upper lower
    field_simp
    linarith
  obtain ⟨lo,hi⟩ := bracket m hm
  obtain ⟨N,u⟩ := estimate m hm (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨a,b⟩ := u n hn
  rw [abs_lt]
  constructor <;> linarith

#print axioms taper
#print axioms weight
#print axioms limitFromEstimates
end Approximation
