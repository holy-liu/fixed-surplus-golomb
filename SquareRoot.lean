import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite inequalities for the fixed-surplus Golomb problem

These lemmas isolate the incidence bound and the short-lag calculations.
The character estimates and probabilistic existence argument are in Proof.pdf.
-/

namespace SquareRoot
open Finset

/-- Rows of the incidence array stand for translates. -/
theorem windowEnergy {ι α : Type*} [Fintype ι] [Fintype α]
    (f : ι → α → ℝ) (N m n b : ℝ)
    (rows : (Fintype.card ι : ℝ) = 2*m)
    (cols : (Fintype.card α : ℝ) = N + 2*m - 1)
    (mass : ∀ i, ∑ x, f i x = n)
    (square : ∀ i x, f i x * f i x = f i x)
    (pairs : ∀ i j, i ≠ j → ∑ x, f i x * f j x ≤ n - b) :
    ∑ x, ((∑ i, f i x) - m)^2 ≤
      (N + 2*m - 1)*m^2 - b*(2*m)*(2*m-1) := by
  classical
  have one (i : ι) : (∑ j, ∑ x, f i x * f j x) ≤ (2*m)*(n-b)+b := by
    calc
      _ ≤ ∑ j, ((n-b) + if j = i then b else 0) := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j
          simp only [square, mass, if_true, le_refl, sub_add_cancel]
        · simp only [if_neg h, add_zero]
          exact pairs i j (Ne.symm h)
      _ = _ := by simp [sum_add_distrib, nsmul_eq_mul, rows, mul_sub]
  have first : (∑ x, ∑ i, f i x) = (2*m)*n := by
    rw [sum_comm]
    simp [mass, nsmul_eq_mul, rows]
  have second : (∑ x, (∑ i, f i x)^2) ≤ 2*m*((2*m)*(n-b)+b) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i : ι, ((2*m)*(n-b)+b) := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        exact one i
      _ = _ := by simp [nsmul_eq_mul, rows]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  rw [first, sum_const, card_univ, nsmul_eq_mul, cols]
  linarith

/-- Subtract the two boundary ramps from the energy budget. -/
theorem boundary (E N m b : ℝ)
    (upper : E ≤ (N+2*m-1)*m^2 - b*(2*m)*(2*m-1))
    (lower : m*(m-1)*(2*m-1) ≤ 3*E) :
    6*m*(2*m-1)*(4*b-N) ≤ 6*m*N + (8*m+4)*m*(2*m-1) := by
  linarith

/-- Conversion of a clipped correlation to a difference count. -/
theorem surplus (N d U V W C n r : ℝ)
    (size : 2*n = N + U)
    (count : 4*r = N-d+(U-V)+(U-W)+C) :
    4*(n-r) = N+d+V+W-C := by linarith

/-- The bias is (sqrt 3 - 1)/2. Work with its polynomial identity. -/
theorem smallLag (a t C : ℝ)
    (root : 2*a^2+2*a = 1)
    (h : C ≤ -1+2*t) :
    1/2+a ≤ t+2*a*t-C-2*a^2*(1/2-t) := by
  linarith [congrArg (fun u : ℝ => u*t) root]

theorem firstWrap (t C : ℝ) (h : C ≤ -2+2*t)
    (top : t ≤ 1) : 1/2 ≤ t-C := by linarith

theorem secondRow (t C : ℝ) (ht : 0 ≤ t)
    (bounds : (C ≤ -2*t) ∨ (1/4 ≤ t ∧ C ≤ 1-2*t) ∨
      (1/2 ≤ t ∧ C ≤ 2-2*t)) : 1/2 ≤ 1+t-C := by
  rcases bounds with h | ⟨u,h⟩ | ⟨u,h⟩ <;> linarith

theorem thirdRow (t C : ℝ) (top : t ≤ 1) (h : C ≤ 2*t) :
    1 ≤ 2+t-C := by linarith

/-- A wrap for the multiplier four can only occur at r ≥ p/4. -/
theorem wrapFour {p x r : ℕ} (hr : 0 < r) (hx : x < p) (wrap : p ≤ x+r) (cong : 3*x % p = r) : p ≤ 4*r := by
  have eq := Nat.mod_add_div (3*x) p
  rw [cong] at eq
  have step : p*(3*x/p) ≤ p*2 := by
    apply Nat.mul_le_mul_left
    by_contra! bad
    have h : p*3 ≤ p*(3*x/p) := Nat.mul_le_mul_left p bad
    omega
  omega

/-- The completed off-diagonal sum, with the axioms of a quadratic
character given explicitly. The exceptional column is handled separately. -/
theorem offDiagonal {K : Type*} [Field K] [Fintype K]
    (χ : K → ℝ) (zero : χ 0 = 0) (total : ∑ t, χ t = 0)
    (ratio : ∀ u v, v ≠ 0 → χ u * χ v = χ (u/v))
    (a x y : K) (ha : a ≠ 0) (h : y ≠ a*x) :
    ∑ t, χ (x+t) * χ (y+a*t) = -χ (1/a) := by
  classical
  have excl (t : K) : y+a*t = 0 ↔ t = -y/a := by
    rw [eq_div_iff ha]
    constructor <;> intro e <;> linear_combination e
  have avoid (t : K) (ht : t ∈ univ.erase (-y/a)) : y+a*t ≠ 0 :=
    fun he => (mem_erase.mp ht).1 ((excl t).mp he)
  have key (t u : K) (ht : y+a*t ≠ 0) :
      (x+t)/(y+a*t) = u ↔ x-u*y = (u*a-1)*t := by
    rw [div_eq_iff ht]
    constructor <;> intro e <;> linear_combination e
  have step : (∑ t ∈ univ.erase (-y/a), χ (x+t) * χ (y+a*t)) =
      ∑ u ∈ univ.erase (1/a), χ u := by
    apply sum_bij (fun t _ => (x+t)/(y+a*t))
    · intro t ht
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro bad
      have e := (key t _ (avoid t ht)).mp bad
      rw [div_mul_cancel₀ _ ha, sub_self, zero_mul] at e
      field_simp at e
      apply h
      linear_combination -e
    · intro t ht v hv he
      rw [div_eq_div_iff (avoid t ht) (avoid v hv)] at he
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (t-v)*(y-a*x) = 0 from by
        linear_combination he)).resolve_right
      exact sub_ne_zero.mpr h
    · intro u hu
      have ne : u*a-1 ≠ 0 :=
        sub_ne_zero.mpr (fun he => (mem_erase.mp hu).1 ((eq_div_iff ha).mpr he))
      let t := (x-u*y)/(u*a-1)
      have e : x-u*y = (u*a-1)*t := (mul_div_cancel₀ _ ne).symm
      have nz : y+a*t ≠ 0 := by
        intro bad
        apply h
        linear_combination -a*e + (1-a*u)*bad
      exact ⟨t, mem_erase.mpr ⟨fun bad => nz ((excl t).mpr bad), mem_univ _⟩,
        (key t u nz).mpr e⟩
    · intro t ht
      exact ratio _ _ (avoid t ht)
  rw [← add_sum_erase _ _ (mem_univ (-y/a)), (excl _).mpr rfl, zero,
    mul_zero, zero_add, step]
  rw [← add_sum_erase _ _ (mem_univ (1/a))] at total
  linarith

/-- Two simultaneous agreements of different rows force the same multiplier. -/
theorem singleAlignment {K : Type*} [Field K] {u v r a b : K}
    (diff : u ≠ v) (first : a*u = a*v + r) (second : b*u = b*v + r) :
    a = b := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b)*(u-v) = 0 from by
    linear_combination first - second)).resolve_right
  exact sub_ne_zero.mpr diff

/-- Gain under independent affine changes of the mean signs. Here T is
the new expected sign sum and Y is the new lag score before rounding. -/
theorem transfer (N d S E C u v T Y : ℝ)
    (hN : 0 ≤ N) (hd : 0 ≤ d) (hE : -2*d ≤ E)
    (hu : 0 ≤ u) (hv : u ≤ 1+v)
    (mass : T = u*S + v*N)
    (score : Y = d + (u*E + 2*v*d) -
      (u^2*C + u*v*(2*S-E) + v^2*(N-d))) :
    N*u^2*(d+E-C) ≤ N*Y + T^2 := by
  rw [mass, score]
  have h : 0 ≤ N * (u*(1+v-u)*(E+2*d) + (1+v-u)^2*d) := by
    exact mul_nonneg hN (add_nonneg (mul_nonneg
      (mul_nonneg hu (sub_nonneg.mpr hv)) (by linarith)) (mul_nonneg (sq_nonneg _) hd))
  linarith [sq_nonneg (u*S)]

#print axioms transfer
#print axioms singleAlignment
#print axioms wrapFour
#print axioms offDiagonal
#print axioms windowEnergy
#print axioms boundary
#print axioms surplus
#print axioms smallLag
#print axioms firstWrap
#print axioms secondRow
#print axioms thirdRow
end SquareRoot
