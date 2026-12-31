import SiteGram

/-!
# Finite integer certificates of a strict diameter bound
-/
namespace Site
open Finset Lag Exact

def bonus (N : ℕ) (v z : List ℤ) : ℤ :=
  ((List.range N).map (fun j => max 0 (izero v z j))).sum

def cost (N b : ℕ) (Q : ℤ) (v z : List ℤ) : ℤ :=
  ((z.length:ℤ) - 4*b)*Q^2 + 4*b*idot v v + idot z z -
  2*Q*z.sum + 4*bonus N v z

theorem value (N b : ℕ) (v z : List ℤ) {Q : ℤ} (hq : 0 < Q) :
    budget N b v.length z.length (realRow Q v) (realRow Q z) =
    (cost N b Q v z : ℝ) / (Q:ℝ)^2 := by
  have qp : 0 < (Q:ℝ) := by exact_mod_cast hq
  have p : 0 < (Q:ℝ)^2 := by positivity
  have e : (∑ j ∈ range N, max 0 (lagPair v.length (realRow Q v) (realRow Q z) j))
      = (bonus N v z:ℝ) / (Q:ℝ)^2 := by
    unfold bonus
    rw [lsum]
    simp only [int_pair,Int.cast_sum,Int.cast_max,Int.cast_zero,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]
  rw [budget,int_norm,int_norm,int_mass,e,cost]
  push_cast
  field_simp

def accept (n b : ℕ) (Q : ℤ) (v z : List ℤ) : Bool :=
  decide (0 < b) && decide (0 < Q) && decide (v.sum = Q) &&
  decide (n+v.length ≤ z.length) &&
  (List.range v.length).all (fun i => decide (0 ≤ izero v v i)) &&
  decide (cost (n+1) b Q v z < 0)

theorem lower {n b : ℕ} {Q : ℤ} {v z : List ℤ} (ok : accept n b Q v z = true) :
    n < diameter b := by
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨hb,hq⟩,massq⟩,len⟩,acq⟩,neg⟩ := ok
  have hw := int_cut Q v
  have non (j : ℕ) : 0 ≤ ac (realRow Q v) j := by
    by_cases s : j < v.length
    · rw [int_ac]
      exact div_nonneg (by exact_mod_cast acq j s) (sq_nonneg _)
    · rw [hw.ac_zero j (by omega)]
  have mw : mass (realRow Q v) v.length = 1 := by
    have qp : 0 < (Q:ℝ) := by exact_mod_cast hq
    rw [int_mass,massq,div_self qp.ne']
  by_contra! h
  have f := (allDiameters hb n).mpr h
  have est := test (H := z.length) f (by omega) hw non mw (realRow Q z)
  rw [value _ _ _ _ hq] at est
  exact (not_lt_of_ge est) (div_neg_of_neg_of_pos (by exact_mod_cast neg) (by positivity))

#print axioms value
#print axioms lower
end Site
