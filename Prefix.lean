import Dilation

/-!
# A prefix estimate from a one-sided average

Prepending negative units does not increase a prefix of a capped
row. The uniform average of these shifts has small squared norm by
the Gram inequality at all lags below the mesh rate.
-/
noncomputable section
namespace Lag.Taper
open Finset
variable {x y : Row} {m n : ℕ} {t : ℝ}

theorem guard (ux : UnitRow x) (a j : ℕ) : pre (guardRow x a) j ≤ pre x j := by
  have init (k : ℕ) (hk : k ≤ a) :
      ∑ i ∈ range k, guardRow x a i = -(k:ℝ) := by
    unfold guardRow
    rw [sum_congr rfl (g := fun _ => (-1:ℝ)) (fun i hi =>
      if_pos (lt_of_lt_of_le (mem_range.mp hi) hk))]
    simp
  by_cases h : j ≤ a
  · rw [pre,init _ h]
    exact (abs_le.mp (pre_abs ux j)).1
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ j)
  have e : pre (guardRow x a) (a+b) = -(a:ℝ)+pre x b := by
    unfold pre
    rw [sum_range_add,init a le_rfl]
    simp [guardRow]
  rw [e,Nat.add_comm a b]
  linarith [(abs_le.mp (pre_step ux b a)).1]

theorem low_prefix (mp : 0 < m) (hx : Cut n x) (hy : Cut n y)
    (ux : UnitRow x) (ok : ∀ j, t ≤ score m x y j) (j : ℕ) :
    t*m - 2*m - (j:ℝ)/2 ≤ 2*pre x j := by
  let w : Row := fun _ => 1/m
  have pos : 0 < (m:ℝ) := by positivity
  have nw (i) (_hi : i ∈ range m) : 0 ≤ w i := by unfold w; positivity
  have mw : mass w m = 1 := by
    simp [mass,w,pos.ne']
  have cw : 2*center w m = (m:ℝ)-1 := by
    unfold center w
    rw [← sum_mul,sum_linear]
    field_simp
  have rw' : (m:ℝ)^2*norm2 w m = (m:ℝ) := by
    simp only [norm2,w,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have g := gram_estimate hx hy (Nat.le_add_right (n+m) j) nw mw mp ok
  rw [cw,rw'] at g
  let v := mixed m w (guardRow x)
  have p : pre v j ≤ pre x j := by
    change (∑ i ∈ range j, ∑ a ∈ range m, w a*guardRow x a i) ≤ _
    rw [sum_comm]
    simp only [← mul_sum]
    calc
      _ ≤ ∑ a ∈ range m, w a * pre x j :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (guard ux a j) (nw a ha)
      _ = _ := by rw [← sum_mul,show ∑ a ∈ range m, w a = 1 from mw,one_mul]
  have e : ∑ i ∈ range j, v i ^2 ≤ norm2 v (n+m+j) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left j _)) (fun _ _ _ => sq_nonneg _)
  have h := sum_le_sum (s := range j) fun (i : ℕ) _ =>
    (show - (1:ℝ)/2 - 2*(v i)^2 ≤ 2*v i by nlinarith [sq_nonneg (2*v i+1)])
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  change _ ≤ _ - 2*norm2 v (n+m+j) at g
  unfold pre at p ⊢
  linarith

#print axioms guard
#print axioms low_prefix
end Lag.Taper
