import PartialCell

/-!
# Prefix sums and the exact loss in coarsening

Averaging the corrected ends gives precisely the same triangular
average of fine prefixes as the one used for correlations.
-/
noncomputable section
namespace Lag
open Finset
variable {n q j m : ℕ} {x y : Row} {t : ℝ}

theorem sum_steps (f : Row) (s q : ℕ) :
    ∑ a ∈ range q, pre f (s+a) = (q:ℝ)*pre f s +
    ∑ a ∈ range q, ((q:ℝ)-1-a)*f (s+a) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih,sum_range_succ (fun a => ((↑(q+1):ℝ)-1-a)*f (s+a))]
    have e : ∑ a ∈ range q, ((↑(q+1):ℝ)-1-a)*f (s+a) =
        (∑ a ∈ range q, ((q:ℝ)-1-a)*f (s+a)) +
        ∑ a ∈ range q, f (s+a) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      push_cast; ring
    rw [e,show pre f (s+q) = pre f s + ∑ a ∈ range q, f (s+a) by exact sum_range_add f s q]
    unfold pre
    push_cast
    ring

theorem prefix_ends (x : Row) (hq : 0 < q) (hj : 0 < j) :
    pre (avg q (ends q x)) j =
    (∑ a ∈ range q, ∑ b ∈ range q, pre x (gap (j*q) a b))/(q:ℝ)^3 := by
  have qp : 0 < (q:ℝ) := by positivity
  have h : q ≤ j*q := by simpa using Nat.mul_le_mul_right q hj
  have step (a) (ha : a ∈ range q) :
      pre (ends q x a) j = pre (phase q x a) j +
      ((q:ℝ)-1-a)*smooth q x (j*q+a)/q := by
    unfold ends keep
    rw [boosted_pre (chance_range ha).1 _ hj]
    unfold chance phase
    field_simp
    ring
  have pair (a) :
      ∑ b ∈ range q, pre x (gap (j*q) a b) = (q:ℝ)*pre (smooth q x) (j*q+a) := by
    rw [smooth,pre_avg,mul_div_cancel₀ _ qp.ne']
    apply sum_congr rfl
    intro b hb
    have := mem_range.mp hb
    rw [delay_pre, show gap (j*q) a b = j*q+a-b by unfold gap; omega]
  have phase_sum :
      ∑ a ∈ range q, pre (phase q x a) j = pre (smooth q x) (j*q) := by
    unfold pre phase
    rw [rectangles,sum_comm]
  rw [pre_avg, sum_congr rfl step, sum_add_distrib,phase_sum,← sum_div]
  simp only [pair, ← mul_sum]
  rw [sum_steps]
  field_simp

theorem sum_index (q : ℕ) :
    ∑ a ∈ range q, (a:ℝ) = (q:ℝ)*(q-1:ℝ)/2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem sum_square (q : ℕ) :
    ∑ a ∈ range q, (a:ℝ)^2 = (q:ℝ)*(q-1:ℝ)*(2*q-1)/6 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem first_cost (hq : 0 < q) :
    ∑ a ∈ range q, 2*chance q a*(1-chance q a) =
      ((q:ℝ)^2-1)/(3*q) := by
  have qp : 0 < (q:ℝ) := by positivity
  have e (a : ℕ) : 2*chance q a*(1-chance q a) =
      ((2:ℝ)*q-2 + (2*q-4)*a - 2*(a:ℝ)^2)/(q:ℝ)^2 := by
    unfold chance
    field_simp
    ring
  simp only [e,← sum_div,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,sum_index,sum_square]
  field_simp
  ring

theorem zero_cost (q : ℕ) :
    ∑ a ∈ range q, ∑ b ∈ range q, (gap 0 a b : ℝ) =
      ((q:ℝ)^3-q)/3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (n := q),sum_add_distrib,ih,
      show gap 0 q q = 0 by simp [gap], Nat.cast_zero,add_zero]
    have l (a) (ha : a ∈ range q) : (gap 0 a q : ℝ) = (q:ℝ)-a := by
      have h := mem_range.mp ha
      rw [show gap 0 a q = q-a by unfold gap; omega, Nat.cast_sub h.le]
    have r (a) (ha : a ∈ range q) : (gap 0 q a : ℝ) = (q:ℝ)-a := by
      have h := mem_range.mp ha
      rw [show gap 0 q a = q-a by unfold gap; omega, Nat.cast_sub h.le]
    rw [sum_congr rfl l,sum_congr rfl r]
    simp only [sum_sub_distrib,sum_index,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

theorem gap_cost (q : ℕ) (hj : 0 < j) :
    ∑ a ∈ range q, ∑ b ∈ range q, (gap (j*q) a b : ℝ) =
      (j:ℝ)*q^3 := by
  have h : q ≤ j*q := by simpa using Nat.mul_le_mul_right q hj
  have e (a b : ℕ) (hb : b ∈ range q) : (gap (j*q) a b : ℝ) =
      (j:ℝ)*q+a-b := by
    have := mem_range.mp hb
    rw [show gap (j*q) a b = j*q+a-b by unfold gap; omega,
      Nat.cast_sub (show b ≤ j*q+a by omega)]
    push_cast
    rfl
  rw [sum_congr rfl (fun a _ => sum_congr rfl (fun b hb => e a b hb))]
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    sum_add_distrib,sum_index]
  ring

theorem all_cost {p : ℕ} (hp : 0 < p) (s : ∀ i, t ≤ score p x y i)
    (q j : ℕ) :
    ∑ a ∈ range q, ∑ b ∈ range q, energy x y (gap (j*q) a b) ≤
    (∑ a ∈ range q, ∑ b ∈ range q, (gap (j*q) a b : ℝ)) +
    2*(∑ a ∈ range q, ∑ b ∈ range q, pre x (gap (j*q) a b)) -
      (q:ℝ)*(q*(t*p)) + q*(if j = 0 then (p:ℝ)^2 else 0) := by
  have e (a) (ha : a ∈ range q) (b) (hb : b ∈ range q) :
      energy x y (gap (j*q) a b) ≤ (gap (j*q) a b : ℝ) +
        2*pre x (gap (j*q) a b)-t*p +
        (if j=0 ∧ a=b then (p:ℝ)^2 else 0) := by
    simp only [← gap_zero (mem_range.mp ha) (mem_range.mp hb) j]
    exact (score_test hp x y t _).mp (s _)
  have agg := sum_le_sum (s := range q) (fun a ha => sum_le_sum (s := range q) (e a ha))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul,diag_sum] at agg
  linarith

theorem diagonal_cost {p : ℕ} (hp : 0 < p) (s : ∀ i, t ≤ score p x y i)
    (ux : UnitRow x) (_hq : 0 < q) :
    (∑ a ∈ range q, ∑ b ∈ range q, energy x y (gap 0 a b)) ≤
    (q:ℝ)^3-q - q*(q*(t*p)) + q*(p:ℝ)^2 := by
  have b := all_cost hp s q 0
  simp only [zero_mul,zero_cost,if_true] at b
  have e := sum_le_sum (s := range q) (fun a _ => sum_le_sum (s := range q) fun r _ =>
    (abs_le.mp (pre_abs ux (gap 0 a r))).2)
  rw [zero_cost] at e
  linarith

theorem exact_coarse {p : ℕ} (hp : 0 < p) (hm : 0 < m) (hq : 0 < q)
    (size : (p:ℝ)^2 ≤ ((m:ℝ)^2-4/3)*q^2)
    (hs : admissible p t) : admissible m (t*p/(m*q:ℝ)) := by
  have qp : 0 < (q:ℝ) := by positivity
  have mp : 0 < (m:ℝ) := by positivity
  obtain ⟨n,x,y,hx,hy,ux,s⟩ := hs
  obtain ⟨v,hv,e⟩ := ends_energy hx hy ux hq
  refine ⟨n+q,avg q (ends q x),v,avg_cut q (fun a _ => ends_cut hx hq a),hv,
    avg_unit hq (fun a ha => ends_unit ux hq ha),fun j => ?_⟩
  by_cases hj : j=0
  · subst j
    rw [at_zero hm]
    refine (e 0).trans ?_
    rw [if_pos rfl,first_cost hq,zero_mul]
    have g := diagonal_cost hp s ux hq
    have w := mul_le_mul_of_nonneg_left size qp.le
    field_simp
    linarith
  · have g := all_cost hp s q j
    rw [gap_cost q (Nat.pos_of_ne_zero hj),if_neg hj] at g
    rw [score_test hm,prefix_ends x hq (Nat.pos_of_ne_zero hj)]
    refine (e j).trans ?_
    simp only [if_neg hj]
    field_simp
    linarith

#print axioms prefix_ends
#print axioms first_cost
#print axioms zero_cost
#print axioms exact_coarse
end Lag
