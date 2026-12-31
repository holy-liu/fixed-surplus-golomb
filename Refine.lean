import Rows

/-!
# Exact mesh refinement

Repeat each entry q times. A sum of pair-difference autocorrelations
repairs the diagonal term and yields exact linear interpolation.
-/
noncomputable section
namespace Lag
open Finset
variable {m n q : ℕ} {x y : Row}

def repeatRow (q : ℕ) (x : Row) : Row := fun i => x (i/q)

theorem repeat_cut (hx : Cut n x) (hq : 0 < q) : Cut (n*q) (repeatRow q x) :=
  fun _ hi => hx _ ((Nat.le_div_iff_mul_le hq).mpr hi)

theorem rectangles (f : Row) (n q : ℕ) :
    ∑ i ∈ range (n*q), f i =
      ∑ i ∈ range n, ∑ a ∈ range q, f (i*q+a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem repeat_eval (x : Row) {a : ℕ} (ha : a < q) (i : ℕ) :
    repeatRow q x (i*q+a) = x i := by
  have hq : 0 < q := by omega
  unfold repeatRow
  rw [Nat.mul_comm i, Nat.mul_add_div hq, Nat.div_eq_of_lt ha, Nat.add_zero]

theorem repeat_pre (x : Row) (j : ℕ) {r : ℕ} (hr : r < q) :
    pre (repeatRow q x) (j*q+r) = ((q:ℝ)-r)*pre x j + (r:ℝ)*pre x (j+1) := by
  have sum (i a : ℕ) (ha : a ≤ q) :
      ∑ u ∈ range a, repeatRow q x (i*q+u) = (a:ℝ)*x i := by
    rw [sum_congr rfl (g := fun _ => x i)
      (fun u hu => repeat_eval x ((mem_range.mp hu).trans_le ha) i)]
    simp
  unfold pre
  rw [sum_range_add,rectangles,sum j r hr.le,sum_range_succ x]
  simp only [sum _ q le_rfl, ← mul_sum]
  ring

theorem repeat_ac (hx : Cut n x) (j : ℕ) {r : ℕ} (hr : r < q) :
    ac (repeatRow q x) (j*q+r) = ((q:ℝ)-r)*ac x j + (r:ℝ)*ac x (j+1) := by
  have hq : 0 < q := by omega
  rw [(repeat_cut hx hq).expand, rectangles, hx.expand, hx.expand,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let f : Row := fun a => repeatRow q x (i*q+a)*repeatRow q x (i*q+a+(j*q+r))
  have e : (∑ a ∈ range q, f a) =
      (∑ a ∈ range (q-r), f a) + ∑ a ∈ range r, f (q-r+a) := by
    rw [← sum_range_add,Nat.sub_add_cancel hr.le]
  have s1 (a) (ha : a ∈ range (q-r)) : f a = x i*x (i+j) := by
    have := mem_range.mp ha
    unfold f
    rw [repeat_eval x (show a < q by omega),show i*q+a+(j*q+r) =
      (i+j)*q+(a+r) by ring,repeat_eval x (show a+r < q by omega)]
  have s2 (a) (ha : a ∈ range r) : f (q-r+a) = x i*x (i+(j+1)) := by
    have := mem_range.mp ha
    unfold f
    rw [repeat_eval x (show q-r+a < q by omega),
      show i*q+(q-r+a)+(j*q+r) = (i+(j+1))*q+a by
        rw [Nat.add_mul, Nat.add_mul, one_mul]; omega,
      repeat_eval x (show a < q by omega)]
  refine e.trans ?_
  rw [sum_congr rfl s1,sum_congr rfl s2]
  simp [Nat.cast_sub hr.le]


def unitAt (a : ℕ) : Row := fun i => if a = i then 1 else 0

theorem unit_cut (a) (ha : a ∈ range q) : Cut q (unitAt a) := by
  intro i hi
  exact if_neg (ne_of_lt (lt_of_lt_of_le (mem_range.mp ha) hi))

theorem unit_ac (a) (ha : a ∈ range q) (j : ℕ) :
    ac (unitAt a) j = if j = 0 then 1 else 0 := by
  rw [(unit_cut a ha).expand]
  rw [sum_eq_single_of_mem a ha]
  · simp [unitAt]
  · intro i _ hi
    simp [unitAt, Ne.symm hi]

theorem mean_ac (q j : ℕ) :
    ac (avg q unitAt) j = ((q-j:ℕ):ℝ) * ((1/(q:ℝ))*(1/q)) := by
  have u (i) : avg q unitAt i = if i < q then 1/(q:ℝ) else 0 := by
    simp [avg,unitAt]
    split <;> simp_all
  rw [(avg_cut q unit_cut).expand]
  calc
    _ = ∑ _i ∈ range (q-j), (1/(q:ℝ))*(1/q) := by
      rw [← sum_subset (f := fun i => avg q unitAt i * avg q unitAt (i+j))
        (range_mono (Nat.sub_le q j)) (by
          intro i _ hi
          have h := mt mem_range.mpr hi
          rw [u (i+j),if_neg (by omega),mul_zero])]
      exact sum_congr rfl fun i hi => by
        have := mem_range.mp hi
        rw [u,u,if_pos (show i < q by omega),if_pos (show i+j < q by omega)]
    _ = _ := by simp

theorem spike (hq : 0 < q) (m : ℝ) :
    ∃ v : Row, Cut q v ∧ ∀ j,
      ac v j = m^2*((if j = 0 then (q:ℝ)^2 else 0) - ((q-j:ℕ):ℝ)) := by
  have pos : 0 < (q:ℝ) := by positivity
  obtain ⟨v,hv,e⟩ := ac_weighted (range q) (fun a i => unitAt a i - avg q unitAt i)
    (fun a ha => (unit_cut a ha).minus (avg_cut q unit_cut)) (m^2*q) (by positivity)
  refine ⟨v,hv,fun j => ?_⟩
  rw [e,variance hq unit_cut, mean_ac,
    sum_congr rfl (fun a ha => unit_ac a ha j),sum_const,card_range,nsmul_eq_mul]
  split <;> field_simp
  all_goals ring

theorem interpolate {m : ℝ} (hq : 0 < q) (hm : 0 < m) (hx : Cut n x) (hy : Cut n y) :
    ∃ v : Row, Cut (n*q+q) v ∧
    ∀ j r : ℕ, r < q →
      score (m*(q:ℝ)) (repeatRow q x) v (j*q+r) =
      (((q:ℝ)-r)*score m x y j + (r:ℝ)*score m x y (j+1))/q := by
  obtain ⟨w,hw,ew⟩ := spike hq m
  obtain ⟨v,hv,ev⟩ := compress ((repeat_cut hy hq).mono (Nat.le_add_right _ q))
    (hw.mono (Nat.le_add_left _ _))
  refine ⟨v,hv,?_⟩
  intro j r hr
  have diag : (if j*q+r = 0 then (q:ℝ)^2 else 0) -
      ((q-(j*q+r):ℕ):ℝ) =
      (if j*q+r = 0 then (q:ℝ)^2 else 0) - (if j = 0 then (q:ℝ)-r else 0) := by
    by_cases zero : j = 0
    · simp [zero,Nat.cast_sub hr.le]
    · have le : q ≤ j*q+r := by
        have step := Nat.mul_le_mul_right q (show 1 ≤ j by omega)
        omega
      rw [if_neg zero,Nat.sub_eq_zero_of_le le,Nat.cast_zero]
  have qp : 0 < (q:ℝ) := by positivity
  unfold score energy
  rw [ev,ew,diag,repeat_ac hx j hr,repeat_ac hy j hr,repeat_pre x j hr]
  simp only [Nat.succ_ne_zero, if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  split_ifs <;> field_simp <;> ring

theorem refine_mesh {t : ℝ} (hm : 0 < m) (hq : 0 < q) (h : admissible m t) :
    admissible (m*q) t := by
  obtain ⟨n,x,y,hx,hy,ux,he⟩ := h
  obtain ⟨v,hv,ev⟩ := interpolate hq (by positivity : 0 < (m:ℝ)) hx hy
  refine ⟨_,repeatRow q x,v,(repeat_cut hx hq).mono (by omega),hv,fun i => ux _,?_⟩
  intro i
  obtain ⟨j,r,hr,e⟩ : ∃ j r, r < q ∧ i = j*q+r :=
    ⟨i/q,i%q,Nat.mod_lt i hq,(Nat.div_add_mod' i q).symm⟩
  rw [e,Nat.cast_mul,ev _ _ hr,le_div_iff₀ (by positivity)]
  have non : 0 ≤ (q:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr.le)
  linarith [mul_le_mul_of_nonneg_left (he j) non,
    mul_le_mul_of_nonneg_left (he (j+1)) (Nat.cast_nonneg (α := ℝ) r)]

#print axioms repeat_ac
#print axioms spike
#print axioms interpolate
#print axioms refine_mesh
end Lag
