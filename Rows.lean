import Scalar
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

noncomputable section
namespace Lag
open Finset

def UnitRow (x : Row) : Prop := ∀ i, |x i| ≤ 1
def pre (x : Row) (j : ℕ) := ∑ i ∈ range j, x i
def energy (x y : Row) (j : ℕ) : ℝ := 2*ac x j + ac y j
def score (m : ℝ) (x y : Row) (j : ℕ) : ℝ :=
  ((j:ℝ) + 2*pre x j - energy x y j) / m + if j = 0 then m else 0
def admissible (m : ℕ) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (x y : Row), Cut n x ∧ Cut n y ∧ UnitRow x ∧ ∀ j, t ≤ score m x y j
def scale (r : ℝ) (x : Row) : Row := fun i => r*x i
def trunc (n : ℕ) (x : Row) : Row := fun i => if i < n then x i else 0
def tail (k : ℕ) (x : Row) : Row := fun i => x (k+i)
variable {x y : Row} {n m k : ℕ}

theorem Cut.scale (h : Cut n x) (r : ℝ) : Cut n (Lag.scale r x) := fun i hi => by
  simp [Lag.scale,h i hi]

theorem trunc_cut (n : ℕ) (x : Row) : Cut n (trunc n x) :=
  fun i hi => if_neg (by omega)

theorem Cut.tail (h : Cut n x) (k : ℕ) : Cut n (Lag.tail k x) :=
  fun i hi => h _ (by omega)

theorem Cut.scale_ac (h : Cut n x) (r : ℝ) (j : ℕ) : ac (Lag.scale r x) j = r^2 * ac x j := by
  rw [(h.scale r).expand,h.expand,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold Lag.scale
  ring

theorem Cut.tail_total (h : Cut n x) (k j : ℕ) : ac (Lag.tail k x) j =
    ac x j - ∑ i ∈ range k, x i * x (i+j) := by
  rw [(h.tail k).expand, (h.mono (show n ≤ k+n by omega)).expand,sum_range_add]
  simp [Lag.tail, Nat.add_assoc]

theorem Cut.diff (h : Cut n x) (j : ℕ) : |ac x j| ≤ ac x 0 := by
  have le : ∑ i ∈ range n, x (i+j)^2 ≤ ac x 0 := by
    have e := h.tail_total j 0
    rw [(h.tail j).ac0] at e
    simp only [Lag.tail,Nat.add_comm j, Nat.add_zero,← sq] at e
    exact e.trans_le (sub_le_self _ (sum_nonneg fun i _ => sq_nonneg _))
  rw [h.expand j]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range n, ((x i)^2+(x (i+j))^2)/2 := by
      apply sum_le_sum
      intro i _
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+x (i+j)),sq_nonneg (x i-x (i+j))]
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← h.ac0]
      linarith

theorem energy_abs (hx : Cut n x) (hy : Cut n y) (j : ℕ) :
    |energy x y j| ≤ energy x y 0 := by
  unfold energy
  refine (abs_add_le _ _).trans (add_le_add ?_ (hy.diff j))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (hx.diff j) (by norm_num)

theorem pre_step (h : UnitRow x) (a b : ℕ) :
    |pre x (a+b) - pre x a| ≤ (b:ℝ) := by
  unfold pre
  rw [sum_range_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := range b) (fun i _ => h (a+i)))

theorem pre_abs (h : UnitRow x) (j : ℕ) : |pre x j| ≤ (j:ℝ) := by
  simpa [pre] using pre_step h 0 j

theorem pre_large (hx : Cut n x) (j : ℕ) :
    -(j:ℝ)/2 - 2*ac x 0 ≤ 2*pre x j := by
  have le : ∑ i ∈ range j, x i ^2 ≤ ac x 0 := by
    rw [(hx.mono (le_max_left n j)).ac0]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right n j)) (fun i _ _ => sq_nonneg _)
  have q := sum_le_sum (s := range j) (fun (i : ℕ) _ =>
    (show - (1:ℝ)/2 - 2*(x i)^2 ≤ 2*x i by nlinarith [sq_nonneg (2*x i + 1)]))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at q
  unfold pre
  linarith

theorem long_score (hx : Cut n x) (hy : Cut n y) (hm : 0 < m)
    (he : energy x y 0 ≤ (m:ℝ)^2) (j : ℕ) (hj : 8*m^2 ≤ j) :
    (m:ℝ) ≤ score m x y j := by
  have pos : 0 < (m:ℝ) := by positivity
  have a : 8*(m:ℝ)^2 ≤ (j:ℝ) := by exact_mod_cast hj
  have e := (abs_le.mp (energy_abs hx hy j)).2
  have f : 2*ac x 0 ≤ (m:ℝ)^2 := by unfold energy at he; linarith [hy.nonneg]
  unfold score
  refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
  rw [le_div_iff₀ pos]
  nlinarith [pre_large hx j]

theorem at_zero {c : ℝ} (hm : 0 < m) :
    c ≤ score m x y 0 ↔ energy x y 0 ≤ (m:ℝ)^2 - c*m := by
  have pos : 0 < (m:ℝ) := by positivity
  simp only [score,pre,range_zero,sum_empty, Nat.cast_zero, mul_zero, add_zero, if_true]
  rw [← sub_le_iff_le_add, le_div_iff₀ pos]
  constructor <;> intro <;> nlinarith

theorem Cut.plus (hx : Cut n x) (hy : Cut n y) :
    Cut n (fun i => x i + y i) := fun i hi => by simp [hx i hi,hy i hi]

theorem Cut.minus (hx : Cut n x) (hy : Cut n y) :
    Cut n (fun i => x i - y i) := fun i hi => by simp [hx i hi,hy i hi]

theorem ac_weighted {ι : Type*} (s : Finset ι) (u : ι → Row)
    (hu : ∀ a ∈ s, Cut n (u a)) (r : ℝ) (hr : 0 ≤ r) :
    ∃ z : Row, Cut n z ∧ ∀ j, ac z j = (∑ a ∈ s, ac (u a) j)*r := by
  obtain ⟨v,hv,e⟩ := compress_sum s u hu
  exact ⟨_, hv.scale (Real.sqrt r), fun j =>
    by rw [hv.scale_ac,Real.sq_sqrt hr,e,mul_comm]⟩

def avg (k : ℕ) (u : ℕ → Row) : Row :=
  fun i => (∑ a ∈ range k, u a i) / k

theorem avg_cut {u : ℕ → Row} (k : ℕ) (hu : ∀ a ∈ range k, Cut n (u a)) :
    Cut n (avg k u) := by
  intro i hi
  unfold avg
  rw [sum_eq_zero (fun a ha => hu a ha i hi), zero_div]

theorem avg_unit {u : ℕ → Row} (hk : 0 < k) (hu : ∀ a ∈ range k, UnitRow (u a)) :
    UnitRow (avg k u) := by
  intro i
  unfold avg
  rw [abs_div, abs_of_pos (by positivity : 0 < (k:ℝ)), div_le_iff₀ (by positivity),one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := range k) fun a ha => hu a ha i)

theorem pre_avg (k : ℕ) (u : ℕ → Row) (j : ℕ) :
    pre (avg k u) j = (∑ a ∈ range k, pre (u a) j)/k := by
  unfold pre avg
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem variance {u : ℕ → Row} (hk : 0 < k) (hu : ∀ a ∈ range k, Cut n (u a)) (j : ℕ) :
    (∑ a ∈ range k, ac (fun i => u a i - avg k u i) j) =
    (∑ a ∈ range k, ac (u a) j) - (k:ℝ)*ac (avg k u) j := by
  have pos : 0 < (k:ℝ) := by positivity
  have h := avg_cut k hu
  have eq (i : ℕ) : ∑ a ∈ range k, u a i = (k:ℝ)*avg k u i := by
    unfold avg
    field_simp
  rw [sum_congr rfl (fun a ha => ((hu a ha).minus h).expand j),
      sum_congr (s₁ := range k) rfl (fun a ha => (hu a ha).expand j), h.expand,
      sum_comm, sum_comm (s := range k) (t := range n), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [sub_mul,mul_sub,sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const,card_range,nsmul_eq_mul,eq]
  ring

theorem average_profile {u v : ℕ → Row} (hk : 0 < k)
    (hu : ∀ a ∈ range k, Cut n (u a)) (hv : ∀ a ∈ range k, Cut n (v a)) :
    ∃ z : Row, Cut n z ∧ ∀ j,
      energy (avg k u) z j = (∑ a ∈ range k, energy (u a) (v a) j) / k := by
  have pos : 0 < (k:ℝ) := by positivity
  obtain ⟨s,hs,es⟩ := ac_weighted (range k) (fun a i => u a i - avg k u i)
    (fun a ha => (hu a ha).minus (avg_cut k hu)) (2/k) (by positivity)
  obtain ⟨t,ht,et⟩ := ac_weighted (range k) v hv (1/k) (by positivity)
  obtain ⟨z,hz,ez⟩ := compress hs ht
  refine ⟨z,hz,fun j => ?_⟩
  unfold energy
  rw [ez,es,et,variance hk hu,sum_add_distrib,← mul_sum]
  field_simp
  ring

#print axioms long_score
#print axioms variance
#print axioms average_profile
end Lag
