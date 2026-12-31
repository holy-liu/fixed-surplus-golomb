import Rows

/-!
# Truncating an arbitrary finite profile

Average the autocorrelations of all length-h windows, with zero padding
on both sides. The lag-j result is (h-j)/h times the original.
Retain only the mean of the initial windows as an end vector and put
the variance and all later windows into a single auxiliary row.
-/

noncomputable section
namespace Lag
open Finset
variable {n h m : ℕ} {x y : Row}

def first (x : Row) (a : ℕ) : Row := trunc a x
def rest (x : Row) (h a : ℕ) : Row := trunc h (tail a x)

theorem trunc_ac (hx : Cut n x) (h j : ℕ) :
    ac (trunc h x) j = ac x j - ac (tail (h-j) x) j := by
  rw [hx.tail_total,sub_sub_cancel, (trunc_cut h x).expand]
  symm
  calc
    _ = ∑ i ∈ range (h-j), (trunc h x) i * (trunc h x) (i+j) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      simp [trunc, show i < h by omega, show i+j < h by omega]
    _ = _ := by
      apply sum_subset (range_mono (Nat.sub_le _ _))
      intro i _ hi
      have := not_lt.mp (mt mem_range.mpr hi)
      rw [show trunc h x (i+j) = 0 from (trunc_cut h x) _ (by omega),mul_zero]

theorem telescope (f : Row) (hf : Cut n f) (l : ℕ) :
    (∑ i ∈ range n, (f i - f (i+l))) = ∑ i ∈ range l, f i := by
  have e : (∑ i ∈ range (n+l), f i) = ∑ i ∈ range n, f i := by
    rw [sum_range_add,sum_eq_zero (s := range l) (fun i _ => hf (n+i) (by omega)),add_zero]
  rw [Nat.add_comm, sum_range_add] at e
  rw [sum_sub_distrib]
  simp only [Nat.add_comm l] at e
  linarith

theorem windows (hx : Cut n x) (h j : ℕ) (hj : j ≤ h) :
    (∑ a ∈ range h, ac (first x a) j) + (∑ a ∈ range n, ac (rest x h a) j) =
      ((h:ℝ)-j) * ac x j := by
  let f : Row := fun a => ac (tail a x) j
  have hf : Cut n f := by
    intro a ha
    unfold f
    rw [(hx.tail a).expand]
    apply sum_eq_zero
    intro i _
    rw [show tail a x i = 0 from hx (a+i) (by omega),zero_mul]
  have a : (∑ p ∈ range h, ac (first x p) j) =
      ((h:ℝ)-j)*ac x j - ∑ p ∈ range (h-j), f p := by
    conv_lhs => rw [← Nat.add_sub_of_le hj, sum_range_add]
    have zero : ∑ i ∈ range j, ac (first x i) j = 0 := by
      exact sum_eq_zero fun i hi => (trunc_cut i x).ac_zero j (le_of_lt (mem_range.mp hi))
    rw [zero,zero_add]
    have e (p : ℕ) : ac (first x (j+p)) j = ac x j - f p := by
      rw [first,trunc_ac hx, Nat.add_sub_cancel_left]
    simp only [e,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hj]
  have b : (∑ p ∈ range n, ac (rest x h p) j) = ∑ p ∈ range (h-j), f p := by
    rw [← telescope f hf]
    apply sum_congr rfl
    intro i _
    have et : tail (h-j) (tail i x) = tail (i+(h-j)) x := by
      funext a
      simp [tail,Nat.add_assoc]
    rw [rest, trunc_ac (hx.tail i),et]
  rw [a,b,sub_add_cancel]

theorem truncate_data (hx : Cut n x) (hy : Cut n y) (hh : 0 < h) :
    ∃ z : Row, Cut h z ∧ ∀ j ≤ h,
      energy (avg h (first x)) z j = ((h:ℝ)-j) * energy x y j / h := by
  have pos : 0 < (h:ℝ) := by positivity
  have hf (w : Row) (a) (ha : a ∈ range h) : Cut h (first w a) :=
    (trunc_cut a w).mono (le_of_lt (mem_range.mp ha))
  have hr (w : Row) (a) (_ : a ∈ range n) : Cut h (rest w h a) := trunc_cut h _
  obtain ⟨u,hu,eu⟩ := average_profile hh (hf x) (hf y)
  obtain ⟨v,hv,ev⟩ := ac_weighted (range n) (rest x h) (hr x) (2/h) (by positivity)
  obtain ⟨w,hw,ew⟩ := ac_weighted (range n) (rest y h) (hr y) (1/h) (by positivity)
  obtain ⟨p,hp,ep⟩ := compress hv hw
  obtain ⟨z,hz,ez⟩ := compress hu hp
  refine ⟨z,hz,fun j hj => ?_⟩
  have e1 := windows hx h j hj
  have e2 := windows hy h j hj
  have e3 := eu j
  unfold energy at e3 ⊢
  rw [sum_add_distrib,← mul_sum] at e3
  rw [ez,ep,ev,ew]
  have q := (eq_div_iff pos.ne').mp e3
  field_simp
  linarith

theorem truncate_prefix (hx : UnitRow x) (hh : 0 < h) (j : ℕ) (hj : j ≤ h) :
    pre x j - pre (avg h (first x)) j ≤ (j:ℝ)^2/h := by
  have pos : 0 < (h:ℝ) := by positivity
  have e (i) (hi : i ∈ range j) : x i - avg h (first x) i ≤ (j:ℝ)/h := by
    have ij := mem_range.mp hi
    unfold avg
    rw [sub_div' pos.ne',div_le_div_iff_of_pos_right pos]
    have eq : x i * h = ∑ _a ∈ range h, x i := by simp [mul_comm]
    rw [eq,← sum_sub_distrib,← Nat.add_sub_of_le hj, sum_range_add]
    have tailzero : ∑ a ∈ range (h-j), (x i - first x (j+a) i) = 0 := by
      apply sum_eq_zero
      intro a _
      simp [first,trunc,show i < j+a by omega]
    rw [tailzero,add_zero]
    calc
      _ ≤ ∑ _a ∈ range j, (1:ℝ) := by
        apply sum_le_sum
        intro a _
        unfold first trunc
        split
        · simp
        · simpa using (abs_le.mp (hx i)).2
      _ = _ := by simp
  unfold pre
  rw [← sum_sub_distrib]
  refine (sum_le_sum e).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem trim {t : ℝ} (hm : 2 ≤ m) (hs : admissible m t)
    (ht : 0 ≤ t) (hh : h = 96*m^4) :
    ∃ u v : Row, Cut h u ∧ Cut h v ∧ UnitRow u ∧
      ∀ j, t - 2/m ≤ score m u v j := by
  obtain ⟨n,x,y,hx,hy,ux,ok⟩ := hs
  have mp : 0 < m := by omega
  have pos : 0 < (m:ℝ) := by positivity
  have hp : 0 < h := by rw [hh]; positivity
  have hp' : 0 < (h:ℝ) := by positivity
  have eqh : (h:ℝ) = 96*(m:ℝ)^4 := by exact_mod_cast hh
  have et := (at_zero mp).mp (ok 0)
  have et' : energy x y 0 ≤ (m:ℝ)^2 := et.trans (sub_le_self _ (by positivity))
  have tm : t ≤ m := by
    have l : 0 ≤ energy x y 0 := by
      unfold energy
      linarith [hx.nonneg, hy.nonneg]
    by_contra! bad
    nlinarith
  let u := avg h (first x)
  have hu : Cut h u :=
    avg_cut h fun a ha => (trunc_cut a x).mono (le_of_lt (mem_range.mp ha))
  have uu : UnitRow u := by
    refine avg_unit hp ?_
    intro a _ i
    unfold first trunc
    split
    · exact ux _
    · norm_num
  obtain ⟨v,hv,ev⟩ := truncate_data hx hy hp
  have same : energy u v 0 = energy x y 0 := by
    change energy (avg h (first x)) v 0 = _
    rw [ev _ (Nat.zero_le _),Nat.cast_zero,sub_zero]
    field_simp
  refine ⟨u,v,hu,hv,uu,fun j => ?_⟩
  by_cases large : 8*m^2 ≤ j
  · exact le_trans (by linarith [show (0:ℝ) < 2/m by positivity] : t - 2/m ≤ (m:ℝ))
      (long_score hu hv mp (same.trans_le et') j large)
  have small : (j:ℝ) ≤ 8*(m:ℝ)^2 := by exact_mod_cast (le_of_not_ge large)
  have jh : j ≤ h := by
    have : (j:ℝ) ≤ h := by
      rw [eqh]
      have m1 : 1 ≤ (m:ℝ)^2 := by nlinarith [show 2 ≤ (m:ℝ) by exact_mod_cast hm]
      nlinarith [mul_le_mul_of_nonneg_right m1 (sq_nonneg (m:ℝ))]
    exact_mod_cast this
  have ep : (pre x j - pre u j)*h ≤ (j:ℝ)^2 :=
    (le_div_iff₀ hp').mp (truncate_prefix ux hp j jh)
  have ee : energy u v j * h = ((h:ℝ)-j) * energy x y j :=
    (eq_div_iff hp'.ne').mp (ev j jh)
  have lb : -(m:ℝ)^2 ≤ energy x y j :=
    (abs_le.mp ((energy_abs hx hy j).trans et')).1
  have ar : 2*(j:ℝ)^2 + j*(m:ℝ)^2 ≤ 2*h := by
    rw [eqh]
    have q := mul_self_le_mul_self (Nat.cast_nonneg j) small
    nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (m:ℝ)),sq_nonneg ((m:ℝ)^2)]
  have diff : 2*(pre x j-pre u j) + (energy u v j - energy x y j) ≤ 2 := by
    apply le_of_mul_le_mul_right _ hp'
    linarith [mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg j)]
  refine (sub_le_sub_right (ok j) _).trans ?_
  unfold score
  rw [add_sub_right_comm,← sub_div]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith) pos.le) le_rfl

#print axioms windows
#print axioms truncate_data
#print axioms trim

end Lag
