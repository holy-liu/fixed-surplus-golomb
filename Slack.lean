import FastBounds

/-!
# Extra room at distant lags of the finite profile
-/
noncomputable section
namespace Lag.Taper
open Finset
variable {h n m : ℕ} {w x y z : Row} {t : ℝ}

theorem raw_room (h j : ℕ) (hj : j ≤ h) :
    (j:ℝ)^2*ac (parabola h) 0 ≤
      (ac (parabola h) 0-ac (parabola h) j)*(h:ℝ)^2 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hj
  rw [show h=r+j by omega]
  have e (a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) :
      b^2*poly (a+b) 0 ≤ (poly (a+b) 0-poly a b)*(a+b)^2 := by
    apply sub_nonneg.mp
    unfold poly
    ring_nf
    positivity
  have f := e r j (by positivity) (by positivity)
  rw [← Nat.cast_add,← norm_formula,← closed] at f
  linarith only [f]

theorem slack_window (hh : 0 < h) : ∃ w, Good h w ∧
    ∀ j : ℕ, min ((j:ℝ)^2/(h:ℝ)^2) 1 ≤ 1-ac w j := by
  have c : Cut h (parabola h) := trunc_cut _ _
  have p : 0 < ac (parabola h) 0 := by
    have a : 0 < poly h 0 := by unfold poly; positivity
    linarith [norm_formula h]
  let t := (Real.sqrt (ac (parabola h) 0))⁻¹
  have e : t^2*ac (parabola h) 0 = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have qp (i : ℕ) : 0 ≤ parabola h i := by
    unfold parabola trunc
    split
    · apply mul_nonneg (by positivity)
      apply sub_nonneg.mpr
      exact_mod_cast (by omega : i ≤ h)
    · exact le_rfl
  refine ⟨_,⟨c.scale t,by rw [c.scale_ac,e],?_,?_,?_,?_⟩,?_⟩
  · intro j
    rw [c.scale_ac,c.expand]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (qp _) (qp _))
  · intro j
    rw [c.scale_ac,c.scale_ac,← mul_sub]
    exact mul_nonneg (sq_nonneg _) (raw_drop h j).1
  · intro j
    rw [c.scale_ac,c.scale_ac]
    linarith only [mul_le_mul_of_nonneg_left (raw_drop h j).2.1 (sq_nonneg t),
      congrArg (fun z => 5*(2*(j:ℝ)+1)*z) e]
  · intro j
    rw [c.scale_ac,c.scale_ac]
    linarith only [mul_le_mul_of_nonneg_left (raw_drop h j).2.2 (sq_nonneg t),e]

  · intro j
    by_cases hj : j ≤ h
    · apply (min_le_left _ _).trans
      rw [div_le_iff₀ (by positivity),c.scale_ac]
      linarith only [mul_le_mul_of_nonneg_left (raw_room h j hj) (sq_nonneg t),
        congrArg (fun b => b*((j:ℝ)^2-(h:ℝ)^2)) e]
    · rw [(c.scale t).ac_zero _ (by omega),sub_zero]
      exact min_le_right _ _

theorem distant (hw : Good h w)
    (gap : ∀ j : ℕ, min ((j:ℝ)^2/(h:ℝ)^2) 1 ≤ 1-ac w j)
    (mp : 0 < m) (hx : Cut n x) (hy : Cut n y)
    (ux : UnitRow x) (ok : ∀ j, t ≤ score m x y j)
    (hz : ∀ j, energy (endRow w x) z j = energy x y j * ac w j)
    {j : ℕ} (hj : 6*m ≤ j) :
    t + ((j:ℝ)/3 * min ((j:ℝ)^2/(h:ℝ)^2) 1)/m ≤ score m (endRow w x) z j := by
  have p : 0 < (m:ℝ) := by positivity
  have b : 6*(m:ℝ) ≤ j := by exact_mod_cast hj
  have e := ok j
  have a : t+(j:ℝ)/3*min ((j:ℝ)^2/(h:ℝ)^2) 1/m =
      (t*m+(j:ℝ)/3*min ((j:ℝ)^2/(h:ℝ)^2) 1)/m := by field_simp
  rw [a]
  simp only [score,if_neg (show j ≠ 0 by omega),add_zero,hz] at e ⊢
  rw [le_div_iff₀ p] at e
  apply (div_le_div_iff_of_pos_right p).mpr
  linarith only [mul_le_mul_of_nonneg_right e (hw.nn j),save hw mp hx hy ux ok j,
    mul_le_mul_of_nonneg_left (gap j) (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (hw.cap j))]

theorem with_room {m h : ℕ} (hm : 2 ≤ m) (size : 6*m^2 ≤ h) :
    ∃ x y : Row, Cut h x ∧ Cut h y ∧ UnitRow x ∧
      energy x y 0 ≤ (m:ℝ)^2 ∧
      (∀ j, value - 31/(20*(m:ℝ)^2) ≤ score m x y j) ∧
      ∀ j : ℕ, 6*m ≤ j →
        value - 31/(20*(m:ℝ)^2) + ((j:ℝ)/3 * min ((j:ℝ)^2/(h:ℝ)^2) 1)/m ≤
        score m x y j := by
  have mp : 0 < m := by omega
  have mp' : 0 < (m:ℝ) := by positivity
  have hp : 0 < h := lt_of_lt_of_le (by positivity) size
  have near : value - 31/(20*(m:ℝ)^2) + 10/(27*(m:ℝ)^2) < gridValue m := by
    apply lt_of_lt_of_le _ (Quick.grid_gap hm)
    field_simp
    linarith
  obtain ⟨t,ht,good⟩ := exists_lt_of_lt_csSup (s := {s | admissible m s})
    ⟨0,grid_zero mp⟩ near
  obtain ⟨n,x,y,hx,hy,ux,ok⟩ := ht
  obtain ⟨w,hw,gap⟩ := slack_window hp
  obtain ⟨z,hz,s⟩ := scaled hw.cut hw.unit hx hy
  have a : 40*(m:ℝ)^2/(3*(h:ℝ)^2) ≤ 10/(27*(m:ℝ)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have b : 6*(m:ℝ)^2 ≤ h := by exact_mod_cast size
    linarith only [pow_le_pow_left₀ (by positivity) b 2]
  have l : value - 31/(20*(m:ℝ)^2) ≤ t := by
    linarith [show (0:ℝ) ≤ 10/(27*(m:ℝ)^2) by positivity]
  refine ⟨_,z,end_cut hw.cut x,hz,?_,?_,?_,?_⟩
  · intro i
    rw [endRow,abs_mul,abs_of_nonneg (hw.nn _)]
    exact mul_le_one₀ (ux i) (hw.nn _) (hw.cap _)
  · have v : 1 ≤ value := by
      have e := Checked.bounds.1
      unfold kappa at e
      linarith
    have p : 31/(20*(m:ℝ)^2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
    have tp : 0 ≤ t := (sub_nonneg.mpr (p.trans v)).trans l
    rw [s,hw.unit,mul_one]
    exact ((at_zero mp).mp (ok 0)).trans (sub_le_self _ (mul_nonneg tp mp'.le))
  · intro j
    exact le_trans (by linarith only [a,good]) (new_level hw hp mp hx hy ux ok s j)
  · intro j hj
    exact (add_le_add l le_rfl).trans (distant hw gap mp hx hy ux ok s hj)

#print axioms raw_room
#print axioms slack_window
#print axioms distant
#print axioms with_room
end Lag.Taper
