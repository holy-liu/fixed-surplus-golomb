import Parabola
import Projection
import Prefix

/-!
# A quadratic-support reduction at fixed mesh

At mesh m and width h the loss in level is at most 40 m²/(3 h²).
The choice h ≥ 6 m² makes this at most 10/(27 m²).
-/
noncomputable section
namespace Lag.Taper
open Finset
variable {h m n : ℕ} {w x y z : Row} {t : ℝ}

theorem abel (w x : Row) (j : ℕ) :
    2*pre (endRow w x) j - ac w j * (2*pre x j) =
      ∑ k ∈ range j, (ac w k - ac w (k+1)) * (2*pre x k) := by
  induction j with
  | zero => simp [pre]
  | succ j ih =>
    have s (v : Row) : pre v (j+1) = pre v j + v j := sum_range_succ _ _
    rw [sum_range_succ,← ih,s,s,endRow]
    ring

theorem mass_drop (hw : Good h w) (j : ℕ) :
    ∑ k ∈ range j, (ac w k - ac w (k+1)) = 1-ac w j := by
  induction j with
  | zero => simp [hw.unit]
  | succ j ih => rw [sum_range_succ,ih]; ring

theorem save (hw : Good h w) (mp : 0 < m) (hx : Cut n x) (hy : Cut n y)
    (ux : UnitRow x) (ok : ∀ j, t ≤ score m x y j) (j : ℕ) :
    (1-ac w j)*(t*m - 2*m - (j:ℝ)/3) ≤
      2*pre (endRow w x) j - ac w j * (2*pre x j) := by
  rw [abel]
  have s := sum_le_sum (s := range j) fun k _ =>
    mul_le_mul_of_nonneg_left (low_prefix mp hx hy ux ok k) (hw.dec k)
  have e (k : ℕ) : (ac w k - ac w (k+1))*(t*m-2*m-(k:ℝ)/2) =
      (ac w k - ac w (k+1))*(t*m-2*m) - ((ac w k - ac w (k+1))*k)/2 := by ring
  simp only [e,sum_sub_distrib,← sum_div,← sum_mul,mass_drop hw] at s
  linarith [hw.first j]

theorem deficit (hw : Good h w) (hp : 0 < h) (m j : ℕ) :
    (1-ac w j)*(2*(m:ℝ)-2*(j:ℝ)/3) ≤ 40*(m:ℝ)^2/(3*(h:ℝ)^2)*m := by
  by_cases p : 0 ≤ 2*(m:ℝ)-2*(j:ℝ)/3
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (hw.loss j) p,
      mul_nonneg (sq_nonneg ((j:ℝ)-2*m)) (show 0 ≤ (j:ℝ)+m by positivity)]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw.cap j))
      (le_of_not_ge p)) (by positivity)

theorem new_level (hw : Good h w) (hp : 0 < h) (mp : 0 < m)
    (hx : Cut n x) (hy : Cut n y) (ux : UnitRow x) (ok : ∀ j, t ≤ score m x y j)
    (hz : ∀ j, energy (endRow w x) z j = energy x y j * ac w j) (j : ℕ) :
    t - 40*(m:ℝ)^2/(3*(h:ℝ)^2) ≤ score m (endRow w x) z j := by
  have p : 0 < (m:ℝ) := by positivity
  by_cases hj : j = 0
  · subst j
    apply (sub_le_self t (by positivity)).trans
    apply (at_zero mp).mpr
    rw [hz,hw.unit,mul_one]
    exact (at_zero mp).mp (ok 0)
  have a := ok j
  simp only [score,if_neg hj,add_zero,le_div_iff₀ p,hz] at a ⊢
  linarith only [mul_le_mul_of_nonneg_right a (hw.nn j), save hw mp hx hy ux ok j,
    deficit hw hp m j]

theorem compact (hp : 0 < h) (mp : 0 < m) (ht : admissible m t) :
    ∃ x y : Row, Cut h x ∧ Cut h y ∧ UnitRow x ∧
      ∀ j, t - 40*(m:ℝ)^2/(3*(h:ℝ)^2) ≤ score m x y j := by
  obtain ⟨n,x,y,hx,hy,ux,ok⟩ := ht
  obtain ⟨w,hw⟩ := window hp
  obtain ⟨z,hz,s⟩ := scaled hw.cut hw.unit hx hy
  refine ⟨_,z,end_cut hw.cut x,hz,?_,new_level hw hp mp hx hy ux ok s⟩
  intro i
  rw [endRow,abs_mul,abs_of_nonneg (hw.nn _)]
  exact mul_le_one₀ (ux i) (hw.nn _) (hw.cap _)

theorem short (mp : 0 < m) (ht : admissible m t) (size : 6*m^2 ≤ h) :
    ∃ x y : Row, Cut h x ∧ Cut h y ∧ UnitRow x ∧
      ∀ j, t - 10/(27*(m:ℝ)^2) ≤ score m x y j := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) size
  obtain ⟨x,y,hx,hy,ux,s⟩ := compact hp mp ht
  refine ⟨x,y,hx,hy,ux,fun j => le_trans (sub_le_sub_left ?_ t) (s j)⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : 6*(m:ℝ)^2 ≤ h := by exact_mod_cast size
  linarith only [pow_le_pow_left₀ (by positivity) a 2]

#print axioms save
#print axioms compact
#print axioms short
end Lag.Taper
