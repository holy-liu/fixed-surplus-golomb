import GridRate
import Period
import Truncate

/-!
# A circular problem that bounds the unrestricted supremum

Only the auxiliary row wraps. The end has ordinary correlations.
Enough lags are checked to make every subsequent constraint automatic.
-/
noncomputable section
namespace Lag.Circle
open Finset

def test (m q : ℕ) (x y : Row) (j : ℕ) :=
  ((j:ℝ) + 2*pre x j - (2*ac x j + circ q y j)) / m +
    if j = 0 then (m:ℝ) else 0

def trials (m h q : ℕ) :=
  {t : ℝ | ∃ x y : Row, Cut h x ∧ Cut q y ∧ UnitRow x ∧ ∀ j < h, t ≤ test m q x y j}

def cyclic (m h q : ℕ) := sSup (trials m h q)

variable {m h q n : ℕ} {t : ℝ} {x y : Row}

theorem triv (mp : 0 < m) (h q : ℕ) : 0 ∈ trials m h q := by
  refine ⟨_,_,Cut.zeros h,Cut.zeros q,fun _ => by simp,fun j _ => ?_⟩
  have e : ac (fun _ => 0) j = 0 := by rw [(Cut.zeros 0).expand]; simp
  simp only [test,pre,circ,e,sum_const_zero,mul_zero,add_zero,sub_zero]
  split <;> positivity

theorem long (mp : 0 < m) (hx : Cut h x) (hy : Cut n y)
    (s : t ≤ score m x y 0) (hp : 2*m^2 ≤ h) {j : ℕ} (hj : h ≤ j) :
    t ≤ score m x y j := by
  have p : 0 < (m:ℝ) := by positivity
  have a : 2*(m:ℝ)^2 ≤ (j:ℝ) := by exact_mod_cast hp.trans hj
  have r := (at_zero mp).mp s
  have e := (abs_le.mp (hy.diff j)).2
  unfold energy at r
  unfold score energy
  rw [hx.ac_zero j hj]
  refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
  rw [le_div_iff₀ p]
  linarith [pre_large hx j]

theorem dominates (mp : 0 < m) (hp : 2*m^2 ≤ h) (hq : h ≤ q)
    (ht : t ∈ trials m h q) : t ≤ gridValue m := by
  obtain ⟨x,y,hx,hy,ux,g⟩ := ht
  have p : 0 < (m:ℝ) := by positivity
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hp
  by_contra! small
  let eps := (t-gridValue m)*m/2
  have pe : 0 < eps := by unfold eps; exact half_pos (mul_pos (sub_pos.mpr small) p)
  obtain ⟨i,_,mi⟩ := exists_max_image (range h) (fun j => ac y j - circ q y j)
    ⟨0,mem_range.mpr hh⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((ac y i - circ q y i)/eps)
  rw [div_lt_iff₀ pe] at hk
  obtain ⟨z,hz,_,st⟩ := scale_copies hy k
  have v (j) (hj : j < h) :
      (gridValue m+t)/2 ≤ score m x z j := by
    have d : (ac y j - circ q y j)/((k:ℝ)+1) ≤ eps := by
      rw [div_le_iff₀ (by positivity)]
      exact (mi j (mem_range.mpr hj)).trans (by linarith)
    have a := g j hj
    unfold test at a
    unfold score energy
    rw [st j (by omega),← sub_le_iff_le_add,le_div_iff₀ p]
    rw [← sub_le_iff_le_add,le_div_iff₀ p] at a
    unfold eps at d
    linarith
  have res : admissible m ((gridValue m+t)/2) := by
    refine ⟨max h ((k+1)*q),x,z,hx.mono (le_max_left _ _),
      hz.mono (le_max_right _ _),ux,fun j => ?_⟩
    by_cases hj : j < h
    · exact v j hj
    · exact long mp hx hz (v 0 hh) hp (le_of_not_gt hj)
  linarith [grid_test mp res]

theorem below (mp : 0 < m) (hp : 2*m^2 ≤ h) (hq : h ≤ q) :
    cyclic m h q ≤ gridValue m :=
  csSup_le ⟨0,triv mp _ _⟩ fun _ ht => dominates mp hp hq ht

theorem above (mp : 0 < m) (hp : 2*m^2 ≤ h) (hq : 2*h ≤ q+1) :
    gridValue m ≤ cyclic m h q + 40*(m:ℝ)^2/(3*(h:ℝ)^2) := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hp
  have hq' : h ≤ q := by omega
  have bd : BddAbove (trials m h q) :=
    ⟨gridValue m,fun _ ht => dominates mp hp hq' ht⟩
  refine csSup_le (s := {s | admissible m s}) ⟨0,grid_zero mp⟩ fun t ht => ?_
  apply sub_le_iff_le_add.mp
  apply le_csSup bd
  obtain ⟨x,y,hx,hy,ux,s⟩ := Taper.compact hh mp ht
  refine ⟨x,y,hx,hy.mono hq',ux,fun j hj => ?_⟩
  rw [test,pad hy hq hj]
  exact s j

theorem sandwich (hm : 2 ≤ m) (hp : 2*m^2 ≤ h) (hq : 2*h ≤ q+1) :
    cyclic m h q ≤ sSup allLevels ∧
    sSup allLevels * Real.sqrt (1-4/(3*(m:ℝ)^2)) ≤
      cyclic m h q + 40*(m:ℝ)^2/(3*(h:ℝ)^2) := by
  have mp : 0 < m := by omega
  rw [full_value]
  exact ⟨(below mp hp (by omega)).trans (grid_le mp),
    (grid_sqrt hm).trans (above mp hp hq)⟩

#print axioms long
#print axioms dominates
#print axioms sandwich
end Lag.Circle
