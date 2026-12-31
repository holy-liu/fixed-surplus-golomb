import Truncate
import GridRate
import VerifiedRange
import FastIntegral

/-!
# Fast integrals approximate the unrestricted value

Every integer mesh m ≥ 2 and every width at least 6 m² work.
-/
noncomputable section
namespace Lag.Quick
open Finset

theorem grid_gap {m : ℕ} (hm : 2 ≤ m) :
    value - 31/(27*(m:ℝ)^2) ≤ gridValue m := by
  have two : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have rp := radius_pos hm
  have sq := radius_sq hm
  have r : 4*(m:ℝ)/5 ≤ radius m := by nlinarith
  have u : radius m ≤ m := by nlinarith
  have v : value ≤ 31/20 := by
    have h := Checked.bounds.2
    unfold kappa at h
    linarith
  have d : 27*((m:ℝ)-radius m)*m ≤ 20 := by
    linarith [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr u)]
  apply le_trans _ (grid_lower hm)
  rw [le_div_iff₀ mp]
  field_simp
  linarith [mul_le_mul_of_nonneg_right v
    (mul_nonneg (sub_nonneg.mpr u) mp.le)]

theorem upper {m h : ℕ} (hm : 2 ≤ m) (hp : 0 < h) (z : ProfileSeries.Vec h)
    (hz : z ∈ ProfileSeries.cube _) :
    ∃ j ≤ h, ProfileSeries.score m z j ≤ value := by
  have mp : 0 < m := by omega
  let x := ProfileSeries.coord z false
  let y := scale m (ProfileSeries.coord z true)
  have cut (b : Bool) : Cut h (ProfileSeries.coord z b) := by
    intro i hi
    simp [ProfileSeries.coord,show ¬ i < h by exact not_lt.mpr hi]
  have hx : Cut h x := cut false
  have hy : Cut h y := (cut true).scale _
  have ux : UnitRow x := fun i => ProfileSeries.coord_bound hz false i
  obtain ⟨i,hi,low⟩ := exists_min_image (range (h+1)) (score m x y)
    ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),?_⟩
  rw [bridge]
  apply value_upper
  refine ⟨m,mp,h,x,y,hx,hy,ux,?_⟩
  intro j
  by_cases js : j ≤ h
  · exact low _ (mem_range.mpr (by omega))
  · exact (low h (mem_range.mpr (by omega))).trans
      (outside (by positivity) hx hy hp (by omega))

theorem lower {m h : ℕ} (hm : 2 ≤ m) (size : 6*m^2 ≤ h) :
    ∃ z ∈ ProfileSeries.cube h, ∀ j ≤ h,
      value - 31/(20*(m:ℝ)^2) ≤ ProfileSeries.score m z j := by
  have mp : 0 < m := by omega
  have mp' : 0 < (m:ℝ) := by positivity
  have near : value - 31/(20*(m:ℝ)^2) + 10/(27*(m:ℝ)^2) < gridValue m := by
    apply lt_of_lt_of_le _ (grid_gap hm)
    field_simp
    linarith
  obtain ⟨t,ht,good⟩ := exists_lt_of_lt_csSup (s := {s | admissible m s})
    ⟨0,grid_zero mp⟩ near
  obtain ⟨x,y,hx,hy,ux,s⟩ := Taper.short mp ht size
  have le (j) := (le_sub_iff_add_le.mpr good.le).trans (s j)
  have v : 1 ≤ value := by
    have f := Checked.bounds.1
    unfold kappa at f
    linarith
  have hs : 0 ≤ score m x y 0 := by
    apply le_trans _ (le 0)
    apply sub_nonneg.mpr
    apply le_trans _ v
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have bnd : ac y 0 ≤ (m:ℝ)^2 := by
    have e := (at_zero mp).mp hs
    unfold energy at e
    linarith [hx.nonneg]
  let z : ProfileSeries.Vec h := fun i => if i.1 then y i.2.val / m else x i.2.val
  have byabs (i : ℕ) : |y i/m| ≤ 1 := by
    rw [abs_div,abs_of_pos mp',div_le_iff₀ mp',one_mul]
    nlinarith [sq_abs (y i),(hy.le i).trans bnd]
  have cube : z ∈ ProfileSeries.cube h := by
    have unit (i : ProfileSeries.Idx h) : |z i| ≤ 1 := by
      unfold z
      split
      · exact byabs _
      · exact ux _
    exact ⟨fun i => (abs_le.mp (unit i)).1,fun i => (abs_le.mp (unit i)).2⟩
  have l : ProfileSeries.coord z false = x := by
    funext i
    by_cases hi : i < h
    · simp [ProfileSeries.coord,hi,z]
    · simp [ProfileSeries.coord,hi,hx i (not_lt.mp hi)]
  have r : scale m (ProfileSeries.coord z true) = y := by
    funext i
    by_cases hi : i < h
    · simp [scale, ProfileSeries.coord,hi,z]
      field_simp
    · simp [scale, ProfileSeries.coord,hi,hy i (not_lt.mp hi)]
  refine ⟨z,cube,fun j _ => ?_⟩
  rw [bridge,l,r]
  exact le j

theorem estimate {m h : ℕ} (hm : 2 ≤ m) (size : 6*m^2 ≤ h) :
    Fine.Estimate value m h := by
  have mp : 0 < m := by omega
  exact ⟨upper hm (lt_of_lt_of_le (by positivity) size),lower hm size⟩

theorem full_integral {m h : ℕ} (hm : 2 ≤ m) (size : 6*m^2 ≤ h) :
    0 ≤ 2*sSup allLevels - 2*Fine.logMean m h ∧
    2*sSup allLevels - 2*Fine.logMean m h ≤ 51/(10*(m:ℝ)^2) := by
  have mp : 0 < m := by omega
  have hp : 0 < h := lt_of_lt_of_le (by positivity) size
  rw [full_value]
  obtain ⟨l,u⟩ := Fine.mean_error (by exact_mod_cast hm : (2:ℝ) ≤ m)
    hp (estimate hm size)
  rw [show (51:ℝ)/(10*(m:ℝ)^2) = 2*(51/(20*(m:ℝ)^2)) by ring]
  constructor <;> linarith

#print axioms grid_gap
#print axioms estimate
#print axioms full_integral
end Lag.Quick
