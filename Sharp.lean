import Coarsen
import Windows
import Series

/-!
# The sharp profile value and its log-integral series

The optimization object in this module is a supremum over arbitrary
finite lengths, with no prescribed bound on the auxiliary row. The
finite profile inequalities and the series follow without hypotheses.
The separate link to extremal integer rulers uses the companion paper.
-/
noncomputable section
namespace Lag
open Finset

def feasibleLevels := {t : ℝ | ∃ m : ℕ, 0 < m ∧ admissible m t}
def value := sSup feasibleLevels
def kappa := 2*value

theorem zeros (m : ℝ) (hm : 0 < m) (j : ℕ) :
    0 ≤ score m (fun _ => 0) (fun _ => 0) j := by
  have e : ac (fun _ => 0) j = 0 := by rw [(Cut.zeros 0).expand]; simp
  simp [score,pre,energy,e]
  split <;> positivity

theorem zero_level : 0 ∈ feasibleLevels := by
  refine ⟨1,by decide,0,_,_,Cut.zeros 0,Cut.zeros 0,fun i => by simp,?_⟩
  exact zeros _ (by norm_num)

theorem transfer {t : ℝ} (h : t ∈ feasibleLevels) {m : ℕ} (hm : 0 < m) :
    admissible m (t-3/m) := by
  obtain ⟨p,hp,hs⟩ := h
  apply coarse hm hp
  rw [Nat.mul_comm]
  exact refine_mesh hp hm hs

theorem bound : BddAbove feasibleLevels := by
  refine ⟨4,fun t ht => ?_⟩
  obtain ⟨n,x,y,hx,hy,_,s⟩ := transfer ht (m := 1) (by decide)
  have h := (at_zero (m := 1) (by decide)).mp (s 0)
  unfold energy at h
  norm_num at h
  linarith [hx.nonneg,hy.nonneg]

theorem value_nonneg : 0 ≤ value := le_csSup bound zero_level
theorem value_upper {t : ℝ} (h : t ∈ feasibleLevels) : t ≤ value := le_csSup bound h

theorem outside {x y : Row} {n j : ℕ} {m : ℝ} (mp : 0 < m)
    (hx : Cut n x) (hy : Cut n y) (hn : 0 < n) (hj : n ≤ j) :
    score m x y n ≤ score m x y j := by
  have pr : pre x j = pre x n := by
    symm
    exact sum_subset (range_mono hj) (fun i _ hi => hx i (not_lt.mp (mt mem_range.mpr hi)))
  simp only [score,energy,pr,hx.ac_zero j hj,hy.ac_zero j hj,hx.ac_zero n le_rfl,
    hy.ac_zero n le_rfl,if_neg (show j ≠ 0 by omega),if_neg hn.ne']
  gcongr

open ProfileSeries in
theorem bridge {h : ℕ} (z : Vec h) (m : ℝ) (j : ℕ) :
    ProfileSeries.score m z j =
      Lag.score m (ProfileSeries.coord z false) (scale m (ProfileSeries.coord z true)) j := by
  have cut (b : Bool) : Cut h (ProfileSeries.coord z b) := by
    intro i hi
    simp [coord,not_lt.mpr hi]
  unfold ProfileSeries.score Lag.score energy
  rw [(cut true).scale_ac, (cut true).expand, (cut false).expand]
  unfold corr pref pre
  ring

theorem first_bound (m : ℕ) (hm : 2 ≤ m) (z : ProfileSeries.Vec (ProfileSeries.width m))
    (hz : z ∈ ProfileSeries.cube _) :
    ∃ j ≤ ProfileSeries.width m, ProfileSeries.score m z j ≤ value := by
  let h := ProfileSeries.width m
  have mp : 0 < m := by omega
  have hp : 0 < h := by unfold h ProfileSeries.width; positivity
  let x := ProfileSeries.coord z false
  let y := scale m (ProfileSeries.coord z true)
  have cut (b : Bool) : Cut h (ProfileSeries.coord z b) := by
    intro i hi
    simp [ProfileSeries.coord,show ¬ i < ProfileSeries.width m by exact not_lt.mpr hi]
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

theorem second_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ z ∈ ProfileSeries.cube (ProfileSeries.width m), ∀ j ≤ ProfileSeries.width m,
      value - 6/m ≤ ProfileSeries.score m z j := by
  let h := ProfileSeries.width m
  have mp : 0 < m := by omega
  have mp' : 0 < (m:ℝ) := by positivity
  obtain ⟨t,ht,near⟩ := exists_lt_of_lt_csSup (s := feasibleLevels) ⟨0,zero_level⟩
      (show value - 1/(m:ℝ) < value by linarith [show 0 < 1/(m:ℝ) by positivity])
  have prepare : ∃ x y : Row, Cut h x ∧ Cut h y ∧ UnitRow x ∧
      0 ≤ score m x y 0 ∧ ∀ j, value - 6/m ≤ score m x y j := by
    by_cases hb : value - 6/m ≤ 0
    · exact ⟨_,_,Cut.zeros h,Cut.zeros h,fun _ => by simp, zeros _ mp' 0,
        fun j => hb.trans (zeros _ mp' j)⟩
    have r : value - 6/m ≤ t-3/m-2/m := by
      have : (6:ℝ)/m = 1/m+3/m+2/m := by ring
      linarith
    obtain ⟨x,y,hx,hy,ux,le⟩ := trim hm (transfer ht mp)
      (by linarith [show (0:ℝ) < 2/m by positivity]) (h := h) rfl
    exact ⟨x,y,hx,hy,ux,by linarith [le 0], fun j => r.trans (le j)⟩
  obtain ⟨x,y,hx,hy,ux,hs,le⟩ := prepare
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

theorem profile_bounds : ProfileSeries.ProfileBounds value :=
  fun m hm => ⟨first_bound m hm,second_bound m hm⟩

theorem integral_series :
    Summable (fun n => |ProfileSeries.term n|) ∧
    kappa = ProfileSeries.approx 0 + ∑' n, ProfileSeries.term n :=
  ProfileSeries.series profile_bounds

theorem integral_tail (n : ℕ) :
    0 ≤ kappa - ProfileSeries.approx n ∧
    kappa - ProfileSeries.approx n ≤ 14/(2:ℝ)^(n+1) :=
  ProfileSeries.truncation profile_bounds n

#print axioms transfer
#print axioms profile_bounds
#print axioms integral_series
#print axioms integral_tail

end Lag
