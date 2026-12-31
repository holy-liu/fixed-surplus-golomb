import CellSum
import FullMesh

/-!
# The best value at a fixed rate

The quadratic loss bound compares the unrestricted supremum with
the supremum at each integer rate m ≥ 2. Lengths are unrestricted.
-/

noncomputable section
namespace Lag

def gridValue (m : ℕ) : ℝ := sSup {t | admissible m t}
def radius (m : ℕ) : ℝ := Real.sqrt ((m:ℝ)^2-4/3)

variable {m : ℕ} {t : ℝ}

theorem grid_zero (hm : 0 < m) : admissible m 0 :=
  ⟨0,_,_,Cut.zeros _,Cut.zeros _,fun i => by simp,zeros _ (by positivity)⟩

theorem grid_le (hm : 0 < m) : gridValue m ≤ value :=
  csSup_le_csSup bound ⟨0,grid_zero hm⟩ (fun _ ht => ⟨m,hm,ht⟩)

theorem grid_test (hm : 0 < m) (ht : admissible m t) : t ≤ gridValue m := by
  exact le_csSup (s := {s | admissible m s}) ⟨value,fun _ hs => value_upper ⟨m,hm,hs⟩⟩ ht

theorem grid_nonneg (hm : 0 < m) : 0 ≤ gridValue m := grid_test hm (grid_zero hm)

theorem radius_sq (hm : 2 ≤ m) : (radius m)^2 = (m:ℝ)^2-4/3 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact Real.sq_sqrt (by nlinarith)

theorem radius_pos (hm : 2 ≤ m) : 0 < radius m := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply Real.sqrt_pos.mpr
  nlinarith

theorem grid_transfer (hm : 2 ≤ m) (ht : t ∈ feasibleLevels) :
    t*radius m ≤ gridValue m*m := by
  have mp : 0 < m := by omega
  have mpos : 0 < (m:ℝ) := by positivity
  have rp := radius_pos hm
  have gv := grid_nonneg mp
  by_contra! neg
  have tp : 0 < t := pos_of_mul_pos_left ((mul_nonneg gv mpos.le).trans_lt neg) rp.le
  obtain ⟨p,hp,s⟩ := ht
  have pp : 0 < (p:ℝ) := by positivity
  have diff : 0 < t*radius m-gridValue m*m := by linarith
  obtain ⟨q,eq⟩ := exists_nat_gt (t*p/(t*radius m-gridValue m*m))
  rw [div_lt_iff₀ diff] at eq
  have qp : 0 < (q:ℝ) := pos_of_mul_pos_left ((mul_pos tp pp).trans eq) diff.le
  have hq : 0 < q := by exact_mod_cast qp
  let k : ℕ := ⌊radius m*q/p⌋₊
  have f : (k:ℝ)*p ≤ radius m*q :=
    (le_div_iff₀ pp).mp (Nat.floor_le (by positivity))
  have g : radius m*q < ((k:ℝ)+1)*p :=
    (div_lt_iff₀ pp).mp (Nat.lt_floor_add_one _)
  have h : gridValue m*m*q < t*(k*p:ℝ) := by
    linarith [mul_lt_mul_of_pos_left g tp]
  have kp : 0 < (k:ℝ)*p := pos_of_mul_pos_right
    ((show 0 ≤ gridValue m*m*q by positivity).trans_lt h) tp.le
  have hk : 0 < k := by exact_mod_cast (pos_of_mul_pos_left kp pp.le)
  have size : ((↑(p*k:ℕ)):ℝ)^2 ≤ ((m:ℝ)^2-4/3)*q^2 := by
    rw [Nat.cast_mul,mul_comm (p:ℝ),← radius_sq hm,← mul_pow]
    exact pow_le_pow_left₀ kp.le f 2
  have result := grid_test mp (exact_coarse (Nat.mul_pos hp hk) mp hq size (refine_mesh hp hk s))
  rw [div_le_iff₀ (mul_pos mpos qp),Nat.cast_mul] at result
  linarith

theorem grid_lower (hm : 2 ≤ m) : value*radius m/m ≤ gridValue m := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_iff₀ mp,← le_div_iff₀ (radius_pos hm)]
  apply csSup_le ⟨0,zero_level⟩
  exact fun _ ht => (le_div_iff₀ (radius_pos hm)).mpr (grid_transfer hm ht)

theorem grid_sqrt (hm : 2 ≤ m) :
    value*Real.sqrt (1-4/(3*(m:ℝ)^2)) ≤ gridValue m := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have eq : 1-4/(3*(m:ℝ)^2) = (radius m/m)^2 := by
    rw [div_pow,radius_sq hm]
    field_simp
  rw [eq,Real.sqrt_sq (div_nonneg (radius_pos hm).le mp.le),← mul_div_assoc]
  exact grid_lower hm

#print axioms grid_le
#print axioms grid_transfer
#print axioms grid_sqrt
end Lag
