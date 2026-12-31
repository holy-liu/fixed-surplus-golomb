import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
namespace ProfileSeries
open MeasureTheory Finset Filter Topology Real

/-!
The integral approximation in Section 3 of Dual.pdf. The only input
about the optimization problem in the final theorem is ProfileBounds,
the finite profile estimate of Section 2 after scalar factorization.
-/

abbrev Idx (h : ℕ) := Bool × Fin h
abbrev Vec (h : ℕ) := Idx h → ℝ
def cube (h : ℕ) : Set (Vec h) := Set.Icc (fun _ => -1) (fun _ => 1)
variable {h : ℕ} {m : ℝ}

def coord (z : Vec h) (b : Bool) (i : ℕ) : ℝ :=
  if hi : i < h then z (b, ⟨i, hi⟩) else 0

def corr (z : Vec h) (b : Bool) (j : ℕ) : ℝ :=
  ∑ i ∈ range h, coord z b i * coord z b (i+j)

def pref (z : Vec h) (j : ℕ) := ∑ i ∈ range j, coord z false i

def score (m : ℝ) (z : Vec h) (j : ℕ) : ℝ :=
  ((j:ℝ) + 2 * pref z j - 2 * corr z false j - m^2 * corr z true j) / m +
    if j = 0 then m else 0

def radius (m : ℝ) (h : ℕ) := 1 / (8*m^2*h)
def temp (m : ℝ) (h : ℕ) :=
  2*m*(log ((h:ℝ)+1) + (2*(h:ℝ))*log (2/radius m h))

def density (m t : ℝ) (z : Vec h) : ℝ :=
  (∑ j ∈ range (h+1), exp (-t * score m z j))⁻¹

def Z (m : ℝ) (h : ℕ) : ℝ :=
  log ((∫ z in cube h, density m (temp m h) z) / 2^(2*h)) / temp m h

theorem coord_bound {z : Vec h} (hz : z ∈ cube h) (b : Bool) (i : ℕ) :
    |coord z b i| ≤ 1 := by
  unfold coord
  split
  · exact abs_le.mpr ⟨hz.1 _, hz.2 _⟩
  · norm_num

theorem perturb {z w : Vec h} {r : ℝ} (hz : z ∈ cube h) (hw : w ∈ cube h)
    (hr : 0 ≤ r) (close : ∀ i, |z i - w i| ≤ r) (hm : 2 ≤ m)
    {j : ℕ} (hj : j ≤ h) :
    |score m z j - score m w j| ≤ 4*m*h*r := by
  have dc (b : Bool) (i : ℕ) : |coord z b i - coord w b i| ≤ r := by
    unfold coord
    split
    · exact close _
    · simpa using hr
  have dp : |pref z j - pref w j| ≤ h*r := by
    unfold pref
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range j, r := sum_le_sum fun i _ => dc _ i
      _ = (j:ℝ)*r := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr
  have dr (b : Bool) : |corr z b j - corr w b j| ≤ 2*h*r := by
    unfold corr
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range h, 2*r := by
        apply sum_le_sum
        intro i _
        rw [show coord z b i * coord z b (i+j) - coord w b i * coord w b (i+j) =
          coord z b i * (coord z b (i+j) - coord w b (i+j)) +
            (coord z b i - coord w b i) * coord w b (i+j) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, two_mul]
        exact add_le_add
          ((mul_le_mul (coord_bound hz _ _) (dc _ _) (abs_nonneg _) zero_le_one).trans
            (one_mul r).le)
          ((mul_le_mul (dc _ _) (coord_bound hw _ _) (abs_nonneg _) hr).trans
            (mul_one r).le)
      _ = _ := by simp; ring
  have pos : 0 < m := by linarith
  have dm := mul_le_mul_of_nonneg_left (abs_le.mp (dr true)).1 (sq_nonneg m)
  have em := mul_le_mul_of_nonneg_left (abs_le.mp (dr true)).2 (sq_nonneg m)
  have high := mul_le_mul_of_nonneg_right (show 6 ≤ 2*m^2 by nlinarith)
    (show 0 ≤ (h:ℝ)*r by positivity)
  unfold score
  rw [add_sub_add_right_eq_sub, ← sub_div, abs_div, abs_of_pos pos,
    div_le_iff₀ pos, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp dp
  obtain ⟨d,e⟩ := abs_le.mp (dr false)
  constructor <;> linarith

theorem positive_sum (m t : ℝ) (z : Vec h) :
    0 < ∑ j ∈ range (h+1), exp (-t * score m z j) :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,mem_range.mpr (by omega)⟩

theorem continuous_density (m t : ℝ) : Continuous (density (h := h) m t) := by
  have hc (b : Bool) (i : ℕ) : Continuous (fun z : Vec h => coord z b i) := by
    unfold coord
    split
    · exact continuous_apply _
    · exact continuous_const
  have hs (j : ℕ) : Continuous (fun z : Vec h => score m z j) := by
    unfold score pref corr
    fun_prop
  exact Continuous.inv₀ (by fun_prop) (fun z => (positive_sum m t z).ne')

theorem boxVol {a b : Vec h} {r : ℝ} (hr : 0 ≤ r) (side : ∀ i, b i - a i = r) :
    volume.real (Set.Icc a b) = r^(2*h) := by
  have ab : a ≤ b := fun i => sub_nonneg.mp ((side i).symm ▸ hr : 0 ≤ b i - a i)
  rw [Measure.real, Real.volume_Icc_pi_toReal ab]
  simp [side, Idx]

theorem small_box {z : Vec h} (hz : z ∈ cube h) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ a b : Vec h, Set.Icc a b ⊆ cube h ∧ volume.real (Set.Icc a b) = r^(2*h) ∧
      ∀ w ∈ Set.Icc a b, ∀ i, |z i - w i| ≤ r := by
  let a : Vec h := fun i => min (z i) (1-r)
  let b : Vec h := fun i => a i + r
  have lo (i) : -1 ≤ z i := hz.1 i
  have hi (i) : z i ≤ 1 := hz.2 i
  refine ⟨a,b,Set.Icc_subset_Icc ?_ ?_, boxVol hr (fun i => by unfold b; ring), ?_⟩
  · intro i
    exact le_min (lo i) (by change (-1:ℝ) ≤ 1-r; linarith)
  · intro i
    exact (le_sub_iff_add_le.mp (min_le_right (z i) (1-r)))
  · intro w hw i
    have l : a i ≤ w i := hw.1 i
    have u : w i ≤ a i + r := hw.2 i
    unfold a at l u
    rw [abs_le]
    rcases min_choice (z i) (1-r) with he|he <;> rw [he] at l u <;>
      constructor <;> linarith [hi i, min_le_left (z i) (1-r)]

/-- Hypotheses from the finite profile argument. They neither involve
    integrals nor require choosing a maximizing profile. -/
def Bounds (c m : ℝ) (h : ℕ) : Prop :=
  (∀ z ∈ cube h, ∃ j ≤ h, score m z j ≤ c) ∧
    ∃ z ∈ cube h, ∀ j ≤ h, c - 6/m ≤ score m z j

theorem integral_bounds {c t r : ℝ} (hm : 2 ≤ m) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 < t) (shift : 4*m*h*r ≤ 1/(2*m)) (B : Bounds c m h) :
    r^(2*h) * (((h:ℝ)+1)*exp (-t*(c-6/m-1/(2*m))))⁻¹ ≤
      (∫ z in cube h, density m t z) ∧
    (∫ z in cube h, density m t z) ≤ 2^(2*h)*exp (t*c) := by
  have int : IntegrableOn (density m t) (cube h) volume :=
    (continuous_density m t).integrableOn_Icc
  constructor
  · obtain ⟨z,hz,good⟩ := B.2
    obtain ⟨a,b,sub,vol,close⟩ := small_box hz hr.le hr'
    have point (w : Vec h) (hw : w ∈ Set.Icc a b) :
        (((h:ℝ)+1)*exp (-t*(c-6/m-1/(2*m))))⁻¹ ≤ density m t w := by
      unfold density
      apply (inv_le_inv₀ (by positivity) (positive_sum m t w)).mpr
      calc
        _ ≤ ∑ _j ∈ range (h+1), exp (-t*(c-6/m-1/(2*m))) := by
          apply sum_le_sum
          intro j hj
          have jh := Nat.le_of_lt_succ (mem_range.mp hj)
          have near := (abs_le.mp ((perturb hz (sub hw) hr.le (close w hw) hm jh).trans shift)).2
          exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [good j jh]) (by linarith))
        _ = _ := by simp
    rw [← vol, ← smul_eq_mul]
    refine (setIntegral_ge_of_const_le measurableSet_Icc
      (isCompact_Icc.measure_lt_top.ne) point (int.mono_set sub)).trans ?_
    exact setIntegral_mono_set int
      (Filter.Eventually.of_forall (fun w => (inv_pos.mpr (positive_sum m t w)).le))
      (Filter.Eventually.of_forall (fun _ hw => sub hw))
  · have point (z : Vec h) (hz : z ∈ cube h) : density m t z ≤ exp (t*c) := by
      obtain ⟨j,jh,hj⟩ := B.1 z hz
      have low : exp (-(t*c)) ≤ ∑ i ∈ range (h+1), exp (-t * score m z i) := by
        refine le_trans ?_ (single_le_sum
          (f := fun i => exp (-t * score m z i)) (fun _ _ => (exp_pos _).le)
          (mem_range.mpr (Nat.lt_succ_of_le jh)))
        rw [← neg_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hj (by linarith))
      have inv := (inv_le_inv₀ (positive_sum m t z) (exp_pos _)).mpr low
      rw [exp_neg, inv_inv] at inv
      exact inv
    have hc : Continuous (fun _ : Vec h => exp (t*c)) := continuous_const
    have up := setIntegral_mono_on int hc.integrableOn_Icc measurableSet_Icc point
    have vol : volume.real (cube h) = 2^(2*h) := boxVol (by norm_num) (by intro; norm_num)
    rw [setIntegral_const, smul_eq_mul, vol] at up
    exact up

theorem lower_identity {c t r : ℝ} (hm : 2 ≤ m) (hr : 0 < r)
    (ht : t = 2*m*(log ((h:ℝ)+1) + (2*(h:ℝ))*log (2/r))) :
    r^(2*h) * (((h:ℝ)+1)*exp (-t*(c-6/m-1/(2*m))))⁻¹ =
      2^(2*h)*exp ((c-7/m)*t) := by
  have pos : 0 < m := by linarith
  have e : (c-7/m)*t =
      - (2*(h:ℝ))*log (2/r) - (log ((h:ℝ)+1) + (-t*(c-6/m-1/(2*m)))) := by
    rw [ht]
    field_simp
    ring
  rw [e, exp_sub, neg_mul (2*(h:ℝ)) (log (2/r)), exp_neg, exp_add,
    exp_log (by positivity : 0 < (h:ℝ)+1)]
  rw [show 2*(h:ℝ) = ((2*h:ℕ):ℝ) by simp, exp_nat_mul,
    exp_log (by positivity : 0 < 2/r), div_pow]
  field_simp

theorem integral_error {c : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (B : Bounds c m h) :
    c-7/m ≤ Z m h ∧ Z m h ≤ c := by
  have pos : 0 < m := by linarith
  have hp : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < radius m h := by unfold radius; positivity
  have hr' : radius m h ≤ 1 := by
    unfold radius
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg m)]
  have ht : 0 < temp m h := by
    have lp := Real.log_pos (show 1 < (h:ℝ)+1 by linarith)
    have lq := Real.log_pos (show 1 < 2/radius m h by rw [lt_div_iff₀ hr]; linarith)
    unfold temp
    positivity
  have shift : 4*m*h*radius m h ≤ 1/(2*m) := by
    apply le_of_eq
    unfold radius
    field_simp
    ring
  obtain ⟨lo,hi⟩ := integral_bounds hm hr hr' ht shift B
  rw [lower_identity hm hr (show temp m h = _ from rfl)] at lo
  have pp : 0 < (2:ℝ)^(2*h) := by positivity
  have mid : 0 < (∫ z in cube h, density m (temp m h) z) / 2^(2*h) :=
    div_pos ((mul_pos pp (exp_pos _)).trans_le lo) pp
  unfold Z
  constructor
  · rw [le_div_iff₀ ht, le_log_iff_exp_le mid, le_div_iff₀ pp, mul_comm]
    exact lo
  · rw [div_le_iff₀ ht, log_le_iff_le_exp mid, div_le_iff₀ pp,
      mul_comm c, mul_comm (exp _)]
    exact hi

def width (m : ℕ) := 96*m^4
def ProfileBounds (c : ℝ) := ∀ m : ℕ, 2 ≤ m → Bounds c m (width m)
def approx (n : ℕ) := 2 * Z ((2:ℝ)^(n+1)) (width (2^(n+1)))
def term (n : ℕ) := approx (n+1) - approx n

theorem truncation {c : ℝ} (B : ProfileBounds c) (n : ℕ) :
    0 ≤ 2*c - approx n ∧ 2*c - approx n ≤ 14 / (2:ℝ)^(n+1) := by
  have hm : 2 ≤ (2:ℕ)^(n+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  have pos : 0 < width (2^(n+1)) := by unfold width; positivity
  obtain ⟨l,u⟩ := integral_error (by exact_mod_cast hm : (2:ℝ) ≤ ↑((2:ℕ)^(n+1))) pos
    (B _ hm)
  push_cast at l u
  unfold approx
  constructor
  · linarith
  · rw [show (14:ℝ) / 2^(n+1) = 2*(7/2^(n+1)) by ring]
    linarith

theorem series {c : ℝ} (B : ProfileBounds c) :
    Summable (fun n => |term n|) ∧ 2*c = approx 0 + ∑' n, term n := by
  have err (n : ℕ) : 0 ≤ 2*c - approx n ∧ 2*c - approx n ≤ 7*(1/2:ℝ)^n := by
    obtain ⟨l,u⟩ := truncation B n
    refine ⟨l, u.trans_eq ?_⟩
    rw [pow_succ, div_pow, one_pow]
    ring
  have next (n : ℕ) : 2*c - approx (n+1) ≤ 7*(1/2:ℝ)^n := by
    apply (err (n+1)).2.trans
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_left 7
  have s : Summable term := by
    refine Summable.of_norm_bounded geo fun n => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold term
    constructor <;> linarith [(err n).1,(err n).2,(err (n+1)).1,next n]
  have van : Tendsto (fun n => 7*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul 7
  have diff : Tendsto (fun n => 2*c - approx n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds van
      (fun n => (err n).1) (fun n => (err n).2)
  have conv : Tendsto approx atTop (𝓝 (2*c)) := by
    simpa using (tendsto_const_nhds (x := 2*c)).sub diff
  have result : HasSum term (2*c - approx 0) := by
    rw [s.hasSum_iff_tendsto_nat]
    simp only [term, sum_range_sub]
    exact conv.sub_const _
  exact ⟨s.abs, by rw [result.tsum_eq]; ring⟩

#print axioms perturb
#print axioms small_box
#print axioms integral_bounds
#print axioms integral_error
#print axioms truncation
#print axioms series

end ProfileSeries
