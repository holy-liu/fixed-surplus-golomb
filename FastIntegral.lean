import Series

/-!
# A logarithmic integral with quadratic precision

The domain and score use the same definitions as Series. The
temperature, perturbation radius, and finite profile estimates change.
-/
noncomputable section
namespace Fine
open MeasureTheory Finset Filter Topology Real ProfileSeries
variable {h : ℕ} {m : ℝ}

def sideLen (m : ℝ) (h : ℕ) := 1 / (8*m^3*h)
def betaT (m : ℝ) (h : ℕ) :=
  2*m^2*(log ((h:ℝ)+1) + (2*(h:ℝ))*log (2/sideLen m h))

def logMean (m : ℝ) (h : ℕ) : ℝ :=
  log ((∫ z in cube h, density m (betaT m h) z) / 2^(2*h)) / betaT m h

def Estimate (c m : ℝ) (h : ℕ) : Prop :=
  (∀ z ∈ cube h, ∃ j ≤ h, score m z j ≤ c) ∧
    ∃ z ∈ cube h, ∀ j ≤ h, c - 31/(20*m^2) ≤ score m z j

theorem mean_bounds {c t r : ℝ} (hm : 2 ≤ m) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : 0 < t) (shift : 4*m*h*r ≤ 1/(2*m^2)) (B : Estimate c m h) :
    r^(2*h) * (((h:ℝ)+1)*exp (-t*(c-31/(20*m^2)-1/(2*m^2))))⁻¹ ≤
      (∫ z in cube h, density m t z) ∧
    (∫ z in cube h, density m t z) ≤ 2^(2*h)*exp (t*c) := by
  have int : IntegrableOn (density m t) (cube h) volume :=
    (continuous_density m t).integrableOn_Icc
  constructor
  · obtain ⟨z,hz,good⟩ := B.2
    obtain ⟨a,b,sub,vol,close⟩ := small_box hz hr.le hr'
    have point (w : Vec h) (hw : w ∈ Set.Icc a b) :
        (((h:ℝ)+1)*exp (-t*(c-31/(20*m^2)-1/(2*m^2))))⁻¹ ≤ density m t w := by
      unfold density
      apply (inv_le_inv₀ (by positivity) (positive_sum m t w)).mpr
      calc
        _ ≤ ∑ _j ∈ range (h+1), exp (-t*(c-31/(20*m^2)-1/(2*m^2))) := by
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

theorem exponent_eq {c t r : ℝ} (hm : 2 ≤ m) (hr : 0 < r)
    (ht : t = 2*m^2*(log ((h:ℝ)+1) + (2*(h:ℝ))*log (2/r))) :
    r^(2*h) * (((h:ℝ)+1)*exp (-t*(c-31/(20*m^2)-1/(2*m^2))))⁻¹ =
      2^(2*h)*exp ((c-51/(20*m^2))*t) := by
  have pos : 0 < m := by linarith
  have e : (c-51/(20*m^2))*t =
      - (2*(h:ℝ))*log (2/r) - (log ((h:ℝ)+1) + (-t*(c-31/(20*m^2)-1/(2*m^2)))) := by
    rw [ht]
    field_simp
    ring
  rw [e, exp_sub, neg_mul (2*(h:ℝ)) (log (2/r)), exp_neg, exp_add,
    exp_log (by positivity : 0 < (h:ℝ)+1)]
  rw [show 2*(h:ℝ) = ((2*h:ℕ):ℝ) by simp, exp_nat_mul,
    exp_log (by positivity : 0 < 2/r), div_pow]
  field_simp

theorem mean_error {c : ℝ} (hm : 2 ≤ m) (hh : 0 < h) (B : Estimate c m h) :
    c-51/(20*m^2) ≤ logMean m h ∧ logMean m h ≤ c := by
  have pos : 0 < m := by linarith
  have hp : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr : 0 < sideLen m h := by unfold sideLen; positivity
  have hr' : sideLen m h ≤ 1 := by
    unfold sideLen
    rw [div_le_iff₀ (by positivity)]
    have f : (2:ℝ)^3 ≤ m^3 := by gcongr
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ m^3 by positivity)]
  have ht : 0 < betaT m h := by
    have lp := Real.log_pos (show 1 < (h:ℝ)+1 by linarith)
    have lq := Real.log_pos (show 1 < 2/sideLen m h by rw [lt_div_iff₀ hr]; linarith)
    unfold betaT
    positivity
  have shift : 4*m*h*sideLen m h ≤ 1/(2*m^2) := by
    apply le_of_eq
    unfold sideLen
    field_simp
    ring
  obtain ⟨lo,hi⟩ := mean_bounds hm hr hr' ht shift B
  rw [exponent_eq hm hr (show betaT m h = _ from rfl)] at lo
  have pp : 0 < (2:ℝ)^(2*h) := by positivity
  have mid : 0 < (∫ z in cube h, density m (betaT m h) z) / 2^(2*h) :=
    div_pos ((mul_pos pp (exp_pos _)).trans_le lo) pp
  unfold logMean
  constructor
  · rw [le_div_iff₀ ht, le_log_iff_exp_le mid, le_div_iff₀ pp, mul_comm]
    exact lo
  · rw [div_le_iff₀ ht, log_le_iff_le_exp mid, div_le_iff₀ pp,
      mul_comm c, mul_comm (exp _)]
    exact hi


#print axioms mean_bounds
#print axioms mean_error
end Fine
