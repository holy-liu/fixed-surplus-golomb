import FastBounds

/-!
# The fast series for the unrestricted value
-/
noncomputable section
namespace Lag.Quick
open Filter Topology Finset

def Wide (d : ℕ → ℕ) : Prop := ∀ m : ℕ, 2 ≤ m → 6*m^2 ≤ d m

def approx (d : ℕ → ℕ) (n : ℕ) :=
  2 * Fine.logMean ((2:ℝ)^(n+1)) (d (2^(n+1)))
def term (d : ℕ → ℕ) (n : ℕ) := approx d (n+1) - approx d n

variable {d : ℕ → ℕ}

theorem tail_bound (hd : Wide d) (n : ℕ) :
    0 ≤ 2*sSup allLevels - approx d n ∧
    2*sSup allLevels - approx d n ≤ (51/10)/(4:ℝ)^(n+1) := by
  have hm : 2 ≤ (2:ℕ)^(n+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^n := by positivity
    omega
  have f := full_integral hm (hd _ hm)
  push_cast at f
  rw [show (4:ℝ)^(n+1) = (2^(n+1):ℝ)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num,
    show (51/10:ℝ)/(2^(n+1):ℝ)^2 = 51/(10*(2^(n+1):ℝ)^2) by ring]
  exact f

theorem fast_series (hd : Wide d) :
    Summable (fun n => |term d n|) ∧
    2*sSup allLevels = approx d 0 + ∑' n, term d n := by
  have err (n : ℕ) : 0 ≤ 2*sSup allLevels - approx d n ∧ 2*sSup allLevels - approx d n ≤ (51/40)*(1/4:ℝ)^n := by
    obtain ⟨l,u⟩ := tail_bound hd n
    refine ⟨l, u.trans_eq ?_⟩
    rw [pow_succ, div_pow, one_pow]
    ring
  have next (n : ℕ) : 2*sSup allLevels - approx d (n+1) ≤ (51/40)*(1/4:ℝ)^n := by
    apply (err (n+1)).2.trans
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (1/4:ℝ)^n by positivity]
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)).mul_left (51/40)
  have s : Summable (term d) := by
    refine Summable.of_norm_bounded geo fun n => ?_
    rw [Real.norm_eq_abs, abs_le]
    unfold term
    constructor <;> linarith [(err n).1,(err n).2,(err (n+1)).1,next n]
  have van : Tendsto (fun n => (51/40)*(1/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)).const_mul (51/40)
  have diff : Tendsto (fun n => 2*sSup allLevels - approx d n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds van
      (fun n => (err n).1) (fun n => (err n).2)
  have conv : Tendsto (approx d) atTop (𝓝 (2*sSup allLevels)) := by
    simpa using (tendsto_const_nhds (x := 2*sSup allLevels)).sub diff
  have result : HasSum (term d) (2*sSup allLevels - approx d 0) := by
    rw [s.hasSum_iff_tendsto_nat]
    simp only [term, sum_range_sub]
    exact conv.sub_const _
  exact ⟨s.abs, by rw [result.tsum_eq]; ring⟩


theorem short_width : Wide (fun m => 6*m^2) := fun _ _ => le_rfl

theorem original_width : Wide (fun m => 32*m^2) :=
  fun _ _ => Nat.mul_le_mul_right _ (by decide)

#print axioms tail_bound
#print axioms fast_series
#print axioms short_width
#print axioms original_width
end Lag.Quick
