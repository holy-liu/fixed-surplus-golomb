import Returns
import Narrow
import Exact
import Mathlib.Analysis.Real.Sqrt

/-!
# The arithmetic obstruction to rounding down the two-term formula

The square return and the interval for the coefficient are unconditional.
The large-b inequalities on the actual diameter use a stated lower-bound
hypothesis, proved analytically in the accompanying paper.
-/
noncomputable section
namespace GolombReturn

open Lag Exact

def coeff : ℝ := 2*sSup allLevels

theorem wide : 3 < coeff ∧ coeff < 4 := by
  have h := Lag.Narrow.full_bounds
  unfold coeff
  constructor <;> linarith

theorem seed : 14993/1000 < 144*(1/coeff^2) ∧
    144*(1/coeff^2) < 14995/1000 := by
  have h : 3099021085/1000000000 < coeff ∧
      coeff < 3099029788/1000000000 := Lag.Narrow.full_bounds
  have hp : 0 < coeff := by linarith
  have lo := pow_lt_pow_left₀ h.1 (by norm_num) (show 2 ≠ 0 by decide)
  have hi := pow_lt_pow_left₀ h.2 hp.le (show 2 ≠ 0 by decide)
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

def Close (b n : ℕ) : Prop :=
  (n:ℝ) < coeff * Real.sqrt b ∧
    (coeff * Real.sqrt b - n) * Real.sqrt b < 1/20

theorem convertSquare {M d : ℕ} (hd : 0 < d) {z : ℤ}
    (hz : |(index d M : ℝ)^2 * (1/coeff^2) - 144*(1/coeff^2) - z| <
      3/2000) :
    ∃ b : ℕ, M ≤ b ∧ 0 < b ∧ Close b (index d M) := by
  obtain ⟨hc,hc'⟩ := wide
  have cp : 0 < coeff := by linarith
  have cs : coeff^2 < 16 := by nlinarith
  have hi : (12:ℝ)+2*M ≤ (index d M:ℝ) := by
    exact_mod_cast Nat.add_le_add_left (Nat.le_mul_of_pos_right (2*M) hd) 12
  have he : 0 < (15+(z:ℝ)) - (index d M:ℝ)^2 / coeff^2 ∧
      (15+(z:ℝ)) - (index d M:ℝ)^2 / coeff^2 < 9/1000 := by
    have hs := seed
    rw [abs_lt,← mul_div_assoc,mul_one] at hz
    constructor <;> linarith
  have hs : (M:ℝ) < 15+(z:ℝ) := by
    have e : (M:ℝ) < (index d M:ℝ)^2 / coeff^2 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left cs (show 0 < (M:ℝ)+1 by positivity)]
    linarith
  have zp : (M:ℤ) < 15+z := by exact_mod_cast hs
  let b := (15+z).toNat
  have hb : (b:ℝ) = 15+(z:ℝ) := by
    have h : (b:ℤ) = 15+z := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  rw [← hb] at hs
  have hM : M < b := by exact_mod_cast hs
  have hp : 0 < b := by omega
  refine ⟨b, hM.le, hp, ?_⟩
  rw [← hb] at he
  have sm : 0 < Real.sqrt b := by positivity
  have sq : (coeff * Real.sqrt b)^2 = coeff^2 * b := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h₁ : (index d M:ℝ)^2 < (b:ℝ)*coeff^2 :=
    (div_lt_iff₀ (by positivity)).mp (sub_pos.mp he.1)
  have h₂ : ((b:ℝ)-9/1000)*coeff^2 < (index d M:ℝ)^2 :=
    (lt_div_iff₀ (by positivity)).mp (by linarith [he.2])
  have pos : (index d M:ℝ) < coeff * Real.sqrt b := by
    nlinarith [show 0 < coeff * Real.sqrt b by positivity]
  refine ⟨pos, ?_⟩
  have e : coeff * ((coeff * Real.sqrt b - index d M) * Real.sqrt b) < 3/20 := by
    nlinarith [mul_nonneg (sub_pos.mpr pos).le (Nat.cast_nonneg (α := ℝ) (index d M))]
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_left bad cp.le]

def model (b : ℕ) : ℝ := 4*b - coeff * Real.sqrt b

/-- A consequence of the analytic overlap estimate. -/
def Lower (b : ℕ) : Prop :=
  1/20 < ((diameter b:ℝ)+1-model b) * Real.sqrt b

theorem floor_le {b : ℕ} (h : Lower b) :
    ⌊model b⌋ ≤ (diameter b:ℤ) := by
  have e : model b < (diameter b:ℝ)+1 := by
    by_contra! bad
    have g := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (Real.sqrt_nonneg (b:ℝ))
    unfold Lower at h
    linarith
  have a : (⌊model b⌋:ℝ) < (diameter b:ℝ)+1 := (Int.floor_le _).trans_lt e
  have b' : ⌊model b⌋ < (diameter b:ℤ)+1 := by exact_mod_cast a
  omega

theorem floor_strict {b n : ℕ} (h : Lower b) (g : Close b n) :
    ⌊model b⌋ < (diameter b:ℤ) := by
  have e : 4*(b:ℝ) - n < (diameter b:ℝ)+1 := by
    by_contra! bad
    have s : (diameter b:ℝ)+1-model b ≤ coeff*Real.sqrt b - n := by
      unfold model
      linarith
    have w := mul_le_mul_of_nonneg_right s (Real.sqrt_nonneg (b:ℝ))
    unfold Lower at h
    linarith [g.2]
  have e' : 4*(b:ℤ) - n < (diameter b:ℤ)+1 := by exact_mod_cast e
  have w : (⌊model b⌋:ℝ) < 4*(b:ℝ)-n := by
    apply (Int.floor_le _).trans_lt
    unfold model
    linarith [g.1]
  have w' : ⌊model b⌋ < 4*(b:ℤ)-n := by exact_mod_cast w
  omega

theorem batch :
    ∃ C : ℕ, ∀ M : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ C ∧
      ∃ b : ℕ, M ≤ b ∧ 0 < b ∧ Close b (index d M) := by
  obtain ⟨C,hC⟩ := returns
  refine ⟨C,fun M => ?_⟩
  obtain ⟨d,hd,hu,z,hz⟩ := hC (1/coeff^2) M
  exact ⟨d,hd,hu,convertSquare hd hz⟩

theorem arbitrarily_large (eventual : ∃ L, ∀ b, L ≤ b → Lower b) (N : ℕ) :
    ∃ b : ℕ, N < b ∧ ⌊model b⌋ < (diameter b:ℤ) := by
  obtain ⟨L,hL⟩ := eventual
  obtain ⟨_,hC⟩ := batch
  obtain ⟨_,_,_,b,hb,_,g⟩ := hC (N+1+L)
  exact ⟨b,by omega,floor_strict (hL b (by omega)) g⟩

#print axioms seed
#print axioms batch
#print axioms floor_le
#print axioms floor_strict
#print axioms arbitrarily_large
end GolombReturn
