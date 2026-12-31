import Exact
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# An exact volume criterion

The polynomial has two real coordinates per site. Its expression does
not involve a sum over subsets. The mathematical specification of Fits
and the finite cutoff are imported from Exact.
-/
noncomputable section
namespace RulerVolume
open Finset MeasureTheory Exact

abbrev Vec (s : ℕ) := Fin (s+1) → ℝ
abbrev Point (s : ℕ) := Vec s × Vec s

def atSite {s : ℕ} (x : Vec s) (i : ℕ) : ℝ :=
  if h : i < s+1 then x ⟨i,h⟩ else 0

def bit (A : Finset ℕ) (i : ℕ) : ℝ := if i ∈ A then 1 else 0

def corr (s : ℕ) (x : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 1 else ∑ i ∈ range (s+1), x i * x (i+d)

def score (s : ℕ) (x : ℕ → ℝ) (d : ℕ) :=
  (∑ i ∈ range (s+1), x i) - corr s x d

def target (A : Finset ℕ) (d : ℕ) : ℕ :=
  if d = 0 then 1 else (hits A d).card

theorem discrete {s : ℕ} {A : Finset ℕ} (ha : A ⊆ range (s+1)) (d : ℕ) :
    score s (bit A) d = (A.card : ℝ) - target A d := by
  have mass : ∑ i ∈ range (s+1), bit A i = (A.card : ℝ) := by
    rw [← sum_subset ha (by intro i _ hi; simp [bit,hi])]
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by intro i hi; simp [bit,hi])]
    simp
  unfold score
  rw [mass]
  congr 1
  by_cases hd : d = 0
  · simp [corr,target,hd]
  simp only [corr,target,if_neg hd]
  rw [← sum_subset (show hits A d ⊆ range (s+1) from (filter_subset _ _).trans ha)
    (by
      intro i _ hi
      by_cases h : i ∈ A
      · have h' : i+d ∉ A := fun e => hi (mem_filter.mpr ⟨h,e⟩)
        simp [bit,h']
      · simp [bit,h])]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by
    intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    simp [bit,h,h'])]
  simp

theorem fit_iff (b s : ℕ) : Fits b s ↔ ∃ A : Finset ℕ, A ⊆ range (s+1) ∧
    ∀ d ∈ range (s+1), (b:ℝ) ≤ score s (bit A) d := by
  constructor
  · rintro ⟨g,A,hg,hn,ha,hd⟩
    refine ⟨A,ha,?_⟩
    intro d _
    rw [discrete ha,le_sub_iff_add_le]
    have : b + target A d ≤ A.card := by
      by_cases h : d = 0
      · simp only [target,if_pos h]; omega
      · simp only [target,if_neg h]
        have := hd d (by omega)
        omega
    exact_mod_cast this
  · rintro ⟨A,ha,h⟩
    have small (d) (hd : d < s+1) : b + target A d ≤ A.card := by
      have hu := h d (mem_range.mpr hd)
      rw [discrete ha,le_sub_iff_add_le] at hu
      exact_mod_cast hu
    have big := small 0 (by omega)
    simp only [target,if_true] at big
    refine ⟨A.card-b,A,by omega,by omega,ha,?_⟩
    intro d pos
    by_cases le : d < s+1
    · have := small d le
      simp only [target, if_neg (by omega : d ≠ 0)] at this
      omega
    · have emp : hits A d = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        have := mem_range.mp (ha (mem_filter.mp hi).2)
        omega
      simp [emp]

def eps (s : ℕ) : ℝ := 1/(32*((s:ℝ)+1))

def cost {s : ℕ} (b : ℕ) (z : Point s) (d : ℕ) : ℝ :=
  let x := atSite z.1
  (x d * (1 - x d))^2 + (score s x d - b - (atSite z.2 d)^2)^2

def energy (b s : ℕ) (z : Point s) : ℝ :=
  ∑ d ∈ range (s+1), cost b z d

def region (b s : ℕ) := {z : Point s | energy b s z < (eps s)^2}

theorem continuous_energy (b s : ℕ) : Continuous (energy b s) := by
  have eval (i : ℕ) : Continuous (fun x : Vec s => atSite x i) := by
    unfold atSite
    split <;> fun_prop
  unfold energy cost score corr
  apply continuous_finsetSum
  intro i _
  dsimp
  split <;> fun_prop (disch := solve_by_elim)


theorem eps_bounds (s : ℕ) : 0 < eps s ∧ eps s ≤ 1/32 ∧
    (32*((s:ℝ)+1)) * eps s = 1 := by
  have hp : (0:ℝ) < 32*((s:ℝ)+1) := by positivity
  unfold eps
  refine ⟨by positivity, ?_, mul_one_div_cancel (ne_of_gt hp)⟩
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<32)]
  linarith [Nat.cast_nonneg (α := ℝ) s]

theorem tiny {b s : ℕ} {z : Point s} (h : z ∈ region b s)
    (d : ℕ) (hd : d < s+1) :
    |atSite z.1 d * (1-atSite z.1 d)| < eps s ∧
    |score s (atSite z.1) d - b - (atSite z.2 d)^2| < eps s := by
  have he : cost b z d < (eps s)^2 := by
    refine lt_of_le_of_lt (single_le_sum (f := cost b z) ?_ (mem_range.mpr hd)) h
    intro i _
    unfold cost
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold cost at he
  dsimp only at he
  have e := (eps_bounds s).1
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (le_of_lt e)
    rw [sq_abs]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) he
  · apply lt_of_pow_lt_pow_left₀ 2 (le_of_lt e)
    rw [sq_abs]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) he

theorem score_close {s : ℕ} {x : ℕ → ℝ} {A : Finset ℕ}
    (near : ∀ i, |x i - bit A i| ≤ 2*eps s) (d : ℕ) :
    |score s x d - score s (bit A) d| ≤ 1/4 := by
  have he := eps_bounds s
  have bound (i : ℕ) : |bit A i| ≤ 1 := by unfold bit; split <;> norm_num
  have hx (i : ℕ) : |x i| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub (x i) (bit A i)
    linarith [bound i,near i,he.2.1]
  have prod (i : ℕ) : |x i*x (i+d) - bit A i*bit A (i+d)| ≤ 6*eps s := by
    rw [show x i*x (i+d) - bit A i*bit A (i+d) =
          (x i-bit A i)*x (i+d) + bit A i*(x (i+d)-bit A (i+d)) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul (near i) (hx (i+d)) (abs_nonneg _) (by linarith [he.1])
    have h2 := mul_le_mul (bound i) (near (i+d)) (abs_nonneg _) (by norm_num)
    linarith
  have mass : |(∑ i ∈ range (s+1), x i) - ∑ i ∈ range (s+1), bit A i| ≤
      ((s:ℝ)+1)*(2*eps s) := by
    rw [← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s := range (s+1)) (fun i _ => near i))
  have pair : |corr s x d - corr s (bit A) d| ≤ ((s:ℝ)+1)*(6*eps s) := by
    unfold corr
    split
    · rw [sub_self,abs_zero]
      have ep := he.1
      positivity
    · rw [← sum_sub_distrib]
      apply le_trans (abs_sum_le_sum_abs _ _)
      simpa [nsmul_eq_mul] using
        (sum_le_sum (s := range (s+1)) (fun i _ => prod i))
  unfold score
  rw [sub_sub_sub_comm]
  apply le_trans (abs_sub _ _)
  linarith [he.2.2]

theorem round {b s : ℕ} {z : Point s} (h : z ∈ region b s) : Fits b s := by
  let A := (range (s+1)).filter fun i => (1:ℝ)/2 < atSite z.1 i
  have he := eps_bounds s
  have near (i : ℕ) : |atSite z.1 i - bit A i| ≤ 2*eps s := by
    by_cases hi : i < s+1
    · have h0 := (tiny h i hi).1
      rw [abs_mul] at h0
      by_cases hx : (1:ℝ)/2 < atSite z.1 i
      · have mem : i ∈ A := mem_filter.mpr ⟨mem_range.mpr hi,hx⟩
        simp only [bit,if_pos mem]
        rw [abs_sub_comm]
        have hl := le_abs_self (atSite z.1 i)
        nlinarith [abs_nonneg (1-atSite z.1 i)]
      · have out : i ∉ A := fun hm => hx (mem_filter.mp hm).2
        simp only [bit,if_neg out,sub_zero]
        have hl := le_abs_self (1-atSite z.1 i)
        nlinarith [abs_nonneg (atSite z.1 i)]
    · have out : i ∉ A := fun hm => hi (mem_range.mp (mem_filter.mp hm).1)
      simp only [atSite,dif_neg hi,bit,if_neg out,sub_self,abs_zero]
      linarith [he.1]
  refine (fit_iff b s).mpr ⟨A,filter_subset _ _,?_⟩
  intro d hd
  have hs := (abs_lt.mp (tiny h d (mem_range.mp hd)).2).1
  have hl := (abs_le.mp (score_close near d)).2
  have ht : (b:ℝ) < score s (bit A) d + 1 := by
    linarith [sq_nonneg (atSite z.2 d), he.2.1]
  rw [discrete (show A ⊆ range (s+1) from filter_subset _ _)] at ht ⊢
  have hi : (b:ℝ) + target A d < (A.card:ℝ) + 1 := by linarith
  have hn : b + target A d < A.card + 1 := by exact_mod_cast hi
  rw [le_sub_iff_add_le]
  exact_mod_cast (show b+target A d ≤ A.card by omega)

theorem lift {b s : ℕ} (h : Fits b s) : (region b s).Nonempty := by
  obtain ⟨A,ha,hd⟩ := (fit_iff b s).mp h
  let x : Vec s := fun i => bit A i.val
  let y : Vec s := fun i => Real.sqrt (score s (bit A) i.val - b)
  have ex : atSite x = bit A := by
    funext i
    unfold atSite
    split
    · rfl
    · rename_i hi
      have out : i ∉ A := fun hm => hi (mem_range.mp (ha hm))
      simp [bit,out]
  refine ⟨(x,y),?_⟩
  change energy b s (x,y) < (eps s)^2
  have zero : energy b s (x,y) = 0 := by
    apply sum_eq_zero
    intro d hm
    have ey : (atSite y d)^2 = score s (bit A) d - b := by
      unfold atSite
      rw [dif_pos (mem_range.mp hm)]
      exact Real.sq_sqrt (sub_nonneg.mpr (hd d hm))
    have eb : bit A d * (1-bit A d) = 0 := by unfold bit; split <;> norm_num
    simp [cost,ex,ey,eb]
  rw [zero]
  exact sq_pos_of_pos (eps_bounds s).1

theorem criterion (b s : ℕ) : 0 < volume (region b s) ↔ Fits b s := by
  have op : IsOpen (region b s) := isOpen_lt (continuous_energy b s) continuous_const
  rw [op.measure_pos_iff volume]
  exact ⟨fun ⟨_,h⟩ => round h,lift⟩

open scoped Classical in
def volumeDiameter (b : ℕ) :=
  ∑ s ∈ range (b*b), if 0 < volume (region b s) then (0:ℕ) else 1

theorem formula (b : ℕ) : volumeDiameter b = diameter b := by
  unfold volumeDiameter diameter
  apply sum_congr rfl
  intro s _
  by_cases h : Fits b s
  · rw [if_pos ((criterion b s).mpr h),if_pos ((Exact.test b s).mpr h)]
  · rw [if_neg (fun hp => h ((criterion b s).mp hp)),
         if_neg (fun hp => h ((Exact.test b s).mp hp))]

theorem exactMinimum {b : ℕ} (hb : 0 < b) :
    Fits b (volumeDiameter b) ∧ ∀ s, Fits b s → volumeDiameter b ≤ s := by
  rw [formula]
  exact minimum hb

#print axioms discrete
#print axioms fit_iff
#print axioms continuous_energy
#print axioms eps_bounds
#print axioms tiny
#print axioms score_close
#print axioms round
#print axioms lift
#print axioms criterion
#print axioms formula
#print axioms exactMinimum

end RulerVolume
