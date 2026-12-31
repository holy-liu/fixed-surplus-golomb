import Rows

/-!
# A quadratic window of finite support

The three estimates for the autocorrelation are monotonicity,
a quadratic bound on its loss, and a first moment bound for the
successive drops. All constants are independent of the row length.
-/
noncomputable section
namespace Lag.Taper
open Finset

def parabola (h : ℕ) : Row := trunc h (fun i => ((i:ℝ)+1)*(h-(i:ℝ)))
def poly (r j : ℝ) := r*(r+1)*(r+2)*(r^2+2*r+2+5*j*(r+j+1))

theorem powers (r : ℕ) :
    (∑ i ∈ range r, (i:ℝ)) = r*((r:ℝ)-1)/2 ∧
    (∑ i ∈ range r, (i:ℝ)^2) = r*((r:ℝ)-1)*(2*r-1)/6 ∧
    (∑ i ∈ range r, (i:ℝ)^3) = (r:ℝ)^2*(r-1:ℝ)^2/4 ∧
    (∑ i ∈ range r, (i:ℝ)^4) = r*((r:ℝ)-1)*(2*r-1)*(3*(r:ℝ)^2-3*r-1)/30 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    obtain ⟨a,b,c,d⟩ := ih
    simp only [sum_range_succ,a,b,c,d,Nat.cast_succ]
    constructor
    · ring
    constructor
    · ring
    constructor <;> ring

theorem poly_sum (r j : ℕ) :
    30 * (∑ i ∈ range r, parabola (r+j) i * parabola (r+j) (i+j)) =
      poly r j := by
  let a := (r:ℝ)
  let b := (j:ℝ)
  have expan (i) (hi : i ∈ range r) :
      parabola (r+j) i * parabola (r+j) (i+j) =
      (i:ℝ)^4 + (2-2*a)*(i:ℝ)^3 +
      ((a-1)^2-2*a-b*(a+b+1))*(i:ℝ)^2 +
      ((2*a+b*(a+b+1))*(a-1))*(i:ℝ) + (a^2+a*b*(a+b+1)) := by
    have := mem_range.mp hi
    simp only [parabola,trunc,if_pos (show i < r+j by omega),
      if_pos (show i+j < r+j by omega),Nat.cast_add,a,b]
    ring
  obtain ⟨p,q,s,t⟩ := powers r
  rw [sum_congr rfl expan]
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,p,q,s,t]
  unfold a b poly
  ring

theorem closed (r j : ℕ) :
    30 * ac (parabola (r+j)) j = poly r j := by
  have cut : Cut (r+j) (parabola (r+j)) := trunc_cut _ _
  rw [cut.expand,← poly_sum]
  congr 1
  symm
  apply sum_subset (range_mono (by omega : r ≤ r+j))
  intro i _ hi
  have := mt mem_range.mpr hi
  rw [cut (i+j) (by omega),mul_zero]

theorem poly_bounds (r j : ℝ) (hr : 0 ≤ r) (hj : 0 ≤ j) :
    let d := poly r j - poly (r-1) (j+1)
    0 ≤ d ∧ d ≤ 5*(2*j+1)*(r+j)*(r+j+1)*(r+j+2) ∧
    (j-2)*d ≤ 2*(poly (r+j) 0 - poly r j) := by
  dsimp only
  constructor
  · unfold poly
    ring_nf
    positivity
  constructor
  · apply sub_nonneg.mp
    unfold poly
    ring_nf
    positivity
  · apply sub_nonneg.mp
    unfold poly
    ring_nf
    positivity

variable {h : ℕ}

theorem norm_formula (h : ℕ) : 30 * ac (parabola h) 0 = poly h 0 := by
  simpa using closed h 0

theorem raw_drop (h j : ℕ) :
    let d := ac (parabola h) j - ac (parabola h) (j+1)
    0 ≤ d ∧ d*(h:ℝ)^2 ≤ 5*(2*(j:ℝ)+1)*ac (parabola h) 0 ∧
    ((j:ℝ)-2)*d ≤ 2*(ac (parabola h) 0 - ac (parabola h) j) := by
  dsimp only
  by_cases hj : h ≤ j
  · have c : Cut h (parabola h) := trunc_cut _ _
    rw [c.ac_zero j hj,c.ac_zero (j+1) (by omega)]
    have := c.nonneg
    simp only [sub_self,zero_mul,mul_zero,sub_zero]
    exact ⟨le_rfl,by positivity,by positivity⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : j+1 ≤ h)
  have a : 30 * ac (parabola h) j = poly ((r:ℝ)+1) j := by
    simpa only [show h=r+1+j by omega,Nat.cast_succ] using closed (r+1) j
  have b : 30 * ac (parabola h) (j+1) = poly r ((j:ℝ)+1) := by
    simpa only [show h=r+(j+1) by omega,Nat.cast_succ] using closed r (j+1)
  have z : (h:ℝ) = (r:ℝ)+1+j := by exact_mod_cast (show h=r+1+j by omega)
  obtain ⟨p,q,s⟩ := poly_bounds ((r:ℝ)+1) j (by positivity) (by positivity)
  simp only [add_sub_cancel_right,← a,← b,← z,← norm_formula] at p q s
  refine ⟨by linarith,?_,by linarith⟩
  have e : (h:ℝ)*(h+1)*(h+2)*(h:ℝ)^2 ≤ poly h 0 := by
    unfold poly
    apply sub_nonneg.mp
    ring_nf
    positivity
  rw [← norm_formula] at e
  linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (h:ℝ)),
    mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 5*(2*(j:ℝ)+1) by positivity)]

structure Good (h : ℕ) (w : Row) : Prop where
  cut : Cut h w
  unit : ac w 0 = 1
  nn : ∀ j, 0 ≤ ac w j
  dec : ∀ j, 0 ≤ ac w j - ac w (j+1)
  inc : ∀ j, (ac w j - ac w (j+1))*(h:ℝ)^2 ≤ 5*(2*(j:ℝ)+1)
  avg : ∀ j : ℕ, ((j:ℝ)-2)*(ac w j - ac w (j+1)) ≤ 2*(1-ac w j)

theorem window (hh : 0 < h) : ∃ w, Good h w := by
  have c : Cut h (parabola h) := trunc_cut _ _
  have p : 0 < ac (parabola h) 0 := by
    have a : 0 < poly h 0 := by unfold poly; positivity
    linarith [norm_formula h]
  let t := (Real.sqrt (ac (parabola h) 0))⁻¹
  have e : t^2*ac (parabola h) 0 = 1 := by
    unfold t
    rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  have qp (i : ℕ) : 0 ≤ parabola h i := by
    unfold parabola trunc
    split
    · apply mul_nonneg (by positivity)
      apply sub_nonneg.mpr
      exact_mod_cast (by omega : i ≤ h)
    · exact le_rfl
  refine ⟨_,c.scale t,by rw [c.scale_ac,e],?_,?_,?_,?_⟩
  · intro j
    rw [c.scale_ac,c.expand]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (qp _) (qp _))
  · intro j
    rw [c.scale_ac,c.scale_ac,← mul_sub]
    exact mul_nonneg (sq_nonneg _) (raw_drop h j).1
  · intro j
    rw [c.scale_ac,c.scale_ac]
    linarith only [mul_le_mul_of_nonneg_left (raw_drop h j).2.1 (sq_nonneg t),
      congrArg (fun z => 5*(2*(j:ℝ)+1)*z) e]
  · intro j
    rw [c.scale_ac,c.scale_ac]
    linarith only [mul_le_mul_of_nonneg_left (raw_drop h j).2.2 (sq_nonneg t),e]

variable {w : Row}

theorem Good.loss (hw : Good h w) (j : ℕ) :
    (1-ac w j)*(h:ℝ)^2 ≤ 5*(j:ℝ)^2 := by
  induction j with
  | zero => simp [hw.unit]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith [hw.inc j]

theorem Good.cap (hw : Good h w) (j : ℕ) : ac w j ≤ 1 := by
  rw [← hw.unit]
  exact (abs_le.mp (hw.cut.diff j)).2

theorem Good.first (hw : Good h w) (j : ℕ) :
    3 * (∑ k ∈ range j, (ac w k - ac w (k+1)) * k) ≤
      2*(j:ℝ)*(1-ac w j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith [hw.avg j]

#print axioms closed
#print axioms window
#print axioms Good.loss
#print axioms Good.first
end Lag.Taper
