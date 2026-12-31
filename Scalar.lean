import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real scalar compression of finite autocorrelations

Choose a pair with the same aggregate correlations minimizing its first
moment of energy. Rotate to kill the second constant coefficient, then
shift the second sequence one place left. Minimality forces it to vanish.
All sequences are real, unilateral, and extended by zero.
-/

noncomputable section
namespace Lag
open Finset

abbrev Row := ℕ → ℝ
def Cut (n : ℕ) (f : Row) : Prop := ∀ i, n ≤ i → f i = 0
def ac (f : Row) (j : ℕ) : ℝ := ∑ᶠ i, f i * f (i+j)
def moment (n : ℕ) (f : Row) : ℝ := ∑ i ∈ range n, (i:ℝ) * (f i)^2
variable {n k : ℕ} {f g : Row}

theorem Cut.mono (hf : Cut n f) (hn : n ≤ k) : Cut k f :=
  fun i hi => hf i (hn.trans hi)

theorem Cut.zeros (n : ℕ) : Cut n (fun _ => 0) := fun _ _ => rfl

theorem Cut.expand (hf : Cut n f) (j : ℕ) :
    ac f j = ∑ i ∈ range n, f i * f (i+j) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  change f i * f (i+j) ≠ 0 at hi
  by_contra! h
  exact hi (by rw [hf i (by simpa using h),zero_mul])

theorem Cut.ac0 (hf : Cut n f) : ac f 0 = ∑ i ∈ range n, (f i)^2 := by
  simp [hf.expand, sq]

theorem Cut.nonneg (hf : Cut n f) : 0 ≤ ac f 0 := by
  rw [hf.ac0]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem Cut.le (hf : Cut n f) (i : ℕ) : (f i)^2 ≤ ac f 0 := by
  by_cases hi : i < n
  · rw [hf.ac0]
    exact single_le_sum (f := fun k => (f k)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hi)
  · rw [hf i (by omega)]
    simpa using hf.nonneg

theorem Cut.ac_zero (hf : Cut n f) (j : ℕ) (hj : n ≤ j) : ac f j = 0 := by
  rw [hf.expand]
  apply sum_eq_zero
  intro i _
  rw [hf (i+j) (by omega), mul_zero]

theorem shift (hg : Cut n g) (hz : g 0 = 0) :
    Cut n (fun i => g (i+1)) ∧
    (∀ j, ac (fun i => g (i+1)) j = ac g j) ∧
    moment n (fun i => g (i+1)) + ac g 0 = moment n g := by
  have hc : Cut n (fun i => g (i+1)) := fun i hi => hg _ (by omega)
  have de (j : ℕ) : ac (fun i => g (i+1)) j = ac g j := by
    rw [hc.expand, (hg.mono (Nat.le_succ n)).expand, sum_range_succ']
    simp [hz, Nat.add_right_comm _ j 1]
  refine ⟨hc, de, ?_⟩
  have me : moment n g = moment (n+1) g := by
    simp [moment, sum_range_succ, hg n le_rfl]
  rw [me, ← de 0, hc.ac0]
  unfold moment
  rw [sum_range_succ', ← sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

def objective (n : ℕ) (p : Row × Row) : ℝ := moment n p.1 + moment n p.2
def feasible (n : ℕ) (R : Row) (p : Row × Row) : Prop :=
  Cut n p.1 ∧ Cut n p.2 ∧ ∀ j, ac p.1 j + ac p.2 j = R j

theorem compact (n : ℕ) (R : Row) : IsCompact {p | feasible n R p} := by
  let W := Set.Icc (fun _ : ℕ => -Real.sqrt (R 0)) (fun _ => Real.sqrt (R 0))
  have c : IsCompact (W ×ˢ W) := isCompact_Icc.prod isCompact_Icc
  have sub : {p | feasible n R p} ⊆ W ×ˢ W := by
    intro p hp
    obtain ⟨ha,hb,he⟩ := hp
    have bound (x : Row) (hx : Cut n x) (le : ac x 0 ≤ R 0) : x ∈ W := by
      have step (i) : |x i| ≤ Real.sqrt (R 0) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt ((hx.le i).trans le)
      exact ⟨fun i => (abs_le.mp (step i)).1, fun i => (abs_le.mp (step i)).2⟩
    exact ⟨bound _ ha (by linarith [he 0, hb.nonneg]),
      bound _ hb (by linarith [he 0, ha.nonneg])⟩
  apply c.of_isClosed_subset _ sub
  let F (x : Row) (j : ℕ) := ∑ i ∈ range n, x i * x (i+j)
  have de : {p | feasible n R p} =
      {p : Row × Row | Cut n p.1} ∩ {p | Cut n p.2} ∩
      {p | ∀ j, F p.1 j + F p.2 j = R j} := by
    ext p
    constructor
    · rintro ⟨ha,hb,he⟩
      exact ⟨⟨ha,hb⟩,fun j => by simpa [F,ha.expand,hb.expand] using he j⟩
    · rintro ⟨⟨ha,hb⟩,he⟩
      exact ⟨ha,hb,fun j => by rw [ha.expand,hb.expand]; exact he j⟩
  rw [de]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · simp only [Cut,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · simp only [Cut,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by unfold F; fun_prop) continuous_const

theorem turn (x y : ℝ) : ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a*y - b*x = 0 := by
  let r := Real.sqrt (x^2 + y^2)
  by_cases h : x^2 + y^2 = 0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg x]⟩
  have e : r^2 = x^2 + y^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  refine ⟨x/r,y/r,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    ring

theorem rotate (hf : Cut n f) (hg : Cut n g) :
    ∃ u v : Row, Cut n u ∧ Cut n v ∧ v 0 = 0 ∧
      (∀ j, ac u j + ac v j = ac f j + ac g j) ∧
      moment n u + moment n v = moment n f + moment n g := by
  obtain ⟨a,b,ab,zero⟩ := turn (f 0) (g 0)
  let u : Row := fun i => a*f i + b*g i
  let v : Row := fun i => a*g i - b*f i
  have hu : Cut n u := fun i hi => by simp [u,hf i hi,hg i hi]
  have hv : Cut n v := fun i hi => by simp [v,hf i hi,hg i hi]
  have eq (i j : ℕ) : u i * u j + v i * v j = f i * f j + g i * g j := by
    calc
      _ = (a^2+b^2)*(f i*f j+g i*g j) := by unfold u v; ring
      _ = _ := by rw [ab,one_mul]
  refine ⟨u,v,hu,hv,zero,?_,?_⟩
  · intro j
    rw [hu.expand,hv.expand,hf.expand,hg.expand,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => eq i (i+j)
  · unfold moment
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add, ← mul_add, sq, sq, sq, sq, eq]

/-- A real spectral factor for a sum of two squares, preserving the length bound. -/
theorem compress (hf : Cut n f) (hg : Cut n g) :
    ∃ u : Row, Cut n u ∧ ∀ j, ac u j = ac f j + ac g j := by
  let R : Row := fun j => ac f j + ac g j
  have ne : {p | feasible n R p}.Nonempty := ⟨(f,g), hf,hg,fun _ => rfl⟩
  have cont : Continuous (objective n) := by unfold objective moment; fun_prop
  obtain ⟨⟨x,y⟩,⟨hx,hy,he⟩,minimal⟩ :=
    (compact n R).exists_isMinOn ne cont.continuousOn
  obtain ⟨u,v,hu,hv,hz,rule,weights⟩ := rotate hx hy
  obtain ⟨hw,sw,drop⟩ := shift hv hz
  have mem : (u, fun i => v (i+1)) ∈ {p | feasible n R p} :=
    ⟨hu, hw, fun j => by rw [sw, rule]; exact he j⟩
  have comp := minimal mem
  change moment n x + moment n y ≤ moment n u + moment n (fun i => v (i+1)) at comp
  have ident : v = fun _ => 0 := by
    funext i
    have e := hv.le i
    change moment n u + moment n v = moment n x + moment n y at weights
    nlinarith
  refine ⟨u,hu, fun j => ?_⟩
  have e := (rule j).trans (he j)
  have av : ac v j = 0 := by rw [hv.expand]; simp [ident]
  rw [av,add_zero] at e
  exact e

theorem compress_sum {ι : Type*} (s : Finset ι) (x : ι → Row)
    (bound : ∀ a ∈ s, Cut n (x a)) :
    ∃ u : Row, Cut n u ∧ ∀ j, ac u j = ∑ a ∈ s, ac (x a) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, Cut.zeros n, fun j => by rw [(Cut.zeros n).expand]; simp⟩
  | @insert a s ha ih =>
    obtain ⟨v,hv,ev⟩ := ih (fun i hi => bound i (mem_insert_of_mem hi))
    obtain ⟨u,hu,eu⟩ := compress (bound a (mem_insert_self _ _)) hv
    exact ⟨u,hu,fun j => by rw [eu,ev,sum_insert ha]⟩

#print axioms compact
#print axioms shift
#print axioms compress
#print axioms compress_sum

end Lag
