import Dyadic
import Passes

/-!
# Integer certificates with the corrected diagonal

All comparisons use a common denominator, including the two
modified coefficients at the left boundary.
-/
noncomputable section
namespace Lag.Dyadic
open Finset
variable {a b : List ℤ}

def bonus (j : ℕ) : ℤ := if j=0 then 2 else if j=1 then -1 else 0
def corrected (m : ℕ) (Q : ℤ) (a b : List ℤ) (j : ℕ) :=
  12*numerator m Q a b j + bonus j * (m:ℤ)^2 * Q^2

theorem score_relation (m : ℝ) (x y : Row) (j : ℕ) :
    adjusted m (1/3) x y j = score m x y j + m*(bonus j:ℝ)/12 := by
  unfold adjusted coeff score bonus
  split_ifs <;> push_cast <;> ring

theorem corrected_exact (a b : List ℤ) (j : ℕ) {Q : ℤ} (hq : 0 < Q)
    {m : ℕ} (hm : 0 < m) :
    adjusted m (1/3) (realRow Q a) (scale (Real.sqrt 2) (realRow Q b)) j =
    (corrected m Q a b j:ℝ)/(12*m*(Q:ℝ)^2) := by
  have mp : 0 < (m:ℝ) := by positivity
  have qp : 0 < (Q:ℝ) := by positivity
  rw [score_relation,score_exact a b j hq hm,corrected]
  push_cast
  field_simp

theorem from_corrected {a b : List ℤ} {m : ℕ} {Q L D : ℤ}
    (hm : 0 < m) (hq : 0 < Q) (hd : 0 < D)
    (h : 2 ≤ a.length) (hb : b.length = a.length)
    (ha : ∀ i ∈ a, -Q ≤ i ∧ i ≤ Q)
    (lo : ∀ j ≤ a.length, 12*L*m*Q^2 < 2*D*corrected m Q a b j) :
    (L:ℝ)/D < kappa := by
  have mp : 0 < (m:ℝ) := by positivity
  have dp : 0 < (D:ℝ) := by positivity
  have qp : 0 < (Q:ℝ) := by positivity
  let x := realRow Q a
  let y := scale (Real.sqrt 2) (realRow Q b)
  have hx : Cut a.length x := int_cut Q a
  have hy : Cut a.length y := ((int_cut Q b).scale _).mono hb.le
  have unit : UnitRow x := by
    intro i
    by_cases hi : i < a.length
    · have bound := ha _ (entry_mem a hi)
      have e : |(entry a i : ℝ)| ≤ Q := by
        rw [abs_le]
        exact_mod_cast bound
      change |(entry a i : ℝ)/Q| ≤ 1
      rwa [abs_div,abs_of_pos qp,div_le_iff₀ qp,one_mul]
    · rw [hx i (not_lt.mp hi)]
      norm_num
  obtain ⟨i,hi,e⟩ := exists_min_image (range (a.length+1)) (adjusted m (1/3) x y)
    ⟨0,mem_range.mpr (by omega)⟩
  have member : Attains m (1/3) (adjusted m (1/3) x y i) := by
    refine ⟨a.length,x,y,hx,hy,unit,fun j => ?_⟩
    by_cases small : j ≤ a.length
    · exact e _ (mem_range.mpr (by omega))
    refine (e a.length (mem_range.mpr (by omega))).trans ?_
    rw [score_relation,score_relation]
    have z (k : ℕ) (hk : 2 ≤ k) : bonus k = 0 := by
      rw [bonus,if_neg (by omega),if_neg (by omega)]
    rw [z _ h,z j (by omega)]
    exact add_le_add_left (outside mp hx hy (by omega) (by omega)) _
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (limiting mp member)
    (by norm_num : (0:ℝ) ≤ 2))
  have t : 12*(L:ℝ)*m*(Q:ℝ)^2 < 2*(D:ℝ)*(corrected m Q a b i:ℝ) :=
    by exact_mod_cast lo i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold x y
  rw [corrected_exact a b i hq hm]
  field_simp
  linarith

section
variable (m : ℕ) (Q D L : ℤ)
def pass (j : ℕ) (S u v : ℤ) : Prop :=
  12*L*m*Q^2 < 2*D*(12*(((j:ℤ)+(if j=0 then (m:ℤ)^2 else 0))*Q^2+2*Q*S-2*(u+v))+bonus j*(m:ℤ)^2*Q^2)

instance (j : ℕ) (S u v : ℤ) : Decidable (pass m Q D L j S u v) := by
  unfold pass
  infer_instance

def scan (j : ℕ) (S : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | [], [], [] => decide (pass m Q D L j S 0 0)
  | t::ts,u::us,v::vs => decide (pass m Q D L j S u v) &&
      scan (j+1) (S+t) ts us vs
  | _,_,_ => false

theorem scanning {j : ℕ} {S : ℤ} {x y : List ℤ}
    (hx : x.length = a.length) (hy : y.length = a.length)
    (ct : scan m Q D L j S a x y = true) :
    ∀ d ≤ a.length, pass m Q D L (j+d) (S+(a.take d).sum) (entry x d) (entry y d) := by
  induction a generalizing j S x y with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hx hy
    subst x y
    intro d hd
    have e : d = 0 := by simpa using hd
    simpa [e,entry] using (of_decide_eq_true (show decide (pass m Q D L j S 0 0) = true from ct))
  | cons t ts ih =>
    cases x with
    | nil => simp at hx
    | cons u us =>
      cases y with
      | nil => simp at hy
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        rw [scan,Bool.and_eq_true] at ct
        intro d hd
        cases d with
        | zero => simpa [entry] using (of_decide_eq_true ct.1)
        | succ d =>
          have e := ih hx hy ct.2 d (by simpa using hd)
          simpa [entry,add_assoc,add_comm,add_left_comm] using e

theorem tested {x y : List ℤ}
    (hb : b.length = a.length) (hx : x.length = a.length) (hy : y.length = a.length)
    (ea : ∀ j < a.length, izero a a j = entry x j)
    (eb : ∀ j < b.length, izero b b j = entry y j)
    (ct : scan m Q D L 0 0 a x y = true) :
    ∀ j ≤ a.length, 12*L*m*Q^2 < 2*D*corrected m Q a b j := by
  intro j hj
  have g := scanning m Q D L hx hy ct j hj
  rw [Nat.zero_add,zero_add] at g
  rw [corrected,numerator]
  rcases hj.eq_or_lt with h|h
  · rw [Packing.outside j h.ge,Packing.outside j (show b.length ≤ j by omega)]
    rw [entry_ge (show x.length ≤ j by omega),entry_ge (show y.length ≤ j by omega)] at g
    exact g
  · rw [ea _ h,eb _ (by omega)]
    exact g
end

#print axioms corrected_exact
#print axioms from_corrected
#print axioms tested
end Lag.Dyadic
