import Dilation
import FullMesh

/-!
# Passing exact integer lists to the profile optimization problem

The rational checks below apply to arbitrary lists and a common positive
denominator. Their concrete instances can be evaluated independently.
-/

noncomputable section
namespace Lag
open Finset

def entry (l : List ℤ) (j : ℕ) : ℤ := l[j]?.getD 0
def realRow (Q : ℤ) (l : List ℤ) : Row := fun i => (entry l i : ℝ)/Q
def idot : List ℤ → List ℤ → ℤ
  | a::as, b::bs => a*b+idot as bs
  | _,_ => 0
def icenter (a : List ℤ) : ℤ := ((List.range a.length).map (fun i : ℕ => (i:ℤ)*entry a i)).sum

def izero (a b : List ℤ) (j : ℕ) := idot a (b.drop j)
def igain (a b : List ℤ) := ((List.range a.length).map (fun j => max 0 (izero a b j))).sum

theorem entry_ge {a : List ℤ} {i : ℕ} (h : a.length ≤ i) : entry a i = 0 := by
  simp [entry,List.getElem?_eq_none h]

theorem int_cut (Q : ℤ) (a : List ℤ) : Cut a.length (realRow Q a) :=
  fun _ h => by simp [realRow,entry_ge h]

theorem entry_mem (a : List ℤ) {i : ℕ} (hi : i < a.length) : entry a i ∈ a := by
  rw [entry, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem list_sum (a : List ℤ) (j : ℕ) :
    ∑ i ∈ range j, entry a i = (a.take j).sum := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    cases a with
    | nil => simp [entry]
    | cons x a =>
      rw [sum_range_succ']
      simpa [entry,add_comm] using congrArg (fun v : ℤ => v+x) (ih a)

theorem list_dot (a b : List ℤ) :
    ∑ i ∈ range a.length, entry a i * entry b i = idot a b := by
  induction a generalizing b with
  | nil => simp [idot]
  | cons x a ih =>
    cases b with
    | nil => simp [entry,idot]
    | cons y b =>
      rw [List.length_cons,sum_range_succ']
      simpa [entry,idot,add_comm] using congrArg (fun v : ℤ => v+x*y) (ih b)

theorem int_pre (a : List ℤ) (Q : ℤ) (j : ℕ) :
    pre (realRow Q a) j = ((a.take j).sum:ℝ)/Q := by
  rw [← list_sum]
  simp [pre,realRow,div_eq_mul_inv,← sum_mul]

theorem int_pair (a b : List ℤ) (Q : ℤ) (j : ℕ) :
    lagPair a.length (realRow Q a) (realRow Q b) j = (izero a b j:ℝ)/(Q:ℝ)^2 := by
  unfold lagPair izero
  rw [← list_dot]
  simp only [Int.cast_sum,Int.cast_mul,realRow,sq,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  simp [entry,List.getElem?_drop,Nat.add_comm j]
  ring

theorem int_norm (a : List ℤ) (Q : ℤ) :
    norm2 (realRow Q a) a.length = (idot a a:ℝ)/(Q:ℝ)^2 := by
  simpa [norm2,lagPair,izero,sq] using int_pair a a Q 0

theorem int_ac (a : List ℤ) (Q : ℤ) (j : ℕ) :
    ac (realRow Q a) j = (izero a a j:ℝ)/(Q:ℝ)^2 := by
  rw [(int_cut Q a).expand]
  exact int_pair a a Q j

theorem int_mass (a : List ℤ) (Q : ℤ) : mass (realRow Q a) a.length = (a.sum:ℝ)/Q := by
  simpa [mass,pre] using int_pre a Q a.length

theorem lsum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]


def withIndex (i : ℕ) : List ℤ → ℤ
  | [] => 0
  | v::vs => (i:ℤ)*v + withIndex (i+1) vs

theorem withIndex_sum (a : List ℤ) (i : ℕ) :
    ∑ j ∈ range a.length, ((i:ℤ)+j)*entry a j = withIndex i a := by
  induction a generalizing i with
  | nil => simp [withIndex]
  | cons v vs ih =>
    rw [List.length_cons, sum_range_succ', withIndex, ← ih,add_comm]
    simp [entry,add_comm,add_left_comm]

theorem efficient (a : List ℤ) : icenter a = withIndex 0 a := by
  rw [icenter,lsum,← withIndex_sum]
  simp

theorem int_center (a : List ℤ) (Q : ℤ) :
    center (realRow Q a) a.length = (icenter a:ℝ)/Q := by
  rw [icenter,lsum]
  simp only [center,realRow,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    div_eq_mul_inv,sum_mul,mul_assoc]

theorem int_gain (a b : List ℤ) {Q : ℤ} (hq : 0 < Q) :
    gain (realRow Q a) (realRow Q b) a.length = (igain a b:ℝ)/(Q:ℝ)^2 := by
  have p : 0 < (Q:ℝ)^2 := by positivity
  unfold gain igain
  rw [lsum]
  simp only [int_pair,Int.cast_sum,Int.cast_max,Int.cast_zero,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr p.le),zero_mul]

def numerator (m : ℕ) (Q : ℤ) (a b : List ℤ) (j : ℕ) : ℤ :=
  ((j:ℤ) + (if j = 0 then (m:ℤ)^2 else 0))*Q^2 +
    2*Q*(a.take j).sum - 2*(izero a a j + izero b b j)

theorem score_exact (a b : List ℤ) (j : ℕ) {Q : ℤ} (hq : 0 < Q) {m : ℕ} (hm : 0 < m) :
    score m (realRow Q a) (scale (Real.sqrt 2) (realRow Q b)) j =
    (numerator m Q a b j:ℝ)/(m*(Q:ℝ)^2) := by
  have mp : 0 < (m:ℝ) := by positivity
  have qp : 0 < (Q:ℝ) := by positivity
  unfold score energy numerator
  rw [(int_cut Q b).scale_ac,Real.sq_sqrt (by norm_num),int_pre,int_ac,int_ac]
  split <;> push_cast <;> field_simp <;> ring

theorem from_lower {a b : List ℤ} {m : ℕ} {Q L D : ℤ}
    (hm : 0 < m) (hq : 0 < Q) (hd : 0 < D)
    (h : 0 < a.length) (hb : b.length = a.length)
    (ha : ∀ i ∈ a, -Q ≤ i ∧ i ≤ Q)
    (lo : ∀ j ≤ a.length, L*m*Q^2 < 2*D*numerator m Q a b j) :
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
  obtain ⟨i,hi,e⟩ := exists_min_image (range (a.length+1)) (score m x y)
    ⟨0,mem_range.mpr (by omega)⟩
  have member : score m x y i ∈ feasibleLevels := by
    refine ⟨m,hm,a.length,x,y,hx,hy,unit,fun j => ?_⟩
    by_cases small : j ≤ a.length
    · exact e _ (mem_range.mpr (by omega))
    exact (e a.length (mem_range.mpr (by omega))).trans (outside mp hx hy h (by omega))
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (value_upper member)
    (by norm_num : (0:ℝ) ≤ 2))
  have t : (L:ℝ)*m*(Q:ℝ)^2 < 2*(D:ℝ)*(numerator m Q a b i:ℝ) :=
    by exact_mod_cast lo i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold x y
  rw [score_exact a b i hq hm]
  field_simp
  linarith

def charge (Q : ℤ) (a b : List ℤ) : ℤ :=
  Q*icenter a + idot b b - 2*Q*b.sum + 4*igain a b

theorem from_upper {a b : List ℤ} {m : ℕ} {Q U D : ℤ}
    (hm : 0 < m) (hq : 0 < Q) (hd : 0 < D)
    (sum : a.sum = Q) (hb : b.length = a.length)
    (ha : ∀ i ∈ a, 0 ≤ i)
    (anchor : Q^2 ≤ 4*idot a b)
    (hi : 2*D*((m:ℤ)^2*idot a a + 2*charge Q a b) < U*m*Q^2) :
    kappa < (U:ℝ)/D := by
  have mp : 0 < (m:ℝ) := by positivity
  have qp : 0 < (Q:ℝ) := by positivity
  have dp : 0 < (D:ℝ) := by positivity
  have mw : mass (realRow Q a) a.length = 1 := by
    rw [int_mass,sum,div_self qp.ne']
  have non (i) (h : i ∈ range a.length) : 0 ≤ realRow Q a i := by
    exact div_nonneg (by exact_mod_cast ha _ (entry_mem a (mem_range.mp h))) qp.le
  have h0 : 1 ≤ 4*posLag a.length (realRow Q a) (realRow Q b) 0 := by
    have x : (Q:ℝ)^2 ≤ 4*(idot a b:ℝ) := by exact_mod_cast anchor
    unfold posLag
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    rw [int_pair,izero,List.drop_zero]
    field_simp
    linarith
  have bound := dual hm mw ((int_cut Q b).mono hb.le) non h0
  have ec : expense (realRow Q a) (realRow Q b) a.length =
      (charge Q a b:ℝ)/(Q:ℝ)^2 := by
    have em := int_mass b Q
    have en := int_norm b Q
    rw [hb] at em en
    rw [expense,int_center,en,em,int_gain a b hq,charge]
    push_cast
    field_simp
    ring
  rw [ec,int_norm] at bound
  have high : 2*(D:ℝ)*((m:ℝ)^2*(idot a a:ℝ) + 2*(charge Q a b:ℝ)) < (U:ℝ)*m*(Q:ℝ)^2 :=
    by exact_mod_cast hi
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)) ?_
  field_simp
  linarith

#print axioms int_pair
#print axioms score_exact
#print axioms from_lower
#print axioms from_upper
end Lag
