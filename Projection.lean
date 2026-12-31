import Windows

/-!
# Projection of both profiles onto a taper

The products indexed by the two half planes partition the full
product of the autocorrelations. Orthogonal projection recovers the
required end. The remaining correlations use auxiliary rows.
-/
noncomputable section
namespace Lag.Taper
open Finset
variable {h n : ℕ} {w x y : Row}

theorem moved (hx : Cut n x) (a : ℕ) :
    ∑ s ∈ range n, x (s+a) = ∑ i ∈ range n, if a ≤ i then x i else 0 := by
  have e : (∑ i ∈ range n, if i < a then x i else 0) = ∑ i ∈ range a, x i := by
    rw [← sum_filter]
    by_cases hn : a ≤ n
    · have same : (range n).filter (fun i => i < a) = range a := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [same]
    · have same : (range n).filter (fun i => i < a) = range n := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [same]
      exact sum_subset (range_mono (by omega : n ≤ a)) fun i _ h =>
        hx i (le_of_not_gt (mt mem_range.mpr h))
  have b := telescope x hx a
  rw [sum_sub_distrib,← e] at b
  have p : ∑ i ∈ range n, x i =
      (∑ i ∈ range n, if i < a then x i else 0) +
      ∑ i ∈ range n, if a ≤ i then x i else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | omega | simp
  linarith

theorem planes (hw : Cut h w) (hx : Cut n x) :
    (∑ k ∈ range h, ∑ i ∈ range n, x i * w (k+(i+1))) +
    (∑ a ∈ range n, ∑ s ∈ range h, w s * x (a+s)) =
    (∑ i ∈ range n, x i) * (∑ s ∈ range h, w s) := by
  rw [sum_comm, sum_comm (s := range n) (t := range h)
    (f := fun (a s : ℕ) => w s*x (a+s))]
  simp only [← mul_sum,moved hx,moved hw]
  simp only [mul_sum,mul_ite,mul_zero]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  conv_rhs => rw [← mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  split_ifs <;> first | omega | ring

def left (w x : Row) (k : ℕ) : Row := fun i => x i * w (k+(i+1))
def right (w x : Row) (a : ℕ) : Row := fun s => w s * x (a+s)

theorem left_cut (hw : Cut h w) (x : Row) (k : ℕ) : Cut h (left w x k) :=
  fun i hi => by rw [left,hw _ (by omega),mul_zero]

theorem right_cut (hw : Cut h w) (x : Row) (a : ℕ) : Cut h (right w x a) :=
  fun i hi => by rw [right,hw i hi,zero_mul]

theorem product (hw : Cut h w) (hx : Cut n x) (j : ℕ) :
    (∑ k ∈ range h, ac (left w x k) j) +
    (∑ a ∈ range n, ac (right w x a) j) = ac x j * ac w j := by
  have l (k) : Cut n (left w x k) :=
    fun i hi => by rw [left,hx i hi,zero_mul]
  have f : Cut h (fun i => w i*w (i+j)) := fun i hi => by dsimp only; rw [hw i hi,zero_mul]
  have g : Cut n (fun i => x i*x (i+j)) := fun i hi => by dsimp only; rw [hx i hi,zero_mul]
  rw [hx.expand,hw.expand,← planes f g]
  simp only [(l _).expand,(right_cut hw x _).expand]
  congr 1
  · refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    rw [left,left,show k+(i+j+1)=k+(i+1)+j by omega]
    ring
  · refine sum_congr rfl fun a _ => sum_congr rfl fun s _ => ?_
    rw [right,right,add_assoc]
    ring

def endRow (w x : Row) : Row := fun i => x i * ac w (i+1)

theorem end_cut (hw : Cut h w) (x : Row) : Cut h (endRow w x) :=
  fun i hi => by rw [endRow,hw.ac_zero _ (by omega),mul_zero]

theorem project (hw : Cut h w) (x : Row) (i : ℕ) :
    ∑ k ∈ range h, w k*left w x k i = endRow w x i := by
  rw [endRow,hw.expand,mul_sum]
  apply sum_congr rfl
  intro k _
  unfold left
  ring

def residual (w x : Row) (k : ℕ) : Row := fun i => left w x k i - w k*endRow w x i

theorem res_cut (hw : Cut h w) (x : Row) (k : ℕ) : Cut h (residual w x k) :=
  (left_cut hw x k).minus ((end_cut hw x).scale (w k))

theorem pythagoras (hw : Cut h w) (nw : ac w 0 = 1) (x : Row) (j : ℕ) :
    (∑ k ∈ range h, ac (residual w x k) j) =
    (∑ k ∈ range h, ac (left w x k) j) - ac (endRow w x) j := by
  simp only [(res_cut hw x _).expand,(left_cut hw x _).expand,(end_cut hw x).expand]
  rw [sum_comm]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e (k : ℕ) : residual w x k i * residual w x k (i+j) =
      left w x k i * left w x k (i+j)
      - (w k*left w x k i)*endRow w x (i+j)
      - (w k*left w x k (i+j))*endRow w x i
      + (w k)^2*(endRow w x i * endRow w x (i+j)) := by
    unfold residual
    ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_mul,project hw,← hw.ac0,nw]
  ring

theorem scaled (hw : Cut h w) (nw : ac w 0 = 1) (hx : Cut n x) (hy : Cut n y) :
    ∃ z : Row, Cut h z ∧ ∀ j, energy (endRow w x) z j =
      energy x y j * ac w j := by
  obtain ⟨a,ha,ea⟩ := compress_sum (range h) (residual w x) (fun k _ => res_cut hw x k)
  obtain ⟨b,hb,eb⟩ := compress_sum (range n) (right w x) (fun i _ => right_cut hw x i)
  obtain ⟨c,hc,ec⟩ := compress_sum (range h) (left w y) (fun k _ => left_cut hw y k)
  obtain ⟨d,hd,ed⟩ := compress_sum (range n) (right w y) (fun i _ => right_cut hw y i)
  obtain ⟨s,hs,es⟩ := compress ha hb
  obtain ⟨t,ht,et⟩ := compress hc hd
  obtain ⟨v,hv,ev⟩ := compress hs hs
  obtain ⟨z,hz,ez⟩ := compress hv ht
  refine ⟨z,hz,fun j => ?_⟩
  rw [energy,energy,ez,ev,et,es,ea,eb,ec,ed,pythagoras hw nw]
  linarith [product hw hx j,product hw hy j]

#print axioms planes
#print axioms product
#print axioms pythagoras
#print axioms scaled
end Lag.Taper
