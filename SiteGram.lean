import SignedGram
import Exact

/-!
# Signed tests for a single finite ruler

All shifts of the same mark indicator are averaged. Nonnegative
autocorrelations suffice even with signed averaging coefficients.
The length H of the testing vector need only accommodate the shifts.
-/
noncomputable section
namespace Site
open Finset Lag Exact

def marks (A : Finset ℕ) : Row := fun i => if i ∈ A then 1 else 0

variable {A : Finset ℕ} {b g N h H : ℕ} {w x p : Row}

theorem support (hA : A ⊆ range N) : Cut N (marks A) := by
  intro i hi
  exact if_neg (fun a => (not_lt.mpr hi) (mem_range.mp (hA a)))

theorem pairs (hA : A ⊆ range N) (j : ℕ) :
    ac (marks A) j = ((hits A j).card:ℝ) := by
  have e : ∀ i, marks A i * marks A (i+j) = if i ∈ hits A j then (1:ℝ) else 0 := by
    intro i
    by_cases v : i ∈ A <;> simp [marks,hits,v]
  have h : (range N).filter (fun i => i ∈ hits A j) = hits A j := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,
      fun hi => mem_filter.mpr ⟨hA (mem_filter.mp hi).1, hi⟩⟩
  rw [(support hA).expand]
  simp only [e,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]

theorem mark_mass (hA : A ⊆ range N) (big : N+h ≤ H+1)
    (mw : mass w h = 1) :
    mass (mixed h w (delayed (marks A))) H = A.card := by
  have eq (a) (ha : a ∈ range h) :
      ∑ i ∈ range H, delayed (marks A) a i = (A.card:ℝ) := by
    have hg : N+a ≤ H := by have := mem_range.mp ha; omega
    have e := delay_product (support hA) 0 a a H hg hg
    have f (i) : delayed (marks A) a i * delayed (marks A) a (i+0) =
        delayed (marks A) a i := by
      simp [delayed,marks]
      split_ifs <;> simp
    simp only [f,show gap 0 a a = 0 by simp [gap],pairs hA] at e
    simpa [hits] using e
  unfold mass mixed
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl (g := fun a => w a*(A.card:ℝ))
    (fun a ha => congrArg (w a * ·) (eq a ha)),← sum_mul,
    show ∑ i ∈ range h, w i = 1 from mw,one_mul]

theorem weight_bound (hx : Cut N x) (big : N+h ≤ H+1)
    (hw : Cut h w) (non : ∀ j, 0 ≤ ac w j) (mw : mass w h = 1)
    {u v : ℝ} (ht : ∀ j, ac x j ≤ u + if j=0 then v else 0) :
    norm2 (mixed h w (delayed x)) H ≤ u + v * norm2 w h := by
  let d : Row := fun j => u + (if j=0 then v else 0) - ac x j
  have raw := lag_nonneg hw non (r := d) (fun j => sub_nonneg.mpr (ht j))
  have e (i) (hi : i ∈ range h) (j) (hj : j ∈ range h) :
      w i*w j*d (gap 0 i j) =
      w i*w j*u + w i*w j*(if i=j then v else 0) -
        w i*w j*(∑ s ∈ range H, delayed x i s * delayed x j s) := by
    have l := mem_range.mp hi
    have r := mem_range.mp hj
    have he := delay_product hx 0 i j H (by omega) (by omega)
    simp only [Nat.add_zero] at he
    rw [he]
    unfold d
    simp only [show gap 0 i j = 0 ↔ i=j by unfold gap; omega]
    ring
  have diag : (∑ i ∈ range h, ∑ j ∈ range h,
      w i*w j*(if i=j then v else 0)) = v*norm2 w h := by
    unfold norm2
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    simp [mul_ite,hi,sq,mul_comm]
  have st : ∑ i ∈ range h, ∑ j ∈ range h, w i*w j*u = u := by
    simp only [← sum_mul,← mul_sum,show ∑ i ∈ range h, w i = 1 from mw,one_mul]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => e i hi j hj))] at raw
  simp only [sum_sub_distrib,sum_add_distrib,st,diag] at raw
  rw [mixed_norm]
  exact sub_nonneg.mp raw

theorem pair_mix (hx : Cut N x) (big : N+h ≤ H+1) (w p : Row) :
    (∑ t ∈ range H, p t * mixed h w (delayed x) t) =
      ∑ j ∈ range N, x j * lagPair h w p j := by
  have aux (i) (hi : i ∈ range h) :
      ∑ t ∈ range H, p t * delayed x i t = ∑ j ∈ range N, p (i+j) * x j := by
    have nh : i+N ≤ H := by have := mem_range.mp hi; omega
    have ext : ∑ t ∈ range (i+N), p t * delayed x i t =
        ∑ t ∈ range H, p t * delayed x i t := by
      refine sum_subset (range_mono nh) ?_
      intro t _ ht
      have ge := not_lt.mp (mt mem_range.mpr ht)
      rw [delayed,if_pos (by omega),hx _ (by omega),mul_zero]
    rw [← ext,sum_range_add,sum_eq_zero (s := range i) (by
      intro t ht
      rw [delayed,if_neg (not_le.mpr (mem_range.mp ht)),mul_zero]),zero_add]
    simp [delayed]
  unfold mixed lagPair
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [mul_left_comm (p _) (w i),mul_left_comm (x _) (w i),← mul_sum,aux i hi]
  simp only [mul_comm]

def budget (N b h H : ℕ) (w p : Row) : ℝ :=
  (H:ℝ) - 4*b + 4*b*norm2 w h + norm2 p H - 2*mass p H +
  4*∑ j ∈ range N, max 0 (lagPair h w p j)

theorem test {n : ℕ} (f : Fits b n) (big : n+1+h ≤ H+1)
    (hw : Cut h w) (non : ∀ j, 0 ≤ ac w j) (mw : mass w h = 1) (p : Row) :
    0 ≤ budget (n+1) b h H w p := by
  obtain ⟨g,A,_,ha,hA,ht⟩ := f
  let Y := mixed h w (delayed (marks A))
  have est : norm2 Y H ≤ (g:ℝ) + b * norm2 w h := by
    refine weight_bound (support hA) big hw non mw ?_
    intro j
    rw [pairs hA]
    by_cases l : j=0
    · subst j
      simp [hits,ha]
    · rw [if_neg l,add_zero]
      exact_mod_cast ht j (Nat.pos_of_ne_zero l)
  have le : (∑ i ∈ range H, p i*Y i) ≤
      ∑ j ∈ range (n+1), max 0 (lagPair h w p j) := by
    unfold Y
    rw [pair_mix (support hA) big]
    apply sum_le_sum
    intro j _
    unfold marks
    split
    · simpa only [one_mul] using (le_max_right 0 (lagPair h w p j))
    · simpa only [zero_mul] using (le_max_left 0 (lagPair h w p j))
  have total : mass Y H = (g:ℝ)+b := by
    rw [show mass Y H = (A.card:ℝ) from mark_mass hA big mw, ha, Nat.cast_add]
  have pos : 0 ≤ ∑ i ∈ range H, (1 - 4*Y i + 4*(Y i)^2 +
      (p i)^2 - 2*p i + 4*(p i*Y i)) := by
    apply sum_nonneg
    intro i _
    nlinarith [sq_nonneg (1-p i-2*Y i)]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one,← mul_sum] at pos
  unfold norm2 at est
  unfold mass at total
  unfold budget norm2 mass
  linarith

#print axioms test
end Site
