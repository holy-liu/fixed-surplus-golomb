import Coarsen

/-!
# A one-sided test against an arbitrary finite profile

For i shifts append a prefix of i minus ones to the end word x.
The lag score is a diagonal bonus plus the sum of the indices,
minus the inner products of these rows and of the shifted auxiliary rows.
-/
noncomputable section
namespace Lag
open Finset

def guardRow (x : Row) (a t : ℕ) : ℝ := if t < a then -1 else x (t-a)
def mass (w : Row) (h : ℕ) := ∑ i ∈ range h, w i
def center (w : Row) (h : ℕ) := ∑ i ∈ range h, (i:ℝ)*w i
def norm2 (w : Row) (h : ℕ) := ∑ i ∈ range h, (w i)^2
def mixed (h : ℕ) (w : Row) (v : ℕ → Row) : Row :=
  fun t => ∑ i ∈ range h, w i*v i t
def lagPair (h : ℕ) (w p : Row) (j : ℕ) := ∑ i ∈ range h, w i*p (i+j)
def gain (w p : Row) (h : ℕ) :=
  ∑ j ∈ range h, max 0 (lagPair h w p j)
def expense (w p : Row) (h : ℕ) :=
  center w h + (norm2 p h - 2*mass p h) + 4*gain w p h

variable {n h H a b m : ℕ} {x y w p : Row}

theorem guard_ordered (hx : Cut n x) (ab : a ≤ b) (big : n+b ≤ H) :
    ∑ i ∈ range H, guardRow x a i * guardRow x b i =
      (a:ℝ)-pre x (b-a)+ac x (b-a) := by
  let f : Row := fun i => guardRow x a i * guardRow x b i
  have s1 : ∑ i ∈ range a, f i = (a:ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by
      intro i hi
      have := mem_range.mp hi
      simp [f,guardRow,show i < a by omega,show i < b by omega])]
    simp
  have s2 : ∑ i ∈ range (b-a), f (a+i) = -pre x (b-a) := by
    unfold pre
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [f,guardRow,show a+i < b by omega]
  have s3 : ∑ i ∈ range (H-b), f (b+i) = ac x (b-a) := by
    rw [(hx.mono (show n ≤ H-b by omega)).expand]
    apply sum_congr rfl
    intro i _
    simp [f,guardRow,show ¬ b+i < a by omega,
      show b+i-a = i+(b-a) by omega,mul_comm]
  change ∑ i ∈ range H, f i = _
  have s : ∑ i ∈ range b, f i = (a:ℝ) - pre x (b-a) := by
    conv_lhs => rw [← Nat.add_sub_of_le ab,sum_range_add]
    rw [s1,s2,sub_eq_add_neg]
  conv_lhs => rw [← Nat.add_sub_of_le (show b ≤ H by omega),sum_range_add]
  rw [s,s3]

theorem guard_identity (hx : Cut n x) (ha : n+a ≤ H) (hb : n+b ≤ H) :
    (a:ℝ)+b-2*(∑ i ∈ range H, guardRow x a i*guardRow x b i) =
      (gap 0 a b : ℝ) + 2*pre x (gap 0 a b) - 2*ac x (gap 0 a b) := by
  rcases le_total a b with ab|ba
  · have e : gap 0 a b = b-a := by unfold gap; omega
    rw [guard_ordered hx ab hb,e,Nat.cast_sub ab]
    ring
  · have e : gap 0 a b = a-b := by unfold gap; omega
    rw [sum_congr rfl (fun i _ => mul_comm (guardRow x a i) (guardRow x b i)),
      guard_ordered hx ba ha,e,Nat.cast_sub ba]
    ring

theorem pair_bound (hx : Cut n x) (hy : Cut n y)
    (ha : n+a ≤ H) (hb : n+b ≤ H)
    {t : ℝ} (mp : 0 < m) (s : ∀ j, t ≤ score m x y j) :
    t*m ≤ (a:ℝ)+b+(if a=b then (m:ℝ)^2 else 0)
    - 2*(∑ i ∈ range H, guardRow x a i*guardRow x b i)
    - (∑ i ∈ range H, delayed y a i*delayed y b i) := by
  have z : gap 0 a b = 0 ↔ a=b := by unfold gap; omega
  have e := (score_test mp x y t _).mp (s (gap 0 a b))
  have u := delay_product hy 0 a b H ha hb
  simp only [Nat.add_zero] at u
  simp only [energy,z] at e
  linarith [guard_identity hx ha hb]

theorem mixed_norm (h H : ℕ) (w : Row) (v : ℕ → Row) :
    norm2 (mixed h w v) H =
      ∑ a ∈ range h, ∑ b ∈ range h, w a*w b*
        (∑ i ∈ range H, v a i*v b i) := by
  unfold norm2 mixed
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem gram_estimate (hx : Cut n x) (hy : Cut n y) (big : n+h ≤ H)
    (non : ∀ i ∈ range h, 0 ≤ w i) (mw : mass w h = 1)
    {t : ℝ} (mp : 0 < m) (s : ∀ j, t ≤ score m x y j) :
    t*m ≤ 2*center w h + (m:ℝ)^2*norm2 w h - 2*norm2 (mixed h w (guardRow x)) H := by
  have bound := sum_le_sum (s := range h) (fun a ha =>
    sum_le_sum (s := range h) fun b hb =>
      mul_le_mul_of_nonneg_left (pair_bound hx hy
        (show n+a ≤ H by have := mem_range.mp ha; omega)
        (show n+b ≤ H by have := mem_range.mp hb; omega) mp s)
        (mul_nonneg (non a ha) (non b hb)))
  have ordinary : ∑ a ∈ range h, ∑ b ∈ range h, (w a*w b)*((a:ℝ)+b) =
      2*center w h := by
    have row (a b : ℕ) : w a*w b*((a:ℝ)+b) =
      ((a:ℝ)*w a)*w b + w a*((b:ℝ)*w b) := by ring
    simp only [row,sum_add_distrib,← mul_sum,← sum_mul,
      show ∑ i ∈ range h, w i = 1 from mw,mul_one,one_mul,center,two_mul]
  have diag : (∑ a ∈ range h, ∑ b ∈ range h,
      (w a*w b)*(if a=b then (m:ℝ)^2 else 0)) = (m:ℝ)^2*norm2 w h := by
    unfold norm2
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    simp [mul_ite,ha,sq,mul_comm,mul_assoc]
  have main : (∑ a ∈ range h, ∑ b ∈ range h, w a*w b*(t*m)) = t*m := by
    simp only [← sum_mul,← mul_sum,show ∑ i ∈ range h, w i = 1 from mw,one_mul]
  have e : 0 ≤ norm2 (mixed h w (delayed y)) H :=
    sum_nonneg fun i _ => sq_nonneg _
  rw [mixed_norm] at e ⊢
  have distribute (a b c d e : ℝ) :
      a * (b+c-2*d-e) = a*b + a*c - 2*(a*d) - a*e := by ring
  rw [main] at bound
  simp only [distribute,sum_add_distrib,sum_sub_distrib,← mul_sum] at bound
  linarith

theorem pair_shift (hp : Cut h p) (hh : h ≤ H) (i : ℕ) :
    ∑ t ∈ range H, p t * delayed (fun s => 1+x s) i t =
     ∑ j ∈ range h, p (i+j)*(1+x j) := by
  let f : Row := fun t => p t * delayed (fun s => 1+x s) i t
  have e : (∑ t ∈ range H, f t) = ∑ t ∈ range h, f t := by
    symm
    refine sum_subset (range_mono hh) ?_
    intro t _ ht
    simp [f,hp t (not_lt.mp (mt mem_range.mpr ht))]
  have g : (∑ t ∈ range h, f t) = ∑ t ∈ range (i+h), f t := by
    refine sum_subset (range_mono (by omega)) ?_
    intro t _ ht
    simp [f,hp t (not_lt.mp (mt mem_range.mpr ht))]
  refine (e.trans g).trans ?_
  rw [sum_range_add, sum_eq_zero (s := range i) (by
    intro t ht
    simp [f,delayed,not_le.mpr (mem_range.mp ht)]),zero_add]
  simp [f,delayed]

theorem response (hp : Cut h p) (hh : h ≤ H) (mw : mass w h = 1) (x : Row) :
    ∑ t ∈ range H, p t*mixed h w (guardRow x) t =
    -mass p h + ∑ j ∈ range h, (1+x j)*lagPair h w p j := by
  have row (t : ℕ) : p t*mixed h w (guardRow x) t =
      -p t + ∑ i ∈ range h, w i * (p t * delayed (fun j => 1+x j) i t) := by
    have simple (i) : p t*(w i*guardRow x i t) =
        (-p t)*w i + w i*(p t * delayed (fun j => 1+x j) i t) := by
      by_cases b : i ≤ t
      · rw [guardRow,delayed, if_neg (not_lt.mpr b),if_pos b]; ring
      · rw [guardRow,delayed, if_pos (lt_of_not_ge b),if_neg b]; ring
    unfold mixed
    rw [mul_sum]
    simp only [simple,sum_add_distrib,← mul_sum, show ∑ i ∈ range h, w i = 1 from mw,mul_one]
  have eq : ∑ t ∈ range H, p t = mass p h := by
    symm
    exact sum_subset (range_mono hh) fun t _ ht => hp _ (not_lt.mp (mt mem_range.mpr ht))
  simp only [row,sum_add_distrib,sum_neg_distrib,eq]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum, pair_shift hp hh,lagPair]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intros
  ring

theorem squares (hp : Cut h p) (hh : h ≤ H) (mw : mass w h = 1) (ux : UnitRow x) :
    -norm2 (mixed h w (guardRow x)) H ≤ norm2 p h - 2*mass p h + 4*gain w p h := by
  let v := mixed h w (guardRow x)
  have inequality (i) : -(v i)^2 ≤ (p i)^2+2*(p i*v i) := by
    nlinarith [sq_nonneg (p i+v i)]
  have bound := sum_le_sum (s := range H) fun i _ => inequality i
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum] at bound
  have eq : ∑ i ∈ range H, (p i)^2 = norm2 p h := by
    symm
    apply sum_subset (range_mono hh)
    intro i _ hi
    rw [hp i (not_lt.mp (mt mem_range.mpr hi))]
    norm_num
  have est : (∑ j ∈ range h, (1+x j)*lagPair h w p j) ≤ 2*gain w p h := by
    unfold gain
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨l,r⟩ := abs_le.mp (ux i)
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 (lagPair h w p i)) (by linarith :
      0 ≤ 1+x i)).trans (mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _))
  rw [eq, response hp hh mw] at bound
  change -(∑ i ∈ range H, (v i)^2) ≤ _
  linarith

theorem window (hx : Cut n x) (hy : Cut n y) (ux : UnitRow x) (hp : Cut h p)
    (non : ∀ i ∈ range h, 0 ≤ w i) (mw : mass w h = 1)
    {t : ℝ} (mp : 0 < m) (s : ∀ j, t ≤ score m x y j) :
    t*m ≤ (m:ℝ)^2*norm2 w h+2*expense w p h := by
  have g := gram_estimate hx hy (le_refl (n+h)) non mw mp s
  have f := squares hp (Nat.le_add_left h n) mw ux
  unfold expense
  linarith

#print axioms guard_identity
#print axioms gram_estimate
#print axioms response
#print axioms window
end Lag
