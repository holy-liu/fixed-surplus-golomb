import ExactBounds

/-!
# An upper certificate with a signed row

The coefficients need only have nonnegative autocorrelations, since
the weighted score depends on each pair of indices through their gap.
-/
noncomputable section
namespace Lag
open Finset
variable {n h H m q : ℕ} {x y w p : Row}

theorem lag_nonneg (hw : Cut h w) (non : ∀ j, 0 ≤ ac w j)
    {r : Row} (hr : ∀ j, 0 ≤ r j) :
    0 ≤ ∑ a ∈ range h, ∑ b ∈ range h, w a*w b*r (gap 0 a b) := by
  let v : Row := fun j => if j=0 then r j/2 else r j
  have pos (j) : 0 ≤ v j := by
    unfold v
    split <;> linarith [hr j]
  have shift (i) : ∑ t ∈ range h, w t * delayed v i t =
      ∑ j ∈ range h, w (i+j) * v j := by
    simpa [show (fun j => 1+(v j-1)) = v by funext j; ring] using pair_shift (x := fun j => v j-1) hw (le_refl h) i
  let F (a b : ℕ) := w a * (w b * delayed v a b)
  have separate (a b) : w a*w b*r (gap 0 a b) = F a b + F b a := by
    rcases lt_trichotomy a b with lt|eq|gt
    · simp only [F,delayed,if_pos lt.le,if_neg (not_le.mpr lt),v,
        if_neg (show b-a ≠ 0 by omega),show gap 0 a b = b-a by unfold gap; omega]
      ring
    · subst b
      simp [F,delayed,v,gap]
      ring
    · simp only [F,delayed,if_pos gt.le,if_neg (not_le.mpr gt),v,
        if_neg (show a-b ≠ 0 by omega), show gap 0 a b = a-b by unfold gap; omega]
      ring
  have oneway : 0 ≤ ∑ a ∈ range h, ∑ b ∈ range h, F a b := by
    have e (a) : ∑ b ∈ range h, F a b =
        ∑ j ∈ range h, (w a*w (a+j))*v j := by
      unfold F
      rw [← mul_sum, shift, mul_sum]
      simp only [mul_assoc]
    simp only [e]
    rw [sum_comm]
    apply sum_nonneg
    intro j _
    rw [← sum_mul,← hw.expand]
    exact mul_nonneg (non j) (pos _)
  simp only [separate,sum_add_distrib]
  apply add_nonneg oneway
  rw [sum_comm]
  exact oneway

theorem signed_gram (hx : Cut n x) (hy : Cut n y) (big : n+h ≤ H)
    (hw : Cut h w) (non : ∀ i, 0 ≤ ac w i) (mw : mass w h = 1)
    {t : ℝ} (mp : 0 < m) (s : ∀ j, t ≤ score m x y j) :
    t*m ≤ 2*center w h + (m:ℝ)^2*norm2 w h - 2*norm2 (mixed h w (guardRow x)) H := by
  let r : Row := fun j => (j:ℝ)+2*pre x j-t*m+(if j=0 then (m:ℝ)^2 else 0)-energy x y j
  have pos (j) : 0 ≤ r j := sub_nonneg.mpr ((score_test mp x y t j).mp (s j))
  let cost (a b : ℕ) := (a:ℝ)+b+(if a=b then (m:ℝ)^2 else 0)
    - 2*(∑ i ∈ range H, guardRow x a i*guardRow x b i)
    - (∑ i ∈ range H, delayed y a i*delayed y b i)
  have raw (a) (ha : a ∈ range h) (b) (hb : b ∈ range h) :
      w a*w b*r (gap 0 a b) = w a*w b*cost a b - w a*w b*(t*m) := by
    have ha' : n+a ≤ H := by have := mem_range.mp ha; omega
    have hb' : n+b ≤ H := by have := mem_range.mp hb; omega
    have e := delay_product hy 0 a b H ha' hb'
    simp only [Nat.add_zero] at e
    rw [← mul_sub]
    congr 1
    simp only [r,cost,e,energy,show gap 0 a b = 0 ↔ a=b by unfold gap; omega]
    linarith [guard_identity hx ha' hb']
  have bound := lag_nonneg hw non pos
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => raw a ha b hb))] at bound
  simp only [sum_sub_distrib] at bound
  rw [sub_nonneg] at bound
  unfold cost at bound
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

theorem signed_window (hx : Cut n x) (hy : Cut n y) (ux : UnitRow x) (hp : Cut h p)
    (hw : Cut h w) (non : ∀ i, 0 ≤ ac w i) (mw : mass w h = 1)
    {t : ℝ} (mp : 0 < m) (s : ∀ j, t ≤ score m x y j) :
    t*m ≤ (m:ℝ)^2*norm2 w h+2*expense w p h := by
  have g := signed_gram hx hy (le_refl (n+h)) hw non mw mp s
  have f := squares hp (Nat.le_add_left h n) mw ux
  unfold expense
  linarith


#print axioms lag_nonneg
#print axioms signed_gram
#print axioms signed_window
end Lag
