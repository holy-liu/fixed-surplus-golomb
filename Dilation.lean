import RowDual
import Sharp

/-!
# A finite dual inequality for the unrestricted supremum

At any positive integer rate a one-sided window of mass one and its
test vector give an upper bound for all real mesh profiles. The
inequality at lag zero controls the discrete boundary term.
-/
noncomputable section
namespace Lag
open Finset
variable {h m q : ℕ} {w p : Row}

def inflate (q : ℕ) (w : Row) := scale (1/q) (repeatRow q w)
def posLag (h : ℕ) (w p : Row) (j : ℕ) := max 0 (lagPair h w p j)

theorem repeat_mass (p : Row) (h : ℕ) (hq : 0 < q) :
    mass (repeatRow q p) (h*q) = (q:ℝ) * mass p h := by
  simpa [pre,mass] using repeat_pre p h (r := 0) hq

theorem repeat_norm (p : Row) (h : ℕ) (q : ℕ) :
    norm2 (repeatRow q p) (h*q) = (q:ℝ)*norm2 p h := by
  unfold norm2
  rw [rectangles,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_congr rfl (g := fun _ => p i ^2) (fun a ha => by rw [repeat_eval p (mem_range.mp ha)])]
  simp

theorem inflate_mass (mw : mass w h = 1) (hq : 0 < q) :
    mass (inflate q w) (h*q) = 1 := by
  have qp : 0 < (q:ℝ) := by positivity
  calc
    _ = 1/(q:ℝ)*mass (repeatRow q w) (h*q) := by
      unfold mass inflate scale
      rw [mul_sum]
    _ = _ := by rw [repeat_mass _ _ hq,mw]; field_simp

theorem inflate_norm (w : Row) (h : ℕ) (hq : 0 < q) :
    norm2 (inflate q w) (h*q) = norm2 w h/q := by
  have qp : 0 < (q:ℝ) := by positivity
  calc
    _ = (1/(q:ℝ))^2 * norm2 (repeatRow q w) (h*q) := by
      simp only [inflate,scale,norm2,mul_pow,mul_sum]
    _ = _ := by rw [repeat_norm]; field_simp

theorem sum_linear (q : ℕ) :
    ∑ i ∈ range q, (i:ℝ) = q*((q:ℝ)-1)/2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

theorem inflate_center (mw : mass w h = 1) (hq : 0 < q) :
    center (inflate q w) (h*q) = (q:ℝ)*center w h + ((q:ℝ)-1)/2 := by
  have qp : 0 < (q:ℝ) := by positivity
  have step (i) (a) (ha : a ∈ range q) :
      ((i*q+a:ℕ):ℝ)*inflate q w (i*q+a) =
      (i:ℝ)*w i + (a:ℝ)*(w i/q) := by
    rw [inflate,scale,repeat_eval w (mem_range.mp ha),Nat.cast_add,Nat.cast_mul]
    field_simp
  have total (i) :
      (∑ a ∈ range q, ((i*q+a:ℕ):ℝ)*inflate q w (i*q+a)) =
       (q:ℝ)*((i:ℝ)*w i)+((q:ℝ)-1)/2*w i := by
    rw [sum_congr rfl (step i),sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      ← sum_mul,sum_linear]
    field_simp
  unfold center
  rw [rectangles]
  simp only [total,sum_add_distrib,← mul_sum,show ∑ i ∈ range h, w i = 1 from mw,mul_one]

theorem lag_interpolation (h : ℕ) (w p : Row) (j : ℕ) {r : ℕ} (hr : r < q) :
    lagPair (h*q) (inflate q w) (repeatRow q p) (j*q+r) =
      (((q:ℝ)-r)*lagPair h w p j + (r:ℝ)*lagPair h w p (j+1))/q := by
  unfold lagPair
  rw [rectangles,mul_sum,mul_sum,← sum_add_distrib]
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  let f : Row := fun a => inflate q w (i*q+a)*repeatRow q p (i*q+a+(j*q+r))
  have e : (∑ a ∈ range q, f a) =
      (∑ a ∈ range (q-r), f a) + ∑ a ∈ range r, f (q-r+a) := by
    rw [← sum_range_add,Nat.sub_add_cancel hr.le]
  have s1 (a) (ha : a ∈ range (q-r)) : f a = 1/(q:ℝ)*w i*p (i+j) := by
    have := mem_range.mp ha
    unfold f inflate scale
    rw [repeat_eval w (show a < q by omega),show i*q+a+(j*q+r) =
      (i+j)*q+(a+r) by ring,repeat_eval p (show a+r < q by omega)]
  have s2 (a) (ha : a ∈ range r) : f (q-r+a) = 1/(q:ℝ)*w i*p (i+(j+1)) := by
    have := mem_range.mp ha
    unfold f inflate scale
    rw [repeat_eval w (show q-r+a < q by omega),
      show i*q+(q-r+a)+(j*q+r) = (i+(j+1))*q+a by
        rw [Nat.add_mul,Nat.add_mul,one_mul]; omega,
      repeat_eval p (show a < q by omega)]
  refine e.trans ?_
  rw [sum_congr rfl s1,sum_congr rfl s2]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hr.le,div_eq_mul_inv]
  ring

theorem cell_gain (h : ℕ) (w p : Row) (j : ℕ) (hq : 0 < q) :
    ∑ r ∈ range q, posLag (h*q) (inflate q w) (repeatRow q p) (j*q+r) ≤
      (q:ℝ)*posLag h w p j + ((q:ℝ)-1)/2*(posLag h w p (j+1) - posLag h w p j) := by
  have qp : 0 < (q:ℝ) := by positivity
  calc
    _ ≤ ∑ r ∈ range q, (posLag h w p j +
         (r:ℝ)*((posLag h w p (j+1) - posLag h w p j)/q)) := by
      apply sum_le_sum
      intro r hr
      have small : (r:ℝ) ≤ q := by exact_mod_cast (mem_range.mp hr).le
      have non := sub_nonneg.mpr small
      have rp := Nat.cast_nonneg (α := ℝ) r
      have combine (u v : ℝ) :
          (((q:ℝ)-r)*u+(r:ℝ)*v)/q = u+(r:ℝ)*((v-u)/q) := by field_simp; ring
      unfold posLag
      rw [lag_interpolation h w p j (mem_range.mp hr),← combine]
      refine max_le (div_nonneg (add_nonneg (mul_nonneg non (le_max_left _ _))
        (mul_nonneg rp (le_max_left _ _))) qp.le) ?_
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) non)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) rp)) qp.le
    _ = _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,sum_linear]
      field_simp

theorem inflate_gain (w : Row) (hp : Cut h p) (hq : 0 < q) :
    gain (inflate q w) (repeatRow q p) (h*q) ≤
      (q:ℝ)*gain w p h - ((q:ℝ)-1)/2*posLag h w p 0 := by
  have zero : posLag h w p h = 0 := by
    have l : lagPair h w p h = 0 := by
      exact sum_eq_zero fun i _ => by rw [hp (i+h) (by omega),mul_zero]
    rw [posLag,l,max_self]
  have b := sum_le_sum (s := range h) fun j _ => cell_gain h w p j hq
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub,zero] at b
  change (∑ i ∈ range (h*q), posLag (h*q) (inflate q w) (repeatRow q p) i) ≤
    (q:ℝ)*(∑ j ∈ range h, posLag h w p j) - _
  rw [rectangles]
  linarith

theorem inflate_expense (mw : mass w h = 1) (hp : Cut h p) (hq : 0 < q)
    (anchor : 1 ≤ 4*posLag h w p 0) :
    expense (inflate q w) (repeatRow q p) (h*q) ≤ (q:ℝ)*expense w p h := by
  unfold expense
  rw [inflate_center mw hq,repeat_norm,repeat_mass _ _ hq]
  have u : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hq)
  linarith [inflate_gain w hp hq, mul_le_mul_of_nonneg_left anchor u]

theorem dual (mp : 0 < m) (mw : mass w h = 1) (hp : Cut h p)
    (non : ∀ i ∈ range h, 0 ≤ w i) (anchor : 1 ≤ 4*posLag h w p 0) :
    value ≤ (m:ℝ)*norm2 w h+2*expense w p h/m := by
  have mn : 0 < (m:ℝ) := by positivity
  apply csSup_le ⟨0,zero_level⟩
  intro t ht
  obtain ⟨q,hq,hs⟩ := ht
  have r := refine_mesh hq mp hs
  rw [Nat.mul_comm q m] at r
  obtain ⟨n,x,y,hx,hy,ux,s⟩ := r
  have nn (i) (hi : i ∈ range (h*q)) : 0 ≤ inflate q w i := by
    have ih := (Nat.div_lt_iff_lt_mul hq).mpr (mem_range.mp hi)
    exact mul_nonneg (by positivity : 0 ≤ 1/(q:ℝ)) (non _ (mem_range.mpr ih))
  have b := window hx hy ux (repeat_cut hp hq) nn (inflate_mass mw hq)
    (Nat.mul_pos mp hq) s
  rw [Nat.cast_mul, inflate_norm w h hq] at b
  have qp : 0 < (q:ℝ) := by positivity
  have re : ((m:ℝ)*q)^2*(norm2 w h/q) = (m:ℝ)^2*norm2 w h*q := by field_simp
  rw [re] at b
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ mn]
  apply le_of_mul_le_mul_right _ qp
  linarith [inflate_expense mw hp hq anchor]

#print axioms lag_interpolation
#print axioms inflate_gain
#print axioms inflate_expense
#print axioms dual
end Lag
