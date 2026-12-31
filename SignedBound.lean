import SignedGram

/-!
# Lifting a signed integer certificate to all profiles

Nonnegative autocorrelations persist at every finer integer rate.
The anchor inequality absorbs the first-cell error.
-/
noncomputable section
namespace Lag
open Finset
variable {h m q : ℕ} {w p : Row}

theorem inflate_nonneg (hw : Cut h w) (non : ∀ i, 0 ≤ ac w i) (hq : 0 < q)
    (d : ℕ) : 0 ≤ ac (inflate q w) d := by
  have pos (j : ℕ) : 0 ≤ lagPair h w w j := by
    rw [lagPair,← hw.expand]
    exact non j
  have hq' : 0 < (q:ℝ) := by positivity
  have hr := Nat.mod_lt d hq
  have sub : (0:ℝ) ≤ q-(d%q:ℕ) := sub_nonneg.mpr (by exact_mod_cast hr.le)
  have interp := lag_interpolation h w w (d/q) hr
  rw [Nat.div_add_mod' d q] at interp
  have b : 0 ≤ lagPair (h*q) (inflate q w) (repeatRow q w) d := by
    rw [interp]
    exact div_nonneg (add_nonneg (mul_nonneg sub (pos _))
      (mul_nonneg (by positivity) (pos _))) hq'.le
  have a := mul_nonneg (by positivity : (0:ℝ) ≤ 1/q) b
  rw [inflate,((repeat_cut hw hq).scale (1/q)).expand]
  simp only [lagPair,mul_sum,inflate,scale] at a
  simpa only [scale,mul_left_comm,mul_comm,mul_assoc] using a

theorem signed_dual (mp : 0 < m) (mw : mass w h = 1) (hp : Cut h p)
    (hw : Cut h w) (non : ∀ i, 0 ≤ ac w i) (anchor : 1 ≤ 4*posLag h w p 0) :
    value ≤ (m:ℝ)*norm2 w h+2*expense w p h/m := by
  have mn : 0 < (m:ℝ) := by positivity
  apply csSup_le ⟨0,zero_level⟩
  intro t ht
  obtain ⟨q,hq,hs⟩ := ht
  have r := refine_mesh hq mp hs
  rw [Nat.mul_comm q m] at r
  obtain ⟨n,x,y,hx,hy,ux,s⟩ := r
  have b := signed_window (w := inflate q w) hx hy ux (repeat_cut hp hq) ((repeat_cut hw hq).scale _)
    (inflate_nonneg hw non hq) (inflate_mass mw hq)
    (Nat.mul_pos mp hq) s
  rw [Nat.cast_mul, inflate_norm w h hq] at b
  have qp : 0 < (q:ℝ) := by positivity
  have re : ((m:ℝ)*q)^2*(norm2 w h/q) = (m:ℝ)^2*norm2 w h*q := by field_simp
  rw [re] at b
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ mn]
  apply le_of_mul_le_mul_right _ qp
  linarith [inflate_expense mw hp hq anchor]

theorem from_signed {a b : List ℤ} {m : ℕ} {Q U D : ℤ}
    (hm : 0 < m) (hq : 0 < Q) (hd : 0 < D)
    (sum : a.sum = Q) (hb : b.length = a.length)
    (ha : ∀ i < a.length, 0 ≤ izero a a i)
    (anchor : Q^2 ≤ 4*idot a b)
    (hi : 2*D*((m:ℤ)^2*idot a a + 2*charge Q a b) < U*m*Q^2) :
    kappa < (U:ℝ)/D := by
  have mp : 0 < (m:ℝ) := by positivity
  have qp : 0 < (Q:ℝ) := by positivity
  have dp : 0 < (D:ℝ) := by positivity
  have mw : mass (realRow Q a) a.length = 1 := by
    rw [int_mass,sum,div_self qp.ne']
  have non (i) : 0 ≤ ac (realRow Q a) i := by
    by_cases h : i < a.length
    · rw [int_ac]
      exact div_nonneg (by exact_mod_cast ha i h) (sq_nonneg _)
    · rw [(int_cut Q a).ac_zero i (Nat.le_of_not_gt h)]
  have h0 : 1 ≤ 4*posLag a.length (realRow Q a) (realRow Q b) 0 := by
    have x : (Q:ℝ)^2 ≤ 4*(idot a b:ℝ) := by exact_mod_cast anchor
    unfold posLag
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    rw [int_pair,izero,List.drop_zero]
    field_simp
    linarith
  have bound := signed_dual hm mw ((int_cut Q b).mono hb.le) (int_cut Q a) non h0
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

#print axioms inflate_nonneg
#print axioms signed_dual
#print axioms from_signed
end Lag
