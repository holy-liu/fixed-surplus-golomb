import SignedBound

/-!
# Removing the initial pairing condition from the signed upper test

When the mesh tends to zero the initial positive part has half weight.
The dilation in the resulting inequality may be any positive real.
-/
noncomputable section
namespace Lag
open Finset
variable {h m q : ℕ} {w p : Row}

/-- The trapezoidal cost, without a constraint at lag zero. -/
def halfCost (w p : Row) (h : ℕ) : ℝ :=
  expense w p h + 1/2 - 2 * posLag h w p 0

theorem half_lift (mw : mass w h = 1) (hp : Cut h p) (hq : 0 < q) :
    expense (inflate q w) (repeatRow q p) (h*q) ≤
    (q:ℝ)*halfCost w p h + (2*posLag h w p 0 - 1/2) := by
  unfold halfCost expense
  rw [inflate_center mw hq,repeat_norm,repeat_mass _ _ hq]
  linarith [inflate_gain w hp hq]

theorem at_ratio (mw : mass w h = 1) (hp : Cut h p) (hw : Cut h w)
    (non : ∀ i, 0 ≤ ac w i) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    value ≤ ((a:ℝ)^2 * norm2 w h + 2 * (b:ℝ)^2 * halfCost w p h) / (a*b) := by
  have ap : 0 < (a:ℝ) := by positivity
  have bp : 0 < (b:ℝ) := by positivity
  apply csSup_le ⟨0,zero_level⟩
  intro t ht
  obtain ⟨q,hq,hs⟩ := ht
  have qp : 0 < (q:ℝ) := by positivity
  rw [le_div_iff₀ (by positivity : (0:ℝ) < a*b)]
  let F : ℝ := t*(a*b) - ((a:ℝ)^2 * norm2 w h + 2 * (b:ℝ)^2 * halfCost w p h)
  let E := 2*(b:ℝ)*(2*posLag h w p 0-1/2)
  have cap (k : ℕ) (hk : 0 < k) : ((q:ℝ)*k)*F ≤ E := by
    have hn : 0 < q*(k*b) := by positivity
    obtain ⟨n,x,y,hx,hy,ux,s⟩ := refine_mesh hq (Nat.mul_pos hk ha) hs
    have r := signed_window (w := inflate (q*(k*b)) w) hx hy ux
      (repeat_cut hp hn) ((repeat_cut hw hn).scale _)
      (inflate_nonneg hw non hn) (inflate_mass mw hn) (Nat.mul_pos hq (Nat.mul_pos hk ha)) s
    have z := half_lift mw hp hn
    rw [inflate_norm w h hn] at r
    push_cast at r z
    have kp : 0 < (k:ℝ) := by positivity
    have id : ((q:ℝ) * (k*a))^2*(norm2 w h / (q*((k:ℝ)*b))) =
        ((q:ℝ)*k)*a^2*norm2 w h / b := by field_simp
    rw [id] at r
    unfold F E
    have d := mul_le_mul_of_nonneg_right r bp.le
    rw [add_mul,div_mul_cancel₀ _ bp.ne'] at d
    linarith [mul_le_mul_of_nonneg_right z bp.le]
  by_contra! bad
  have pos : 0 < (q:ℝ)*F := mul_pos qp (sub_pos.mpr bad)
  obtain ⟨k,lk⟩ := exists_nat_gt (max 0 (E / ((q:ℝ)*F)))
  have kp := (max_lt_iff.mp lk).1
  have d := (div_lt_iff₀ pos).mp (max_lt_iff.mp lk).2
  linarith [cap k (by exact_mod_cast kp)]

theorem half_positive : 0 < value := by
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (value_upper ?_)
  refine ⟨1,by decide,0,_,_,Cut.zeros 0,Cut.zeros 0,fun i => by simp,?_⟩
  intro j
  have e : ac (fun _ => 0) j = 0 := by rw [(Cut.zeros 0).expand]; simp
  by_cases hj : j = 0
  · subst j
    simp [score,pre,energy,e]
  · have l : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    simpa [score,pre,energy,e,hj] using l

theorem norm_strict (mw : mass w h = 1) : 0 < norm2 w h := by
  have a : ∃ i ∈ range h, w i ≠ 0 := by
    by_contra! r
    have z : mass w h = 0 := sum_eq_zero r
    linarith
  obtain ⟨i,hi,ne⟩ := a
  exact sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i,hi,sq_pos_of_ne_zero ne⟩

theorem half_rational (mw : mass w h = 1) (hp : Cut h p) (hw : Cut h w)
    (non : ∀ i, 0 ≤ ac w i) {q : ℚ} (hq : 0 < q) :
    value * (q:ℝ) ≤ (q:ℝ)^2 * norm2 w h + 2 * halfCost w p h := by
  have pos : 0 < q.num := Rat.num_pos.mpr hq
  have h := at_ratio mw hp hw non (show 0 < q.num.toNat by omega) q.den_pos
  rw [Rat.cast_def]
  have b : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have a : (0:ℝ) < q.num := by exact_mod_cast pos
  have e : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos.le
  rw [e] at h
  rw [le_div_iff₀ (by positivity)] at h
  field_simp
  linarith

theorem half_real (mw : mass w h = 1) (hp : Cut h p) (hw : Cut h w)
    (non : ∀ i, 0 ≤ ac w i) {r : ℝ} (hr : 0 < r) :
    value*r ≤ r^2*norm2 w h + 2*halfCost w p h := by
  by_contra! bad
  obtain ⟨q,a,b⟩ := exists_rat_btwn
    (max_lt hr ((div_lt_iff₀ half_positive).mpr (by linarith :
      r^2*norm2 w h + 2*halfCost w p h < r*value)))
  obtain ⟨q0,l⟩ := max_lt_iff.mp a
  have t := half_rational mw hp hw non (show 0 < q by exact_mod_cast q0)
  have u := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ q0.le b.le 2) (norm_strict mw).le
  linarith [(div_lt_iff₀ half_positive).mp l]

theorem half_product (mw : mass w h = 1) (hp : Cut h p) (hw : Cut h w)
    (non : ∀ i, 0 ≤ ac w i) :
    kappa^2 ≤ 32 * norm2 w h * halfCost w p h := by
  have a := norm_strict mw
  have v := half_positive
  have u := half_real mw hp hw non
    (show 0 < value / (2*norm2 w h) by positivity)
  field_simp at u
  unfold kappa
  linarith

#print axioms half_lift
#print axioms at_ratio
#print axioms half_real
#print axioms half_product
end Lag
