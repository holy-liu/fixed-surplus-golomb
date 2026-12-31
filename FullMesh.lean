import Sharp

/-!
# Equivalence with the finite profiles of arbitrary positive real mesh

The rate r is the reciprocal of the width in Limit.pdf. Clear asymmetric
ends by taking their mean and adding a variance term. A real rate is
compared to integer rates by refinement followed by rounding up.
-/
noncomputable section
namespace Lag
open Finset

theorem rescale {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (x y : Row) (j : ℕ) :
    score r x y j * r ≤ score s x y j * s := by
  have hs := hr.trans_le hrs
  unfold score
  rw [add_mul,add_mul,div_mul_cancel₀ _ hr.ne',div_mul_cancel₀ _ hs.ne']
  split
  · nlinarith
  · simp

theorem real_upper {x y : Row} {n : ℕ} {r t : ℝ} (hr : 0 < r) (hx : Cut n x)
    (hy : Cut n y) (ux : UnitRow x) (ok : ∀ j, t ≤ score r x y j) : t ≤ value := by
  by_contra! bad
  have pos : 0 < (t-value)*r := mul_pos (sub_pos.mpr bad) hr
  obtain ⟨k,hk⟩ := exists_nat_gt (value / ((t-value)*r))
  have hp : 0 < (k:ℝ) := lt_of_le_of_lt (div_nonneg value_nonneg pos.le) hk
  have kp : 0 < k := by exact_mod_cast hp
  rw [div_lt_iff₀ pos] at hk
  let p := ⌈r*k⌉₊
  have lp : r*k ≤ (p:ℝ) := Nat.le_ceil _
  have up : (p:ℝ) < r*k+1 := Nat.ceil_lt_add_one (by positivity)
  have rp := mul_pos hr hp
  have pp := rp.trans_le lp
  have pn : 0 < p := by exact_mod_cast pp
  obtain ⟨v,hv,ev⟩ := interpolate kp hr hx hy
  have member : t*(r*k)/p ∈ feasibleLevels := by
    refine ⟨p,pn,n*k+k,repeatRow k x,v,(repeat_cut hx kp).mono (by omega),hv,fun i => ux _,?_⟩
    intro i
    rw [div_le_iff₀ pp]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ rp.le) (rescale rp lp _ _ _)
    obtain ⟨j,l,hl,e⟩ : ∃ j l, l < k ∧ i = j*k+l :=
      ⟨i/k,i%k,Nat.mod_lt i kp,(Nat.div_add_mod' i k).symm⟩
    rw [e,ev _ _ hl,le_div_iff₀ hp]
    have non : 0 ≤ (k:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hl.le)
    linarith [mul_le_mul_of_nonneg_left (ok j) non,
      mul_le_mul_of_nonneg_left (ok (j+1)) (Nat.cast_nonneg (α := ℝ) l)]
  have e := (div_le_iff₀ pp).mp (value_upper member)
  linarith [mul_le_mul_of_nonneg_left up.le value_nonneg]

def generalScore {ι : Type} (s : Finset ι) (r : ℝ) (f g : Row) (v : ι → Row) (j : ℕ) :=
  ((j:ℝ)+pre f j+pre g j-(ac f j+ac g j+∑ i ∈ s, ac (v i) j))/r +
    if j = 0 then r else 0

def allLevels := {t : ℝ | ∃ (r : ℝ) (n l : ℕ) (f g : Row) (v : ℕ → Row),
  0 < r ∧ Cut n f ∧ Cut n g ∧ UnitRow f ∧ UnitRow g ∧
  (∀ i ∈ range l, Cut n (v i)) ∧ ∀ j, t ≤ generalScore (range l) r f g v j}

theorem symmetrize {ι : Type} {s : Finset ι} {f g : Row} {v : ι → Row} {n : ℕ}
    (hf : Cut n f) (hg : Cut n g) (uf : UnitRow f) (ug : UnitRow g)
    (hv : ∀ i ∈ s, Cut n (v i)) (r : ℝ) :
    ∃ x y : Row, Cut n x ∧ Cut n y ∧ UnitRow x ∧
      ∀ j, score r x y j = generalScore s r f g v j := by
  let x := scale (1/2) (fun i => f i+g i)
  let d := fun i => f i-g i
  have hx : Cut n x := (hf.plus hg).scale _
  have hd : Cut n d := hf.minus hg
  have ux : UnitRow x := by
    intro i
    change |1/(2:ℝ)*(f i+g i)| ≤ _
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (uf i)).1,(abs_le.mp (uf i)).2,
      (abs_le.mp (ug i)).1,(abs_le.mp (ug i)).2]
  obtain ⟨u,hu,eu⟩ := compress_sum s v hv
  obtain ⟨y,hy,ey⟩ := compress (hd.scale (Real.sqrt (1/2))) hu
  refine ⟨x,y,hx,hy,ux,fun j => ?_⟩
  have l : 2*pre x j = pre f j+pre g j := by
    simp only [x,pre,scale,← mul_sum,sum_add_distrib]
    ring
  have e : 2*ac x j+(1/2)*ac d j = ac f j + ac g j := by
    rw [hx.expand,hd.expand,hf.expand,hg.expand,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold x scale d
    ring
  unfold score energy generalScore
  rw [l,ey,hd.scale_ac,Real.sq_sqrt (by norm_num),eu]
  rw [← e]
  ring

theorem full_value : sSup allLevels = value := by
  have sub : feasibleLevels ⊆ allLevels := by
    rintro t ⟨m,hm,n,x,y,hx,hy,ux,h⟩
    refine ⟨m,n,1,x,x,(fun _ => y),by positivity,hx,hx,ux,ux,fun _ _ => hy,?_⟩
    intro j
    refine (h j).trans (le_of_eq ?_)
    simp only [score,energy,generalScore,sum_range_one]
    ring
  have boundAll (t : ℝ) (ht : t ∈ allLevels) : t ≤ value := by
    obtain ⟨r,n,l,f,g,v,hr,hf,hg,uf,ug,hv,h⟩ := ht
    obtain ⟨x,y,hx,hy,ux,e⟩ := symmetrize hf hg uf ug hv r
    exact real_upper hr hx hy ux (fun j => by rw [e]; exact h j)
  exact le_antisymm (csSup_le ⟨0,sub zero_level⟩ (fun t ht => boundAll t ht))
    (csSup_le_csSup ⟨value,fun t ht => boundAll t ht⟩ ⟨0,zero_level⟩ sub)

theorem full_series :
    2*sSup allLevels = ProfileSeries.approx 0 + ∑' n, ProfileSeries.term n := by
  rw [full_value]
  exact integral_series.2

#print axioms real_upper
#print axioms symmetrize
#print axioms full_value
#print axioms full_series
end Lag
