import Coarsen
import Sharp

/-!
# Retaining a partial first cell with its relative weight

For a finite end x with |x 0| ≤ p, retain the first cell with
weight p after dividing that cell by p. For the complementary
weight discard it. Only the zero-lag energy can increase.
-/
noncomputable section
namespace Lag
open Finset
variable {n q a j : ℕ} {x y f g : Row} {p : ℝ}

def mix (p : ℝ) (f g : Row) : Row := fun i => p*f i + (1-p)*g i
def boost (p : ℝ) (x : Row) : Row := fun i => if i = 0 then x i / p else x i

theorem cutMix (p : ℝ) (hf : Cut n f) (hg : Cut n g) :
    Cut n (mix p f g) := fun i hi => by simp [mix,hf i hi,hg i hi]

theorem unitMix (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : UnitRow f) (hg : UnitRow g) :
    UnitRow (mix p f g) := by
  intro i
  obtain ⟨a,b⟩ := abs_le.mp (hf i)
  obtain ⟨d,e⟩ := abs_le.mp (hg i)
  rw [abs_le,mix]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hp')]

theorem mix_pre (p : ℝ) (f g : Row) (j) :
    pre (mix p f g) j = p*pre f j + (1-p)*pre g j := by
  simp [pre,mix,sum_add_distrib,← mul_sum]

theorem mix_ac (p : ℝ) (hf : Cut n f) (hg : Cut n g) (j : ℕ) :
    ac (mix p f g) j + p*(1-p)*ac (fun i => f i-g i) j =
    p*ac f j+(1-p)*ac g j := by
  rw [(cutMix p hf hg).expand,(hf.minus hg).expand,hf.expand,hg.expand]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold mix
  ring

theorem mixed_end (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : Cut n f) (hg : Cut n g)
    (hy : Cut n y) : ∃ v, Cut n v ∧ ∀ j,
    energy (mix p f g) v j = 2*(p*ac f j+(1-p)*ac g j)+ac y j := by
  have non : 0 ≤ 2*(p*(1-p)) := by have := sub_nonneg.mpr hp'; positivity
  obtain ⟨v,hv,eq⟩ := compress ((hf.minus hg).scale (Real.sqrt (2*(p*(1-p))))) hy
  refine ⟨v,hv,fun j => ?_⟩
  rw [energy,eq,(hf.minus hg).scale_ac,Real.sq_sqrt non]
  linarith [mix_ac p hf hg j]

theorem boost_cut (p : ℝ) (hx : Cut n x) : Cut n (boost p x) := fun i hi => by
  simp [boost,hx i hi]

theorem boost_unit (hp : 0 < p) (ux : UnitRow x) (u0 : |x 0| ≤ p) :
    UnitRow (boost p x) := by
  intro i
  by_cases h : i = 0
  · subst i
    rw [boost,if_pos rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact u0
  rw [boost,if_neg h]
  exact ux i

theorem boosted_pre (hp : 0 < p) (x : Row) (hj : 0 < j) :
    pre (mix p (boost p x) (tail 1 x)) j = pre x j + (1-p)*x j := by
  have t : pre (tail 1 x) j + x 0 = pre x j + x j := by
    have e := sum_range_succ' x j
    rw [sum_range_succ] at e
    simpa [pre,tail,Nat.add_comm] using e.symm
  have b : pre (boost p x) j = pre x j - x 0 + x 0 / p := by
    cases j with
    | zero => omega
    | succ j =>
      unfold pre
      rw [sum_range_succ',sum_range_succ']
      simp [boost]
  rw [mix_pre,b]
  have u : pre (tail 1 x) j = pre x j + x j - x 0 := by linarith
  rw [u]
  field_simp
  ring

theorem boosted_ac (hp : 0 < p) (hx : Cut n x) (j : ℕ) :
    p*ac (boost p x) j+(1-p)*ac (tail 1 x) j =
    ac x j + if j=0 then (x 0)^2*(1/p-1) else 0 := by
  have t : tail 1 (boost p x) = tail 1 x := by
    funext i
    simp [tail,boost]
  have b := (boost_cut p hx).tail_total 1 j
  rw [t] at b
  have c := hx.tail_total 1 j
  simp only [sum_range_one,Nat.zero_add] at b c
  have ini : boost p x 0 = x 0 / p := by simp [boost]
  rw [ini] at b
  by_cases hj : j=0
  · subst j
    rw [if_pos rfl]
    simp only [ini] at b
    rw [c] at b
    rw [c,show ac (boost p x) 0 = ac x 0 - x 0*x 0 + x 0/p*(x 0/p) by linarith]
    field_simp
    ring
  · rw [if_neg hj]
    rw [show boost p x j = x j from if_neg hj] at b
    rw [c] at b
    rw [c,show ac (boost p x) j = ac x j - x 0*x j + x 0/p*x j by linarith]
    field_simp
    ring

def chance (q a : ℕ) : ℝ := ((a:ℝ)+1)/q
def keep (x : Row) (p : ℝ) := mix p (boost p x) (tail 1 x)
def ends (q : ℕ) (x : Row) (a : ℕ) := keep (phase q x a) (chance q a)

theorem keep_energy (hp : 0 < p) (hp' : p ≤ 1)
    (hx : Cut n x) (hy : Cut n y) (u0 : |x 0| ≤ p) :
    ∃ v, Cut n v ∧ ∀ j,
      energy (keep x p) v j ≤ energy x y j + if j=0 then 2*p*(1-p) else 0 := by
  obtain ⟨v,hv,eq⟩ := mixed_end hp.le hp' (boost_cut p hx) (hx.tail 1) hy
  refine ⟨v,hv,fun j => ?_⟩
  rw [keep,eq,boosted_ac hp hx,energy]
  split
  · have u := (sq_le_sq.mpr (u0.trans (le_abs_self p)))
    have s := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hp')
    field_simp
    nlinarith
  · linarith

theorem chance_range (ha : a ∈ range q) : 0 < chance q a ∧ chance q a ≤ 1 := by
  have h := mem_range.mp ha
  have pos : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  unfold chance
  rw [div_le_iff₀ pos,one_mul]
  exact ⟨by positivity,by exact_mod_cast h⟩

theorem first_cell (ux : UnitRow x) (ha : a ∈ range q) :
    |phase q x a 0| ≤ chance q a := by
  have h := mem_range.mp ha
  have pos : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have e : ∑ b ∈ range q, delayed x b a = ∑ b ∈ range (a+1), delayed x b a := by
    symm
    refine sum_subset (range_mono h) ?_
    intro b _ hb
    have := not_lt.mp (mt mem_range.mpr hb)
    exact if_neg (by omega)
  rw [phase,zero_mul,zero_add,smooth,avg,e,chance,abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ range (a+1), (1:ℝ) := by
      apply sum_le_sum
      intro b hb
      rw [delayed, if_pos (Nat.le_of_lt_succ (mem_range.mp hb))]
      exact ux _
    _ = _ := by simp

theorem ends_cut (hx : Cut n x) (hq : 0 < q) (a : ℕ) : Cut (n+q) (ends q x a) :=
  cutMix _ (boost_cut _ (phase_cut hx hq a)) ((phase_cut hx hq a).tail 1)

theorem ends_unit (ux : UnitRow x) (hq : 0 < q) (ha : a ∈ range q) :
    UnitRow (ends q x a) := by
  obtain ⟨hp,hp'⟩ := chance_range ha
  have u := phase_unit ux hq a
  exact unitMix hp.le hp' (boost_unit hp u (first_cell ux ha)) (fun _ => u _)

theorem ends_energy (hx : Cut n x) (hy : Cut n y) (ux : UnitRow x) (hq : 0 < q) :
    ∃ v, Cut (n+q) v ∧ ∀ j, energy (avg q (ends q x)) v j ≤
      ((∑ a ∈ range q, ∑ b ∈ range q, energy x y (gap (j*q) a b))/(q:ℝ)^2 +
         if j=0 then (∑ a ∈ range q, 2*chance q a*(1-chance q a)) else 0)/q := by
  have ex (a : ℕ) : ∃ v, Cut (n+q) v ∧ ∀ j, a ∈ range q →
      energy (ends q x a) v j ≤ energy (phase q x a) (phase q y a) j +
        if j=0 then 2*chance q a*(1-chance q a) else 0 := by
    by_cases ha : a ∈ range q
    · obtain ⟨hp,hp'⟩ := chance_range ha
      obtain ⟨v,hv,e⟩ := keep_energy hp hp' (phase_cut hx hq a) (phase_cut hy hq a)
        (first_cell ux ha)
      exact ⟨v,hv,fun j _ => e j⟩
    exact ⟨_,Cut.zeros _,fun _ h => (ha h).elim⟩
  choose v hv ev using ex
  obtain ⟨z,hz,ez⟩ := average_profile hq (u := ends q x) (v := v)
    (fun a _ => ends_cut hx hq a) (fun a _ => hv a)
  refine ⟨z,hz,fun j => ?_⟩
  rw [ez]
  have s := sum_le_sum (s := range q) (fun a ha => ev a j ha)
  rw [sum_add_distrib,phase_energy hx hy hq] at s
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hj : j=0
  · simpa only [if_pos hj] using s
  · simpa only [if_neg hj,sum_const_zero] using s

#print axioms boosted_pre
#print axioms boosted_ac
#print axioms first_cell
#print axioms ends_energy
end Lag
