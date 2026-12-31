import Refine

/-!
# Moving averages and mesh coarsening

Smooth with a uniform q-point filter, then average over all q phases.
The average of the diagonal spikes is exact. End and lag shifts lose
at most three coarse grid units, independently of the row length.
-/
noncomputable section
namespace Lag
open Finset
variable {x y : Row} {m n q : ℕ}

def delayed (x : Row) (a : ℕ) : Row := fun i => if a ≤ i then x (i-a) else 0
def smooth (q : ℕ) (x : Row) := avg q (delayed x)
def phase (q : ℕ) (x : Row) (a : ℕ) : Row := fun i => smooth q x (i*q+a)
def gap (j a b : ℕ) := (j+a-b)+(b-(j+a))

theorem delay_cut (hx : Cut n x) (a) (ha : a ∈ range q) : Cut (n+q) (delayed x a) := by
  intro i hi
  have := mem_range.mp ha
  rw [delayed,if_pos (by omega),hx _ (by omega)]

theorem smooth_cut (hx : Cut n x) (q : ℕ) : Cut (n+q) (smooth q x) :=
  avg_cut q (delay_cut hx)

theorem phase_cut (hx : Cut n x) (hq : 0 < q) (a : ℕ) :
    Cut (n+q) (phase q x a) := by
  intro i hi
  have h : i ≤ i*q := by simpa using Nat.mul_le_mul_left i hq
  exact smooth_cut hx q _ (by omega)

theorem phase_unit (ux : UnitRow x) (hq : 0 < q) (a : ℕ) :
    UnitRow (phase q x a) := by
  have us : UnitRow (smooth q x) := by
    apply avg_unit hq
    intro b _ i
    unfold delayed
    split
    · exact ux _
    · norm_num
  exact fun i => us (i*q+a)

theorem delay_pre (x : Row) (j a : ℕ) : pre (delayed x a) j = pre x (j-a) := by
  by_cases h : a ≤ j
  · have zero : ∑ i ∈ range a, delayed x a i = 0 := by
      apply sum_eq_zero
      intro i hi
      exact if_neg (not_le.mpr (mem_range.mp hi))
    unfold pre
    conv_lhs => rw [← Nat.add_sub_of_le h,sum_range_add]
    rw [zero, zero_add]
    simp [delayed]
  · have : j-a = 0 := by omega
    rw [this,pre,pre,range_zero,sum_empty]
    exact sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)

theorem phase_pre (x : Row) (q j : ℕ) :
    pre (avg q (phase q x)) j = ((∑ b ∈ range q, pre x (j*q-b))/q)/q := by
  rw [pre_avg]
  have e : ∑ a ∈ range q, pre (phase q x a) j = pre (smooth q x) (j*q) := by
    unfold pre phase
    rw [rectangles, sum_comm]
  rw [e,smooth,pre_avg]
  simp only [delay_pre]

theorem delay_product (hx : Cut n x) (j a b : ℕ) (H : ℕ)
    (ha : n+a ≤ H) (hb : n+b ≤ H) :
    ∑ i ∈ range H, delayed x a i * delayed x b (i+j) = ac x (gap j a b) := by
  let f : Row := fun i => delayed x a i * delayed x b (i+j)
  have splitSum (p : ℕ) (hp : n+p ≤ H) (zero : ∀ i < p, f i = 0)
      (eval : ∀ i, f (p+i) = x i * x (i+gap j a b)) :
      (∑ i ∈ range H, f i) = ac x (gap j a b) := by
    have hp' : p ≤ H := by omega
    conv_lhs => rw [← Nat.add_sub_of_le hp',sum_range_add]
    rw [sum_eq_zero (s := range p) (fun i hi => zero i (mem_range.mp hi)),zero_add,
      (hx.mono (show n ≤ H-p by omega)).expand]
    exact sum_congr rfl fun i _ => eval i
  by_cases h : b ≤ j+a
  · apply splitSum a ha
    · intro i hi
      simp [f,delayed,show ¬a ≤ i by omega]
    · intro i
      have e : a+i+j-b = i+gap j a b := by unfold gap; omega
      simp [f,delayed,show b ≤ a+i+j by omega,e]
  · apply splitSum (b-j) (by omega)
    · intro i hi
      simp [f,delayed,show ¬ b ≤ i+j by omega]
    · intro i
      have e : b-j+i-a = i+gap j a b := by unfold gap; omega
      simp [f,delayed,show a ≤ b-j+i by omega,show b ≤ b-j+i+j by omega,
        show b-j+i+j-b = i by omega,e,mul_comm]

theorem smooth_ac (hx : Cut n x) (q j : ℕ) :
    ac (smooth q x) j =
      (∑ a ∈ range q, ∑ b ∈ range q, ac x (gap j a b)) / (q:ℝ)^2 := by
  rw [(smooth_cut hx q).expand]
  have e (i) : smooth q x i * smooth q x (i+j) =
      (∑ a ∈ range q, ∑ b ∈ range q, delayed x a i * delayed x b (i+j))/(q:ℝ)^2 := by
    unfold smooth avg
    rw [div_mul_div_comm, sum_mul_sum, sq]
  simp only [e, div_eq_mul_inv, ← sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  exact sum_congr rfl fun b hb => delay_product hx j a b (n+q)
    (Nat.add_le_add_left (mem_range.mp ha).le n) (Nat.add_le_add_left (mem_range.mp hb).le n)

theorem phase_ac (hx : Cut n x) (hq : 0 < q) (j : ℕ) :
    (∑ a ∈ range q, ac (phase q x a) j) = ac (smooth q x) (j*q) := by
  have h : n+q ≤ (n+q)*q := by simpa using Nat.mul_le_mul_left (n+q) hq
  rw [((smooth_cut hx q).mono h).expand,rectangles, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [(phase_cut hx hq a).expand]
  apply sum_congr rfl
  intro i _
  unfold phase
  rw [show (i+j)*q+a = i*q+a+j*q by ring]

theorem phase_energy (hx : Cut n x) (hy : Cut n y) (hq : 0 < q) (j : ℕ) :
    (∑ a ∈ range q, energy (phase q x a) (phase q y a) j) =
      (∑ a ∈ range q, ∑ b ∈ range q, energy x y (gap (j*q) a b)) / (q:ℝ)^2 := by
  unfold energy
  simp only [sum_add_distrib, ← mul_sum]
  rw [phase_ac hx hq,phase_ac hy hq,smooth_ac hx,smooth_ac hy]
  ring

theorem score_test {m : ℕ} (hm : 0 < m) (x y : Row) (t : ℝ) (j : ℕ) :
    t ≤ score m x y j ↔ energy x y j ≤
      (j:ℝ)+2*pre x j - t*m + (if j = 0 then (m:ℝ)^2 else 0) := by
  have pos : 0 < (m:ℝ) := by positivity
  unfold score
  rw [← sub_le_iff_le_add,le_div_iff₀ pos]
  split <;> constructor <;> intro <;> nlinarith

theorem gap_le {a b : ℕ} (ha : a < q) (hb : b < q) (j : ℕ) :
    gap (j*q) a b ≤ j*q+q ∧ j*q-b ≤ gap (j*q) a b ∧
    gap (j*q) a b ≤ (j*q-b)+q := by
  unfold gap
  omega

theorem gap_zero {a b : ℕ} (_ha : a < q) (hb : b < q) (j : ℕ) :
    gap (j*q) a b = 0 ↔ j = 0 ∧ a = b := by
  by_cases h : j = 0
  · subst j
    rw [gap, zero_mul, zero_add]
    constructor
    · intro e
      exact ⟨rfl,le_antisymm (Nat.sub_eq_zero_iff_le.mp ((Nat.add_eq_zero_iff.mp e).1))
        (Nat.sub_eq_zero_iff_le.mp ((Nat.add_eq_zero_iff.mp e).2))⟩
    · rintro ⟨_,rfl⟩
      simp
  · have e := Nat.mul_le_mul_right q (show 1 ≤ j by omega)
    unfold gap; omega

theorem gap_point {a b : ℕ} (ha : a < q) (hb : b < q) (j : ℕ)
    (hm : 0 < m) (ux : UnitRow x) {t : ℝ} (s : ∀ i, t ≤ score (↑(m*q:ℕ)) x y i) :
    energy x y (gap (j*q) a b) ≤
      ((j:ℝ)*q + 2*pre x (j*q-b) - t*((m:ℝ)*q) + 3*q) +
       (if j = 0 ∧ a = b then ((m:ℝ)*q)^2 else 0) := by
  obtain ⟨h1,h2,h3⟩ := gap_le ha hb j
  have hq : 0 < q := by omega
  let p := j*q-b
  let g := gap (j*q) a b
  have diff : pre x g - pre x p ≤ (q:ℝ) := by
    have e := (abs_le.mp (pre_step ux p (g-p))).2
    rw [Nat.add_sub_of_le h2] at e
    exact e.trans (by exact_mod_cast (show g-p ≤ q by omega))
  have d : (g:ℝ) ≤ (j:ℝ)*q+q := by exact_mod_cast h1
  have proof := (score_test (Nat.mul_pos hm hq) x y t g).mp (s g)
  have test : g = 0 ↔ j = 0 ∧ a = b := gap_zero ha hb j
  simp only [Nat.cast_mul, test] at proof
  change energy x y g ≤ ((j:ℝ)*q + 2*pre x p - t*((m:ℝ)*q) + 3*q) + _
  linarith

theorem diag_sum (q j : ℕ) (r : ℝ) :
    (∑ a ∈ range q, ∑ b ∈ range q, if j = 0 ∧ a = b then r else 0) =
      (q:ℝ)*(if j = 0 then r else 0) := by
  by_cases h : j = 0
  · rw [if_pos h,sum_congr rfl (g := fun _ => r) (by
      intro a ha
      simp [h,ha])]
    simp
  · simp [h]

theorem coarse {t : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hs : admissible (m*q) t) : admissible m (t-3/m) := by
  obtain ⟨n,x,y,hx,hy,ux,s⟩ := hs
  have mp : 0 < (m:ℝ) := by positivity
  have qp : 0 < (q:ℝ) := by positivity
  have h1 (a) (_ : a ∈ range q) : Cut (n+q) (phase q x a) := phase_cut hx hq a
  have h2 (a) (_ : a ∈ range q) : Cut (n+q) (phase q y a) := phase_cut hy hq a
  obtain ⟨z,hz,ez⟩ := average_profile hq h1 h2
  refine ⟨n+q,avg q (phase q x),z,avg_cut q h1,hz,
    avg_unit hq (fun a _ => phase_unit ux hq a),fun j => ?_⟩
  rw [score_test hm,ez, phase_energy hx hy hq,phase_pre]
  have agg := sum_le_sum (s := range q) (fun a ha =>
    sum_le_sum (s := range q) (fun b hb => gap_point (mem_range.mp ha) (mem_range.mp hb) j hm ux s))
  have splitSum (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ) :
      (∑ a ∈ range q, ∑ b ∈ range q, (f a b+g a b)) =
      (∑ a ∈ range q, ∑ b ∈ range q, f a b)+(∑ a ∈ range q, ∑ b ∈ range q, g a b) := by
    simp only [sum_add_distrib]
  have main := splitSum
    (fun _ b => (j:ℝ)*q+2*pre x (j*q-b)-t*((m:ℝ)*q)+3*q)
    (fun a b => if j = 0 ∧ a = b then ((m:ℝ)*q)^2 else 0)
  rw [main,diag_sum] at agg
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← mul_sum] at agg
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right agg (sq_nonneg _)) qp.le).trans ?_
  apply le_of_eq
  split <;> field_simp <;> ring

#print axioms delay_product
#print axioms phase_energy
#print axioms gap_point
#print axioms coarse
end Lag
