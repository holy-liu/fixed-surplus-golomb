import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The discrete inequality for the atoms of the common measure

For a nonnegative function p on the real line, suppose the kernel
[1 if x = y, 0 otherwise] - p(x-y) is positive on the vector of
ones on every finite set. Then p has total mass at most one.
No independence of the locations is assumed.
-/

noncomputable section
namespace AtomMass
open Finset Filter
open scoped Topology
variable {p : ℝ → ℝ} {n : ℕ} {S A : Finset ℝ}

def box (S : Finset ℝ) (n : ℕ) : Finset ℝ :=
  univ.image fun f : S → Fin n => ∑ i : S, ((f i : ℕ) : ℝ) * i.val

theorem size (S : Finset ℝ) (n : ℕ) : (box S n).card ≤ n^S.card := by
  refine card_image_le.trans ?_
  simp

theorem base (S : Finset ℝ) : 1 ≤ (box S 1).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨fun _ => 0,mem_univ _,rfl⟩⟩

theorem nested (S : Finset ℝ) (n : ℕ) : box S n ⊆ box S (n+1) := by
  intro x hx
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun i => (f i).castSucc,mem_univ _,rfl⟩

theorem translate {s x : ℝ} (hs : s ∈ S) (hx : x ∈ box S n) :
    s+x ∈ box S (n+1) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  let k : S := ⟨s,hs⟩
  let g : S → Fin (n+1) := fun i =>
    if i=k then (f i).succ else (f i).castSucc
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  have e (i : S) : ((g i : ℕ) : ℝ) * i.val =
      (if i=k then s else 0) + ((f i : ℕ) : ℝ)*i.val := by
    by_cases h : i=k
    · subst i
      simp [g,k,add_mul,add_comm]
    · simp [g,h]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def Test (p : ℝ → ℝ) := ∀ A : Finset ℝ, 0 ≤
  ∑ x ∈ A, ∑ y ∈ A, ((if x=y then 1 else 0) - p (x-y))

theorem bound (h : Test p) (A : Finset ℝ) :
    ∑ x ∈ A, ∑ y ∈ A, p (x-y) ≤ (A.card:ℝ) := by
  have a := h A
  simp only [sum_sub_distrib,sum_ite_eq] at a
  have t : (∑ x ∈ A, if x ∈ A then (1:ℝ) else 0) = A.card := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ ha => if_pos ha)]
    simp
  rw [t] at a
  exact sub_nonneg.mp a

theorem step (hp : ∀ x, 0 ≤ p x) (h : Test p) (S : Finset ℝ) (n : ℕ) :
    ((box S n).card:ℝ) * (∑ s ∈ S, p s) ≤ (box S (n+1)).card := by
  let B := box S (n+1)
  have one (y) (hy : y ∈ box S n) : (∑ s ∈ S, p s) ≤ ∑ x ∈ B, p (x-y) := by
    have sub : S.image (fun s => s+y) ⊆ B := by
      intro z hz
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      exact translate hs hy
    have inj : Set.InjOn (fun s : ℝ => s+y) S := fun _ _ _ _ e => add_right_cancel e
    have le := sum_le_sum_of_subset_of_nonneg (f := fun x => p (x-y))
      sub (fun _ _ _ => hp _)
    rw [sum_image inj] at le
    simpa only [add_sub_cancel_right] using le
  have start := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at start
  refine start.trans (le_trans (sum_le_sum_of_subset_of_nonneg
    (nested S n) (fun _ _ _ => sum_nonneg fun _ _ => hp _)) ?_)
  rw [sum_comm]
  exact bound h B

theorem atoms (hp : ∀ x, 0 ≤ p x) (h : Test p) (S : Finset ℝ) :
    ∑ s ∈ S, p s ≤ 1 := by
  by_contra! bad
  let r := ∑ s ∈ S, p s
  have hr : 1 < r := bad
  have rp : 0 < r := lt_trans zero_lt_one hr
  have grow (n : ℕ) (hn : 1 ≤ n) :
      r^n ≤ ((box S n).card:ℝ) * r := by
    induction n,hn using Nat.le_induction with
    | base =>
      rw [pow_one]
      exact le_mul_of_one_le_left rp.le (by exact_mod_cast base S)
    | succ n hn ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih rp.le).trans
        (mul_le_mul_of_nonneg_right (step hp h S n) rp.le)
  have limit := tendsto_pow_const_div_const_pow_of_one_lt S.card hr
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (limit.eventually (gt_mem_nhds (by positivity : 0 < 1/r)))).exists
  have upper : ((box S n).card:ℝ) ≤ (n:ℝ)^S.card := by exact_mod_cast size S n
  have q := (div_lt_div_iff₀ (pow_pos rp n) rp).mp lt
  rw [one_mul] at q
  exact (not_lt_of_ge ((grow n hn).trans (mul_le_mul_of_nonneg_right upper rp.le))) q

#print axioms step
#print axioms atoms
end AtomMass
