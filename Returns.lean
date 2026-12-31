import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform return of a quadratic phase to a prescribed value

The integer multiplier d is uniformly bounded, even as the scale M
and the phase coefficient α vary. We use the Hales-Jewett theorem
on a three-letter alphabet.
-/
noncomputable section

namespace GolombReturn
open Finset

abbrev Colors := Fin 2000 × Fin 2000

theorem progression :
    ∃ C : ℕ, ∀ F : ℕ → Colors, ∃ d : ℕ, 0 < d ∧ d ≤ C ∧
      ∃ j : ℕ, F (j+d) = F j ∧ F (j+2*d) = F (j+d) := by
  classical
  obtain ⟨ι, it, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 3) Colors
  refine ⟨Fintype.card ι, ?_⟩
  intro F
  obtain ⟨l, c, hc⟩ := hι fun v => F (∑ i, (v i).val)
  let s : Finset ι := univ.filter fun i => l.idxFun i = none
  have hs : 0 < s.card := card_pos.mpr
    ⟨l.proper.choose, mem_filter.mpr ⟨mem_univ _,l.proper.choose_spec⟩⟩
  let j := ∑ i, (l 0 i).val
  have e (x : Fin 3) : F (j+x.val*s.card) = c := by
    have eq (i : ι) :
        (l x i).val = (l 0 i).val + (if l.idxFun i = none then x.val else 0) := by
      rw [l.coe_apply,l.coe_apply]
      cases l.idxFun i <;> simp
    have et : (∑ i, (l x i).val) = j+x.val*s.card := by
      simp only [eq,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
      exact congrArg (j + ·) (Nat.mul_comm s.card x.val)
    simpa only [et] using hc x
  refine ⟨s.card, hs, card_le_univ _, j, ?_, ?_⟩
  · simpa using (e 1).trans (e 0).symm
  · simpa using (e 2).trans (e 1).symm

def binOf (x : ℝ) : Fin 2000 :=
  ⟨⌊2000 * Int.fract x⌋₊, by
    apply Nat.floor_lt (by positivity) |>.mpr
    have hf := Int.fract_lt_one x
    norm_num
    linarith⟩

theorem same {x y : ℝ} (h : binOf x = binOf y) :
    ∃ z : ℤ, |(x-y)-(z:ℝ)| < 1/2000 := by
  refine ⟨⌊x⌋-⌊y⌋, ?_⟩
  have n := congrArg Fin.val h
  change ⌊2000 * Int.fract x⌋₊ = ⌊2000 * Int.fract y⌋₊ at n
  have hx := Nat.floor_le (show 0 ≤ 2000*Int.fract x by positivity)
  have hy := Nat.floor_le (show 0 ≤ 2000*Int.fract y by positivity)
  have ha := Nat.lt_floor_add_one (2000*Int.fract x)
  have hb := Nat.lt_floor_add_one (2000*Int.fract y)
  rw [n] at hx ha
  simp only [Int.fract] at hx hy ha hb
  rw [Int.cast_sub,abs_lt]
  constructor <;> linarith

def index (d M : ℕ) : ℕ := 12 + 2*M*d

theorem returns :
    ∃ C : ℕ, ∀ (α : ℝ) (M : ℕ), ∃ d : ℕ, 0 < d ∧ d ≤ C ∧
      ∃ z : ℤ, |(index d M : ℝ)^2 * α - 144*α - z| < 3/2000 := by
  obtain ⟨C,hC⟩ := progression
  refine ⟨C,fun α M => ?_⟩
  let u (j : ℕ) : ℝ := 2*M^2*α*j^2
  let v (j : ℕ) : ℝ := 48*M*α*j
  obtain ⟨d,hd,hd',j,h1,h2⟩ := hC fun t => (binOf (u t),binOf (v t))
  obtain ⟨a,ha⟩ := same (congrArg Prod.fst h1 : binOf (u (j+d)) = binOf (u j))
  obtain ⟨b,hb⟩ := same (congrArg Prod.fst h2 : binOf (u (j+2*d)) = binOf (u (j+d)))
  obtain ⟨c,hc⟩ := same (congrArg Prod.snd h1 : binOf (v (j+d)) = binOf (v j))
  refine ⟨d,hd,hd',b-a+c,?_⟩
  have e : (index d M : ℝ)^2 * α - 144*α - ((b-a+c:ℤ):ℝ) =
      ((u (j+2*d)-u (j+d))-(b:ℝ)) - ((u (j+d)-u j)-(a:ℝ)) +
      ((v (j+d)-v j)-(c:ℝ)) := by
    unfold u v index
    push_cast
    ring
  rw [e,abs_lt]
  rw [abs_lt] at ha hb hc
  constructor <;> linarith

#print axioms progression
#print axioms returns
end GolombReturn
