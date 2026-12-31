import AtomicMass

/-!
# A uniform version of the finite mass bound

The locations S i can change with i. For every fixed box size,
the off-diagonal positive part is uniformly small in the limit.
No convergence of the locations or of the negative entries is required.
-/

noncomputable section
namespace AtomMass
open Finset Filter
open scoped Topology

variable {p : ℝ → ℝ}

theorem compare (hp : ∀ x, 0 ≤ p x) (S : Finset ℝ) (n : ℕ) :
    ((box S n).card:ℝ) * (∑ s ∈ S, p s) ≤
      ∑ x ∈ box S (n+1), ∑ y ∈ box S (n+1), p (x-y) := by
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

def off (r : ℝ → ℝ) (t : ℝ) := if t = 0 then 0 else |r t|

theorem off_nonneg (r : ℝ → ℝ) (t : ℝ) : 0 ≤ off r t := by
  unfold off
  split
  · exact le_rfl
  · exact abs_nonneg _

def Gram (r : ℝ → ℝ) := ∀ A : Finset ℝ, 0 ≤
  ∑ x ∈ A, ∑ y ∈ A, r (x-y)

theorem approximate {r : ℝ → ℝ} (hr : Gram r) (A : Finset ℝ)
    {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r (x-y) ≤ u) :
    ∑ x ∈ A, ∑ y ∈ A, off r (x-y) ≤
      A.card * (r 0 + A.card * (2*u)) := by
  have entry (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      off r (x-y) + r (x-y) ≤ (if x=y then r 0 else 0) + 2*u := by
    by_cases e : x=y
    · subst y
      simp only [sub_self,off,if_true,zero_add]
      linarith
    · have a := h x hx y hy e
      rw [off, if_neg (sub_ne_zero.mpr e),if_neg e]
      rcases le_total 0 (r (x-y)) with l|l
      · rw [abs_of_nonneg l]
        linarith
      · rw [abs_of_nonpos l]
        linarith
  have z := sum_le_sum fun x hx => sum_le_sum (entry x hx)
  simp only [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul] at z
  rw [sum_congr (s₁ := A) rfl (f := fun x => if x ∈ A then r 0 else 0)
    (g := fun _ => r 0) (fun x hx => if_pos hx)] at z
  rw [sum_const,nsmul_eq_mul] at z
  linarith [hr A]

variable {ι : Type*} {l : Filter ι} {S : ι → Finset ℝ}
  {r : ι → ℝ → ℝ} {M : ℕ}

def Small (l : Filter ι) (S : ι → Finset ℝ) (r : ι → ℝ → ℝ) :=
  ∀ (n : ℕ) (u : ℝ), 0 < u → ∀ᶠ i in l,
    ∀ x ∈ box (S i) n, ∀ y ∈ box (S i) n, x ≠ y → r i (x-y) ≤ u

theorem growth (hc : ∀ i, (S i).card ≤ M) (i : ι) {n : ℕ} (hn : 1 ≤ n) :
    ((box (S i) n).card : ℝ) ≤ (n:ℝ)^M := by
  exact_mod_cast (size (S i) n).trans (Nat.pow_le_pow_right hn (hc i))

theorem one_step (hc : ∀ i, (S i).card ≤ M) (hr : ∀ i, Gram (r i))
    (hz : Tendsto (fun i => r i 0) l (𝓝 1)) (hs : Small l S r)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ i in l, ((box (S i) n).card:ℝ) * (∑ t ∈ S i, off (r i) t)
      ≤ ((box (S i) (n+1)).card:ℝ) * (1+δ) := by
  let D := ((↑(n+1:ℕ) : ℝ))^M
  have hp : 0 < D := by unfold D; positivity
  let u := δ / (4*D)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [hs (n+1) u hu, hz.eventually (gt_mem_nhds
    (show (1:ℝ) < 1+δ/2 by linarith))] with i hi h0
  apply (compare (off_nonneg (r i)) (S i) n).trans
  apply (approximate (hr i) _ hu.le hi).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have e : D * (2*u) = δ/2 := by
    unfold u
    field_simp
    norm_num
  have he := mul_le_mul_of_nonneg_right
    (growth hc i (show 1 ≤ n+1 by omega)) (show 0 ≤ 2*u by positivity)
  change _ ≤ D * (2*u) at he
  rw [e] at he
  change r i 0 < 1+δ/2 at h0
  linarith

/-- The limsup bound on the total absolute mass of moving locations. -/
theorem moving (hc : ∀ i, (S i).card ≤ M) (hnz : ∀ i, 0 ∉ S i)
    (hr : ∀ i, Gram (r i)) (hz : Tendsto (fun i => r i 0) l (𝓝 1))
    (hs : Small l S r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (∑ t ∈ S i, |r i t|) ≤ 1+ε := by
  let δ := ε/2
  let q := (1+ε)/(1+δ)
  have hd : 0 < δ := half_pos he
  have hp : 0 < 1+δ := by positivity
  have hq : 1 < q := by
    unfold q
    rw [one_lt_div hp]
    unfold δ
    linarith
  have hq' : 0 < q := zero_lt_one.trans hq
  have aux (n : ℕ) (hn : 1 ≤ n) :
      ∀ᶠ i in l, 1+ε < (∑ t ∈ S i, |r i t|) →
        q^n ≤ ((box (S i) n).card : ℝ) * q := by
    induction n,hn using Nat.le_induction with
    | base =>
      refine Eventually.of_forall fun i _ => ?_
      rw [pow_one]
      exact le_mul_of_one_le_left hq'.le (by exact_mod_cast base (S i))
    | succ n hn ih =>
      filter_upwards [ih, one_step hc hr hz hs hd n] with i hi hj
      intro h
      have sum : ∑ t ∈ S i, off (r i) t = ∑ t ∈ S i, |r i t| := by
        refine sum_congr rfl fun t ht => if_neg ?_
        exact fun e => hnz i (e ▸ ht)
      rw [sum] at hj
      have grow : ((box (S i) n).card:ℝ) * q ≤ ((box (S i) (n+1)).card:ℝ) := by
        rw [show q = (1+ε)/(1+δ) from rfl, ← mul_div_assoc, div_le_iff₀ hp]
        exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans hj
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ((hi h).trans grow) hq'.le
  have limit := tendsto_pow_const_div_const_pow_of_one_lt M hq
  obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (limit.eventually (gt_mem_nhds (by positivity : 0 < 1/q)))).exists
  filter_upwards [aux n hn] with i hi
  by_contra! bad
  have a := (div_lt_div_iff₀ (pow_pos hq' n) hq').mp lt
  rw [one_mul] at a
  exact (not_lt_of_ge ((hi bad).trans
    (mul_le_mul_of_nonneg_right (growth hc i hn) hq'.le))) a

#print axioms approximate
#print axioms one_step
#print axioms moving
end AtomMass
