import FullMesh

/-!
# A corrected diagonal for lower certificates

The correction cancels the second-order mesh defect. Two short
autocorrelations exactly implement a dyadic transfer step. This proof
works in the finite row model, without any Fourier transform.
-/
noncomputable section
namespace Lag
namespace Dyadic
open Finset
variable {m t a b : ℝ} {n : ℕ} {x y : Row}

def second : Row
  | 0 => 2
  | 1 => -4
  | 2 => 2
  | _ => 0

def paired : Row
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1
  | _ => 0

def signal : Row
  | 0 => 28
  | 1 => -17
  | 2 => 2
  | 3 => 1
  | _ => 0

theorem short : ∃ w, Cut 4 w ∧ ∀ d, ac w d = signal d := by
  have hs : Cut 4 second := by
    rintro (_|_|_|_|d) h <;> first | omega | rfl
  have hp : Cut 4 paired := by
    rintro (_|_|_|_|d) h <;> first | omega | rfl
  obtain ⟨w,hw,eq⟩ := compress hs hp
  refine ⟨w,hw,?_⟩
  intro d
  rcases d with (_|_|_|_|d)
  all_goals first
    | exact hw.ac_zero _ (by omega)
    | rw [eq,hs.expand,hp.expand]; norm_num [sum_range_succ,second,paired,signal]

def coeff (a : ℝ) (j : ℕ) := if j = 0 then 1+a/2 else if j = 1 then -a/4 else 0

def adjusted (m a : ℝ) (x y : Row) (j : ℕ) :=
  ((j:ℝ)+2*pre x j-energy x y j)/m + m*coeff a j

theorem zero (x y : Row) (m : ℝ) (j : ℕ) : adjusted m 0 x y j = score m x y j := by
  simp [adjusted,coeff,score,mul_ite]

theorem weights (e : 4*a = 1+b) (j r : ℕ) (hr : r < 2) :
    2*coeff b (j*2+r) - a/8*signal (j*2+r) =
    ((2-(r:ℝ))*coeff a j + (r:ℝ)*coeff a (j+1))/2 := by
  by_cases hj : j < 2
  · interval_cases j <;> interval_cases r <;> norm_num [coeff,signal] <;> linarith
  · have hz : signal (j*2+r) = 0 := by
      have : 4 ≤ j*2+r := by omega
      generalize j*2+r = d at *
      rcases d with (_|_|_|_|d) <;> first | omega | rfl
    rw [hz]
    unfold coeff
    split_ifs <;> first | contradiction | omega | ring

theorem doubling (e : 4*a = 1+b) (ha : 0 ≤ a) (hm : 0 < m)
    (hx : Cut n x) (hy : Cut n y) :
    ∃ v, Cut (n*2+4) v ∧ ∀ j r : ℕ, r < 2 →
      adjusted (m*2) b (repeatRow 2 x) v (j*2+r) =
      ((2-(r:ℝ))*adjusted m a x y j + (r:ℝ)*adjusted m a x y (j+1))/2 := by
  obtain ⟨w,hw,eq⟩ := short
  have two : 0 < (2:ℕ) := by decide
  obtain ⟨v,hv,ev⟩ := compress ((repeat_cut hy two).mono (Nat.le_add_right _ 4))
    ((hw.scale (Real.sqrt (m^2*a/4))).mono (Nat.le_add_left _ _))
  refine ⟨v,hv,?_⟩
  intro j r hr
  have wd := weights e j r hr
  unfold adjusted energy
  rw [ev,hw.scale_ac,eq,Real.sq_sqrt (by positivity),
    repeat_ac hx j hr,repeat_ac hy j hr,repeat_pre x j hr]
  push_cast
  have h : 2*coeff b (j*2+r) = a/8*signal (j*2+r) +
      ((2-(r:ℝ))*coeff a j + (r:ℝ)*coeff a (j+1))/2 := by linarith
  rw [mul_assoc m 2 (coeff _ _),h]
  field_simp
  ring

def Attains (m a t : ℝ) : Prop :=
  ∃ n x y, Cut n x ∧ Cut n y ∧ UnitRow x ∧ ∀ j, t ≤ adjusted m a x y j

theorem transport (e : 4*a = 1+b) (ha : 0 ≤ a) (hm : 0 < m) (h : Attains m a t) :
    Attains (m*2) b t := by
  obtain ⟨n,x,y,hx,hy,ux,f⟩ := h
  obtain ⟨v,hv,ev⟩ := doubling e ha hm hx hy
  refine ⟨_,repeatRow 2 x,v,(repeat_cut hx (by decide : 0 < (2:ℕ))).mono (by omega),
    hv,fun i => ux _,?_⟩
  intro d
  obtain ⟨j,r,hr,eq⟩ : ∃ j r, r < 2 ∧ d = j*2+r :=
    ⟨d/2,d%2,Nat.mod_lt d (by decide),(Nat.div_add_mod' d 2).symm⟩
  rw [eq,ev _ _ hr]
  interval_cases r <;> norm_num <;> linarith [f j,f (j+1)]

def alpha (k : ℕ) : ℝ := (1-(1/4:ℝ)^k)/3

theorem levels (k : ℕ) (hm : 0 < m) (h : Attains m (alpha k) t) : t ≤ value := by
  induction k generalizing m with
  | zero =>
    obtain ⟨n,x,y,hx,hy,ux,e⟩ := h
    exact real_upper hm hx hy ux (fun j => by simpa [alpha,zero] using e j)
  | succ k ih =>
    have he : 4 * alpha (k+1) = 1 + alpha k := by unfold alpha; rw [pow_succ]; ring
    have ha : 0 ≤ alpha (k+1) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
    exact ih (by positivity) (transport he ha hm h)

theorem limiting (hm : 0 < m) (h : Attains m (1/3) t) : t ≤ value := by
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < 6*(t-value)/m by positivity) (by norm_num : (1/4:ℝ) < 1)
  rw [lt_div_iff₀ hm] at hk
  obtain ⟨n,x,y,hx,hy,ux,e⟩ := h
  have ok : Attains m (alpha k) (t-m*(1/4:ℝ)^k/6) := by
    refine ⟨n,x,y,hx,hy,ux,?_⟩
    intro j
    have h0 := e j
    have small : 0 ≤ m*(1/4:ℝ)^k := by positivity
    unfold adjusted coeff at h0 ⊢
    unfold alpha
    split_ifs at * <;> linarith
  linarith [levels k hm ok]

#print axioms short
#print axioms doubling
#print axioms transport
#print axioms limiting
end Dyadic
end Lag
