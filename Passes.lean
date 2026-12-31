import PowerCheck

/-!
# Linear passes over certified correlation lists

Test the lower inequalities with a running prefix sum. Compute the
positive-part sum in the upper inequality without repeated indexing.
-/
namespace Lag.Packing
open Finset
variable {n : ℕ} {B M : ℤ} {a b z : List ℤ}

def horner (B t : ℤ) : List ℤ → ℤ
  | [] => t
  | x::xs => horner B (t*B+x) xs

theorem horner_eq (B t : ℤ) (a : List ℤ) :
    horner B t a = t*B^a.length + back B a := by
  induction a generalizing t with
  | nil => simp [horner,back]
  | cons x xs ih =>
    rw [horner,ih,back,List.length_cons,pow_succ]
    ring

def bounded (M : ℤ) (a : List ℤ) : Bool := a.all fun x => decide (|x| ≤ M)
def small (B : ℤ) (a : List ℤ) : Bool := a.all fun x => decide (2*|x| < B)
theorem quick {l : List ℤ}
    (hm : 0 ≤ M) (hb : b.length = a.length)
    (hz : z.length = a.length) (hl : l.length = a.length)
    (ha : bounded M a = true) (hc : bounded M b = true)
    (big : 2*(a.length:ℤ)^2*M^2 < B)
    (tiny : small B (l ++ z) = true)
    (eq : B*horner B 0 a * pack B b = pack B (l ++ z)) :
    ∀ j < a.length, izero a b j = entry z j := by
  rw [horner_eq,zero_mul,zero_add] at eq
  exact certificate hm hb hz hl
    (fun _ h => of_decide_eq_true (List.all_eq_true.mp ha _ h))
    (fun _ h => of_decide_eq_true (List.all_eq_true.mp hc _ h)) big
    (fun _ h => of_decide_eq_true (List.all_eq_true.mp tiny _ h)) eq

theorem positive_acs (hz : z.length = a.length)
    (h : ∀ j < a.length, izero a a j = entry z j)
    (t : (z.all fun v => decide (0 ≤ v)) = true) :
    ∀ j < a.length, 0 ≤ izero a a j := by
  intro j hj
  rw [h j hj]
  exact of_decide_eq_true (List.all_eq_true.mp t _ (entry_mem _ (by omega)))

def parts (z : List ℤ) := (z.map (fun x => max 0 x)).sum

theorem parts_entry (z : List ℤ) :
    parts z = ∑ i ∈ range z.length, max 0 (entry z i) := by
  induction z with
  | nil => simp [parts]
  | cons x xs ih =>
    rw [List.length_cons,sum_range_succ']
    simpa [parts,entry,add_comm] using congrArg (fun t : ℤ => max 0 x + t) ih

theorem total (hz : z.length = a.length)
    (h : ∀ j < a.length, izero a b j = entry z j) :
    igain a b = parts z := by
  rw [igain,lsum,parts_entry,hz]
  refine sum_congr rfl fun j hj => ?_
  rw [h _ (mem_range.mp hj)]

section
variable (m : ℕ) (Q D L : ℤ)
def pass (j : ℕ) (S u v : ℤ) : Prop :=
  L*m*Q^2 < 2*D*(((j:ℤ)+(if j=0 then (m:ℤ)^2 else 0))*Q^2+2*Q*S-2*(u+v))

instance (j : ℕ) (S u v : ℤ) : Decidable (pass m Q D L j S u v) := by
  unfold pass
  infer_instance

def scan (j : ℕ) (S : ℤ) : List ℤ → List ℤ → List ℤ → Bool
  | [], [], [] => decide (pass m Q D L j S 0 0)
  | t::ts,u::us,v::vs => decide (pass m Q D L j S u v) &&
      scan (j+1) (S+t) ts us vs
  | _,_,_ => false

theorem scanning {j : ℕ} {S : ℤ} {x y : List ℤ}
    (hx : x.length = a.length) (hy : y.length = a.length)
    (ct : scan m Q D L j S a x y = true) :
    ∀ d ≤ a.length, pass m Q D L (j+d) (S+(a.take d).sum) (entry x d) (entry y d) := by
  induction a generalizing j S x y with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at hx hy
    subst x y
    intro d hd
    have e : d = 0 := by simpa using hd
    simpa [e,entry] using (of_decide_eq_true (show decide (pass m Q D L j S 0 0) = true from ct))
  | cons t ts ih =>
    cases x with
    | nil => simp at hx
    | cons u us =>
      cases y with
      | nil => simp at hy
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hx hy
        rw [scan,Bool.and_eq_true] at ct
        intro d hd
        cases d with
        | zero => simpa [entry] using (of_decide_eq_true ct.1)
        | succ d =>
          have e := ih hx hy ct.2 d (by simpa using hd)
          simpa [entry,add_assoc,add_comm,add_left_comm] using e

theorem outside (j : ℕ) (h : a.length ≤ j) : izero a a j = 0 := by
  rw [izero,List.drop_eq_nil_of_le h]
  cases a <;> rfl

theorem tested {x y : List ℤ}
    (hb : b.length = a.length) (hx : x.length = a.length) (hy : y.length = a.length)
    (ea : ∀ j < a.length, izero a a j = entry x j)
    (eb : ∀ j < b.length, izero b b j = entry y j)
    (ct : scan m Q D L 0 0 a x y = true) :
    ∀ j ≤ a.length, L*m*Q^2 < 2*D*numerator m Q a b j := by
  intro j hj
  have g := scanning m Q D L hx hy ct j hj
  rw [Nat.zero_add,zero_add] at g
  rw [numerator]
  rcases hj.eq_or_lt with h|h
  · rw [outside j h.ge,outside j (show b.length ≤ j by omega)]
    rw [entry_ge (show x.length ≤ j by omega),entry_ge (show y.length ≤ j by omega)] at g
    exact g
  · rw [ea _ h,eb _ (by omega)]
    exact g
end

#print axioms quick
#print axioms positive_acs
#print axioms total
#print axioms tested
end Lag.Packing
