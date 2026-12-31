import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-sided boundary inequality on products

The same nonnegative upper bound h can be used in every direction.
This yields the square-root dependence on the number of factors.
The averaging operators may in particular be uniform finite averages.
-/
noncomputable section
namespace InnerBoundary

structure Avg (X : Type*) where
  eval : (X → ℝ) → ℝ
  const : ∀ a, eval (fun _ => a) = a
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  scale : ∀ (a : ℝ) f, eval (fun x => a * f x) = a * eval f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g

variable {X Y : Type*} {A : Avg X} {B : Avg Y} {c r s : ℝ}
    {R : X → X → Prop} {S : Y → Y → Prop}

def Avg.prod (A : Avg X) (B : Avg Y) : Avg (X × Y) where
  eval f := A.eval fun x => B.eval fun y => f (x,y)
  const a := by simp only [B.const,A.const]
  add f g := by simp only [B.add,A.add]
  scale a f := by simp only [B.scale,A.scale]
  mono h := A.mono fun x => B.mono fun y => h (x,y)

theorem Avg.bounded {f : X → ℝ} (A : Avg X) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ A.eval f ∧ A.eval f ≤ 1 := by
  constructor
  · simpa only [A.const] using A.mono (f := fun _ => 0) (fun x => (hf x).1)
  · simpa only [A.const] using A.mono (g := fun _ => 1) (fun x => (hf x).2)

def root (r a b : ℝ) := Real.sqrt (a^2 + r*b^2)

theorem root_pos (r a b : ℝ) : 0 ≤ root r a b := Real.sqrt_nonneg _

theorem root_sq (hr : 0 ≤ r) (a b : ℝ) : root r a b ^ 2 = a^2 + r*b^2 :=
  Real.sq_sqrt (by positivity)

theorem root_linear (hr : 0 ≤ r) (a b x y : ℝ) :
    a*x + r*b*y ≤ root r a b * root r x y := by
  have eq : (root r a b * root r x y)^2 - (a*x+r*b*y)^2 =
      r*(a*y-b*x)^2 := by
    rw [mul_pow,root_sq hr,root_sq hr]
    ring
  have hp := mul_nonneg (root_pos r a b) (root_pos r x y)
  nlinarith [mul_nonneg hr (sq_nonneg (a*y-b*x))]

theorem Avg.root_mean (A : Avg X) (hr : 0 ≤ r) (f g : X → ℝ) :
    root r (A.eval f) (A.eval g) ≤ A.eval (fun x => root r (f x) (g x)) := by
  let u := A.eval f
  let v := A.eval g
  have main := A.mono (fun x => root_linear hr u v (f x) (g x))
  rw [A.add,A.scale,A.scale,A.scale] at main
  change u*u + r*v*v ≤ root r u v * _ at main
  change root r u v ≤ _
  rcases (root_pos r u v).eq_or_lt with h|h
  · rw [←h]
    simpa only [A.const] using
      A.mono (f := fun _ => 0) (fun x => root_pos r (f x) (g x))
  · apply le_of_mul_le_mul_left _ h
    rw [←sq,root_sq hr]
    linarith

def I (t : ℝ) := t*(1-t)

theorem bounds {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) : 0 ≤ I t ∧ I t ≤ 1/4 := by
  unfold I
  exact ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2),by nlinarith [sq_nonneg (t-1/2)]⟩

def Controls (R : X → X → Prop) (f h : X → ℝ) : Prop :=
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
    ∀ x x', R x x' → f x ≤ f x' + h x

def Gap (A : Avg X) (R : X → X → Prop) (c : ℝ) : Prop :=
  ∀ f h, Controls R f h →
    A.eval (fun x => f x ^ 2) - A.eval f ^ 2 ≤ c * A.eval (fun x => h x ^ 2)

def Estimate (A : Avg X) (R : X → X → Prop) (r : ℝ) : Prop :=
  ∀ f h, Controls R f h →
    I (A.eval f) ≤ A.eval (fun x => root r (I (f x)) (h x))

theorem local_gain (hc : 0 ≤ c) {t z : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    I t + c*z^2 ≤ root (c^2+c/2) (I t) z := by
  have hr : 0 ≤ c^2+c/2 := by positivity
  have eq : root (c^2+c/2) (I t) z ^ 2 - (I t + c*z^2)^2 =
      c*z^2*(2*(1/4-I t) + c*(1-z^2)) := by
    rw [root_sq hr]
    ring
  have hu : 0 ≤ 2*(1/4-I t) + c*(1-z^2) :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (bounds ht).2))
      (mul_nonneg hc (by nlinarith [hz.1,hz.2]))
  nlinarith [root_pos (c^2+c/2) (I t) z,
    mul_nonneg (mul_nonneg hc (sq_nonneg z)) hu]

theorem Gap.estimate (hc : 0 ≤ c) (hp : Gap A R c) : Estimate A R (c^2+c/2) := by
  intro f h hfh
  have elem := A.mono (fun x => local_gain hc (hfh.1 x) (hfh.2.1 x))
  rw [A.add,A.scale] at elem
  have id : A.eval (fun x => I (f x)) + A.eval (fun x => f x ^ 2) = A.eval f := by
    rw [←A.add]
    congr 1
    funext x
    unfold I
    ring
  exact le_trans (by unfold I at *; nlinarith [hp f h hfh]) elem

def cross (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) : Prop :=
  (R a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ S a.2 b.2)

theorem Estimate.product (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : Estimate A R r) (hB : Estimate B S s) :
    Estimate (A.prod B) (cross R S) (s+r) := by
  intro f h hfh
  let F (x : X) := B.eval fun y => f (x,y)
  let H (x : X) := B.eval fun y => h (x,y)
  have ok : Controls R F H := by
    refine ⟨fun x => B.bounded (fun y => hfh.1 (x,y)),
      fun x => B.bounded (fun y => hfh.2.1 (x,y)),?_⟩
    intro x x' e
    unfold F H
    rw [←B.add]
    exact B.mono fun y => hfh.2.2 (x,y) (x',y) (Or.inl ⟨e,rfl⟩)
  refine le_trans (hA F H ok) (A.mono ?_)
  intro x
  let v (y : Y) := root s (I (f (x,y))) (h (x,y))
  have first : I (F x) ≤ B.eval v :=
    hB (fun y => f (x,y)) (fun y => h (x,y))
      ⟨fun y => hfh.1 (x,y),fun y => hfh.2.1 (x,y),
        fun y y' e => hfh.2.2 (x,y) (x,y') (Or.inr ⟨rfl,e⟩)⟩
  have lift : root r (I (F x)) (H x) ≤ root r (B.eval v) (H x) := by
    apply Real.sqrt_le_sqrt
    have nonneg := (bounds (ok.1 x)).1
    nlinarith
  refine lift.trans ((B.root_mean hr v (fun y => h (x,y))).trans (B.mono ?_))
  intro y
  change root r (root s _ _) _ ≤ root (s+r) _ _
  unfold root
  rw [Real.sq_sqrt (show 0 ≤ I (f (x,y)) ^ 2 + s * h (x,y) ^ 2 by positivity)]
  apply Real.sqrt_le_sqrt
  linarith

theorem Estimate.boundary (he : Estimate A R r) {f h : X → ℝ}
    (hfh : Controls R f h) (half : A.eval f = 1/2)
    (bits : ∀ x, (f x = 0 ∨ f x = 1) ∧ (h x = 0 ∨ h x = 1)) :
    1/4 ≤ Real.sqrt r * A.eval h := by
  have a := he f h hfh
  have eq (x : X) : root r (I (f x)) (h x) = Real.sqrt r * h x := by
    obtain ⟨p,q⟩ := bits x
    rcases p with p|p <;> rcases q with q|q <;> simp [root,I,p,q]
  simp_rw [eq] at a
  rw [A.scale,half] at a
  unfold I at a
  linarith

#print axioms Gap.estimate
#print axioms Estimate.product
#print axioms Estimate.boundary
end InnerBoundary
