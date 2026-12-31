import Scan
import Visit
import Init.Data.List.Sort.Lemmas

/-!
# A fully specified order for the exact minimum

Use the deepest successful trial of a folded-frequency construction.
The order is always a permutation, even if all trials fail. The bit
complexity and the estimates ensuring sufficiently many successful
frequencies for large inputs are treated in the accompanying paper.
-/
namespace Adaptive
open Finset Exact

def residue (N a : ℕ) := min (a%N) (N-a%N)

def eligible (N m p q : ℕ) (S : Tags) : Prop :=
  0 < q ∧ 8*m*q ≤ N ∧ q%(8*m*p) = 0 ∧
  ∀ d ∈ S, m^2*p*d ≤ N ∨ m^2 * residue N (q*d) ≤ N

instance (N m p q : ℕ) (S : Tags) : Decidable (eligible N m p q S) := by
  unfold eligible
  infer_instance

def extendTrial (N m : ℕ) (S : Tags) : ℕ → ℕ → Option (List ℕ)
  | 0, _ => some []
  | k+1, p => do
    let q ← (List.range (N+1)).find? (fun q => decide (eligible N m p q S))
    let rest ← extendTrial N m S k q
    return q::rest

def trial (N m : ℕ) (S : Tags) : Option (List ℕ) := do
  if 0 < m ∧ 8*m ≤ N then
    let rest ← extendTrial N m S (m-1) 1
    return 1::rest
  else
    none

def deepest (N : ℕ) (S : Tags) : ℕ → List ℕ
  | 0 => []
  | m+1 => match trial N (m+1) S with
    | some freqs => freqs
    | none => deepest N S m

def key (N : ℕ) (freqs : List ℕ) (i : ℕ) :=
  (freqs.map (fun q => residue N (q*i))).sum

def foldedOrder : Order := fun n S =>
  let f := key (n+1) (deepest (n+1) S (n+1))
  (List.range (n+1)).mergeSort (fun i j => decide (f i ≤ f j))

theorem folded_good : GoodOrder foldedOrder := by
  intro n S
  have perm : (foldedOrder n S).Perm (List.range (n+1)) := List.mergeSort_perm _ _
  refine ⟨perm.nodup_iff.mpr List.nodup_range,?_⟩
  ext x
  simp only [List.mem_toFinset,perm.mem_iff,List.mem_range,mem_range]

def compute (b : ℕ) := minimumDP foldedOrder b

theorem equality {b : ℕ} (hb : 0 < b) : compute b = diameter b :=
  diameterDP folded_good hb

theorem optimal {b : ℕ} (hb : 0 < b) :
    Fits b (compute b) ∧ ∀ n, Fits b n → compute b ≤ n :=
  minimumDP_spec folded_good hb

theorem witness {b n : ℕ} {d : ℕ} {S : Tags}
    (path : Visit (fun T => scan b n (foldedOrder n T) T) n d S) :
    Supported (candidates b n) (violations b n) S := by
  have h (T : Tags) : scan b n (foldedOrder n T) T =
      (restricted (candidates b n) (violations b n) 0 T).card :=
    (scan_eq b n (folded_good n T).1 (folded_good n T).2 T).trans (init b n _)
  exact (visit_supported h path).2

#guard compute 1 == 1
#guard compute 2 == 3
#guard compute 3 == 6

#print axioms folded_good
#print axioms equality
#print axioms optimal
#print axioms witness
end Adaptive
