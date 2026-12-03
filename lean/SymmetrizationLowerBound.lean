import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hamming lower bounds for row-sum preserving symmetrization

For each block of rows, internal asymmetric pairs force one edit each.
The number of edits in that block is even, so an odd number of internal
asymmetric pairs forces one additional edit. Taking the blocks to be the
connected components of the disagreement graph gives the sharp bound in
the accompanying mathematical argument for balanced Boolean matrices.
-/

namespace Symmetrization

open scoped BigOperators

variable {V : Type*} [Fintype V]

def bitDistance (x y : Bool) : ℕ := (x != y).toNat

def rowTotal (A : V → V → Bool) (v : V) : ℕ :=
  ∑ w, (A v w).toNat

def rowDistance (A B : V → V → Bool) (v : V) : ℕ :=
  ∑ w, bitDistance (A v w) (B v w)

def distanceOn (A B : V → V → Bool) (s : Finset V) : ℕ :=
  ∑ v ∈ s, rowDistance A B v

/-- Each asymmetric unordered pair in `s` is counted in its `true` direction. -/
def asymmetricPairsOn (A : V → V → Bool) (s : Finset V) : ℕ :=
  ∑ v ∈ s, ∑ w ∈ s, (A v w && !(A w v)).toNat

private theorem bitDistance_add_twice_overlap (x y : Bool) :
    bitDistance x y + 2 * (x && y).toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> decide

private theorem rowDistance_eq_twice (A B : V → V → Bool) (v : V)
    (h : rowTotal A v = rowTotal B v) :
    rowDistance A B v = 2 * (rowTotal A v - ∑ w, (A v w && B v w).toNat) := by
  have hsum : rowDistance A B v + 2 * (∑ w, (A v w && B v w).toNat) =
      rowTotal A v + rowTotal B v := by
    unfold rowDistance rowTotal
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => bitDistance_add_twice_overlap _ _)
  omega

private theorem distanceOn_mod_two (A B : V → V → Bool) (s : Finset V)
    (h : ∀ v, rowTotal A v = rowTotal B v) : distanceOn A B s % 2 = 0 := by
  unfold distanceOn
  simp_rw [rowDistance_eq_twice A B _ (h _)]
  rw [← Finset.mul_sum]
  omega

omit [Fintype V] in
private theorem sum_symmetric (s : Finset V) (f : V → V → ℕ) :
    (∑ v ∈ s, ∑ w ∈ s, (f v w + f w v)) = 2 * (∑ v ∈ s, ∑ w ∈ s, f v w) := by
  have hswap : (∑ v ∈ s, ∑ w ∈ s, f w v) = ∑ v ∈ s, ∑ w ∈ s, f v w :=
    Finset.sum_comm
  simp_rw [Finset.sum_add_distrib]
  rw [hswap, two_mul]

private theorem compare_pair (x y z : Bool) :
    (x && !y).toNat + (y && !x).toNat ≤ bitDistance x z + bitDistance y z := by
  cases x <;> cases y <;> cases z <;> decide

private theorem asymmetricPairsOn_le_distanceOn (A B : V → V → Bool) (s : Finset V)
    (hB : ∀ v w, B v w = B w v) : asymmetricPairsOn A s ≤ distanceOn A B s := by
  let f : V → V → ℕ := fun v w => (A v w && !(A w v)).toNat
  let d : V → V → ℕ := fun v w => bitDistance (A v w) (B v w)
  have hp : (∑ v ∈ s, ∑ w ∈ s, (f v w + f w v)) ≤
      ∑ v ∈ s, ∑ w ∈ s, (d v w + d w v) := by
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro w _
    dsimp only [f, d]
    rw [hB w v]
    exact compare_pair _ _ _
  rw [sum_symmetric, sum_symmetric] at hp
  have hInside : asymmetricPairsOn A s ≤ ∑ v ∈ s, ∑ w ∈ s, d v w := by
    change 2 * asymmetricPairsOn A s ≤ 2 * (∑ v ∈ s, ∑ w ∈ s, d v w) at hp
    omega
  refine hInside.trans (Finset.sum_le_sum fun v _ => ?_)
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)

/-- An odd number of asymmetric pairs forces one extra edit in the block of rows. -/
theorem distanceOn_lower_bound (A B : V → V → Bool) (s : Finset V)
    (hB : ∀ v w, B v w = B w v) (hrows : ∀ v, rowTotal A v = rowTotal B v) :
    asymmetricPairsOn A s + asymmetricPairsOn A s % 2 ≤ distanceOn A B s := by
  have hcount := asymmetricPairsOn_le_distanceOn A B s hB
  have hparity := distanceOn_mod_two A B s hrows
  omega

/-- The lower bound can be added over any partition specified by vertex labels. -/
theorem distance_lower_bound_of_partition {K : Type*} [Fintype K] [DecidableEq K]
    (A B : V → V → Bool) (label : V → K)
    (hB : ∀ v w, B v w = B w v) (hrows : ∀ v, rowTotal A v = rowTotal B v) :
    (∑ k, (asymmetricPairsOn A (Finset.univ.filter fun v => label v = k) +
      asymmetricPairsOn A (Finset.univ.filter fun v => label v = k) % 2)) ≤
      distanceOn A B Finset.univ := by
  calc
    _ ≤ ∑ k, distanceOn A B (Finset.univ.filter fun v => label v = k) :=
      Finset.sum_le_sum fun k _ => distanceOn_lower_bound A B _ hB hrows
    _ = distanceOn A B Finset.univ := by
      unfold distanceOn
      exact Finset.sum_fiberwise Finset.univ label _

#print axioms distanceOn_lower_bound
#print axioms distance_lower_bound_of_partition

end Symmetrization
