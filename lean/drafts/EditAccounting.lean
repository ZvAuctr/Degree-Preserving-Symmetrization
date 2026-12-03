import SymmetrizationLowerBound

namespace EditAccounting
open Symmetrization
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool

/-- Count changed agreeing ordinary pairs, once in the strict upper triangle. -/
def changedPairs (A B : Mat n) : ℕ :=
  ∑ i, ∑ j, if i < j ∧ A i j = A j i then bitDistance (A i j) (B i j) else 0

def diagonals (A B : Mat n) : ℕ := ∑ i, bitDistance (A i i) (B i i)

private def localCost (A B : Mat n) (i j : Fin n) : ℕ :=
  (A i j && !(A j i)).toNat +
  (if i = j then bitDistance (A i i) (B i i) else 0) +
  2 * (if i < j ∧ A i j = A j i then bitDistance (A i j) (B i j) else 0)

private theorem pair_cost (A B : Mat n) (hs : ∀ i j, B i j = B j i) (i j : Fin n) :
    bitDistance (A i j) (B i j) + bitDistance (A j i) (B j i) =
    localCost A B i j + localCost A B j i := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [localCost, h, not_lt.mpr h.le, h.ne, h.ne', if_false, hs j i]
    cases A i j <;> cases A j i <;> cases B i j <;> decide
  · simp only [localCost, lt_irrefl, false_and, if_false, if_true]
    cases A i i <;> cases B i i <;> decide
  · simp only [localCost, h, not_lt.mpr h.le, h.ne, h.ne', if_false, hs j i]
    cases A i j <;> cases A j i <;> cases B i j <;> decide

private theorem sum_swap (f : Fin n → Fin n → ℕ) :
    (∑ i, ∑ j, (f i j + f j i)) = 2 * ∑ i, ∑ j, f i j := by
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i), two_mul]

/-- Every symmetric target has this exact cost, including targets editing previously
equal pairs across components. No balance or row constraint is used here. -/
theorem exact_cost (A B : Mat n) (hs : ∀ i j, B i j = B j i) :
    distanceOn A B Finset.univ = asymmetricPairsOn A Finset.univ +
    diagonals A B + 2 * changedPairs A B := by
  let d := fun i j => bitDistance (A i j) (B i j)
  have h : 2 * (∑ i, ∑ j, d i j) = 2 * (∑ i, ∑ j, localCost A B i j) := by
    rw [← sum_swap, ← sum_swap]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => pair_cost A B hs i j))
  have h' : (∑ i, ∑ j, d i j) = ∑ i, ∑ j, localCost A B i j := by omega
  change (∑ i, ∑ j, d i j) = _
  rw [h']
  unfold localCost diagonals changedPairs asymmetricPairsOn
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem even_distance (A B : Mat n) (hr : ∀ i, rowTotal A i = rowTotal B i) :
    distanceOn A B Finset.univ % 2 = 0 := by
  let z (i j : Fin n) := ((A i j) && (B i j)).toNat
  have hrow (i : Fin n) : rowDistance A B i + 2 * ∑ j, z i j = 2 * rowTotal A i := by
    rw [two_mul (rowTotal A i), hr i (occs := .pos [2])]
    unfold rowDistance rowTotal
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [z]
    cases A i j <;> cases B i j <;> decide
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => hrow i)
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold distanceOn
  omega

/-- Three disagreements and one permitted diagonal force that diagonal to flip.
The remaining cost counts exactly the agreeing ordinary pairs that changed. -/
theorem single_diagonal_three (A B : Mat n) (v : Fin n)
    (hs : ∀ i j, B i j = B j i) (hr : ∀ i, rowTotal A i = rowTotal B i)
    (hf : ∀ i, i ≠ v → A i i = B i i) (he : asymmetricPairsOn A Finset.univ = 3) :
    A v v ≠ B v v ∧ distanceOn A B Finset.univ = 4 + 2 * changedPairs A B := by
  have hd : diagonals A B = bitDistance (A v v) (B v v) := by
    apply Finset.sum_eq_single v
    · intro i _ h
      simp [bitDistance, hf i h]
    · simp
  have h := exact_cost A B hs
  rw [he, hd] at h
  have hpar := even_distance A B hr
  cases ha : A v v <;> cases hb : B v v <;> simp [ha, hb, bitDistance] at h ⊢ <;> omega

#print axioms exact_cost
#print axioms single_diagonal_three
end EditAccounting
