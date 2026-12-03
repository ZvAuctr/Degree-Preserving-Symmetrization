import SymmetrizationLowerBound
import TourBalance
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Symmetrization

variable {V : Type*} [Fintype V]

def disagreementGraph (A : V → V → Bool) : SimpleGraph V where
  Adj v w := A v w ≠ A w v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

abbrev Component (A : V → V → Bool) := (disagreementGraph A).ConnectedComponent

noncomputable local instance (A : V → V → Bool) : Fintype (Component A) := Fintype.ofFinite _

noncomputable def componentRows (A : V → V → Bool) (C : Component A) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (disagreementGraph A).connectedComponentMk v = C)

noncomputable def componentEdges (A : V → V → Bool) (C : Component A) : ℕ :=
  asymmetricPairsOn A (componentRows A C)

noncomputable def oddComponents (A : V → V → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun C : Component A => componentEdges A C % 2 = 1)).card

private theorem sum_component_edges (A : V → V → Bool) :
    ∑ C : Component A, componentEdges A C = asymmetricPairsOn A Finset.univ := by
  classical
  let H := disagreementGraph A
  let f := fun v w => (A v w && !(A w v)).toNat
  calc
    _ = ∑ C : Component A, ∑ v ∈ componentRows A C, ∑ w, f v w := by
      refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun v hv => ?_
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      have hC : H.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      have h : A v w = A w v := by
        by_contra hn
        have he := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show H.Adj v w from hn)
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hC⟩)
      simp [f,h]
    _ = _ := Finset.sum_fiberwise _ H.connectedComponentMk _

/-- Universal lower bound using the actual matrix's connected components. -/
theorem component_distance_lower_bound (A B : V → V → Bool)
    (hB : ∀ i j, B i j = B j i) (rows : ∀ i, rowTotal A i = rowTotal B i) :
    asymmetricPairsOn A Finset.univ + oddComponents A ≤ distanceOn A B Finset.univ := by
  classical
  have h := distance_lower_bound_of_partition A B (disagreementGraph A).connectedComponentMk hB rows
  change (∑ C : Component A, (componentEdges A C + componentEdges A C % 2)) ≤ _ at h
  rw [Finset.sum_add_distrib, sum_component_edges] at h
  convert h using 2
  unfold oddComponents
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro C _
  split <;> omega

#print axioms component_distance_lower_bound

end Symmetrization
