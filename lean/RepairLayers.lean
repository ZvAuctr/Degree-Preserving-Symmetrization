import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace PhaseFour
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Types are the bits on edges incident to a fixed starting triangle vertex.
A nonstandard edge between equal types seeds both secondary arrivals. -/
def seeds (c : V → Bool) (b : V → V → Bool) : Finset V :=
  Finset.univ.filter fun x => ∃ y, x ≠ y ∧ c x = c y ∧ b x y ≠ c x

def propagate (c : V → Bool) (b : V → V → Bool) (s : Finset V) : Finset V :=
  s ∪ Finset.univ.filter fun y => ∃ x ∈ s, c x ≠ c y ∧ b x y = c x

def layers (c : V → Bool) (b : V → V → Bool) : ℕ → Finset V
  | 0 => seeds c b
  | n+1 => propagate c b (layers c b n)

private theorem growth {c : V → Bool} {b : V → V → Bool} (n : ℕ) :
    layers c b n ⊆ layers c b (n+1) := Finset.subset_union_left

private theorem stable {c : V → Bool} {b : V → V → Bool} {n : ℕ}
    (h : layers c b (n+1) = layers c b n) (k : ℕ) :
    layers c b (n+k) = layers c b n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change propagate c b (layers c b (n+k)) = layers c b n
    rw [ih]
    exact h

/-- The secondary-state search cannot need more than |V|-2 propagation rounds.
V is the set of exterior vertices. No symmetry or reachability is assumed
as a field: symmetry is the ordinary agreeing-pair condition. -/
theorem secondary_round_bound (c : V → Bool) (b : V → V → Bool)
    (sym : ∀ x y, b x y = b y x) (v : V) {k : ℕ} (h : v ∈ layers c b k) :
    v ∈ layers c b (Fintype.card V - 2) := by
  have monotone : Monotone (layers c b) := monotone_nat_of_le_succ (fun n => growth n)
  let n := Fintype.card V - 2
  change v ∈ layers c b n
  by_cases hkn : k ≤ n
  · exact monotone hkn h
  by_contra hv
  have strict (i : ℕ) (hi : i ≤ n) : (layers c b i).card < (layers c b (i+1)).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨growth i, ?_⟩
    intro he
    have hki : i ≤ k := by omega
    have eq := stable he.symm (k-i)
    rw [Nat.add_sub_of_le hki] at eq
    exact hv (monotone hi (eq ▸ h))
  have hs : (seeds c b).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : layers c b 1 = layers c b 0 := by simp [layers,propagate,hz]
    have he' := stable he k
    simp [layers,hz] at he'
    have hk : layers c b k = ∅ := by simpa [layers,hz] using he'
    rw [hk] at h
    simp at h
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hne,ht,hb⟩ := (Finset.mem_filter.mp hx).2
  have hy : y ∈ seeds c b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,hne.symm,ht.symm,
    by rwa [sym y x, ← ht]⟩
  have htwo := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have hsize (i : ℕ) (hi : i ≤ n+1) : i+2 ≤ (layers c b i).card := by
    induction i with
    | zero => exact htwo
    | succ i ih =>
      have hprev := ih (by omega)
      have hnext := strict i (by omega)
      omega
  have bound := hsize (n+1) le_rfl
  have cap := Finset.card_le_univ (layers c b (n+1))
  dsimp [n] at bound cap
  omega

#print axioms secondary_round_bound
end PhaseFour
