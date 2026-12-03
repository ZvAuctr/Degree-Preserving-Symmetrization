import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace MatrixTour

variable {V : Type*} [DecidableEq V]

/-- Vertices after the start of the walk, one per traversed edge. -/
def finish (x : V) : List V → V
  | [] => x
  | y :: ys => finish y ys

def mark (v x : V) : ℤ := if v = x then 1 else 0

/-- Count signed incidences at v with alternating edge signs starting at s. -/
def incidence (v x : V) (s : ℤ) : List V → ℤ
  | [] => 0
  | y :: ys => s * (mark v x + mark v y) + incidence v y (-s) ys

theorem incidence_eq_endpoints (v x : V) (s : ℤ) (xs : List V) :
    incidence v x s xs = s * mark v x - (-1 : ℤ)^xs.length * s * mark v (finish x xs) := by
  induction xs generalizing x s with
  | nil => simp [incidence, finish]
  | cons y ys ih =>
    simp only [incidence, finish, List.length_cons, pow_succ, ih]
    ring

/-- On a closed trail this signed incidence is selected degree minus unselected
degree for initial sign +1 (and reverses when the initial sign is -1). -/
theorem closed_incidence (v x : V) (s : ℤ) (xs : List V) (h : finish x xs = x) :
    incidence v x s xs = (1 - (-1 : ℤ)^xs.length) * s * mark v x := by
  rw [incidence_eq_endpoints, h]
  ring

theorem even_closed_incidence (v x : V) (s : ℤ) (xs : List V)
    (h : finish x xs = x) (he : Even xs.length) : incidence v x s xs = 0 := by
  rw [closed_incidence v x s xs h, he.neg_one_pow]
  ring

theorem odd_closed_compensation (v x : V) (s : ℤ) (xs : List V)
    (h : finish x xs = x) (ho : Odd xs.length) :
    incidence v x s xs + 2 * (-s) * mark v x = 0 := by
  rw [closed_incidence v x s xs h, ho.neg_one_pow]
  ring

omit [DecidableEq V] in
/-- In a binary matrix with matching margins, each vertex has twice as many
disagreement incidences as outgoing disagreement arcs. -/
theorem disagreement_degree [Fintype V] (A : V → V → Bool) (v : V)
    (h : (∑ w, (A v w).toNat) = ∑ w, (A w v).toNat) :
    (∑ w, (A v w != A w v).toNat) = 2 * ∑ w, (A v w && !(A w v)).toNat := by
  have bits (x y : Bool) :
      (x != y).toNat + x.toNat = 2*(x && !y).toNat + y.toNat := by
    cases x <;> cases y <;> decide
  have heq := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
    (fun w _ => bits (A v w) (A w v))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at heq
  omega

#print axioms disagreement_degree
#print axioms incidence_eq_endpoints
#print axioms closed_incidence
#print axioms even_closed_incidence
#print axioms odd_closed_compensation

end MatrixTour
