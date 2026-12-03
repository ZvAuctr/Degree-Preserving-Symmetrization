module

public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace MatrixTour

open SimpleGraph
open scoped sym2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A longest trail, with either endpoint allowed to vary, uses every edge at its start. -/
private theorem incident_used {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (hmax : ∀ {x y : V} (r : G.Walk x y), r.IsTrail → r.length ≤ p.length)
    {x : V} (hu : G.Adj u x) : s(u,x) ∈ p.edges := by
  by_contra hh
  have hn : s(x,u) ∉ p.edges := by rwa [Sym2.eq_swap]
  have h := hmax (p.cons hu.symm) (hp.cons hu.symm hn)
  simpa using h

private theorem longest_trail (v : V) :
    ∃ u w : V, ∃ p : G.Walk u w, p.IsTrail ∧
      ∀ {x y : V} (r : G.Walk x y), r.IsTrail → r.length ≤ p.length := by
  classical
  let P := fun k : ℕ => ∃ u w : V, ∃ p : G.Walk u w, p.IsTrail ∧ p.length = k
  have h0 : P 0 := ⟨v,v,.nil,.nil,rfl⟩
  obtain ⟨u,w,p,hp,hk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le G.edgeFinset.card) h0
  refine ⟨u,w,p,hp,?_⟩
  intro x y r hr
  rw [hk]
  apply Nat.le_findGreatest
  · have sub : hr.edgesFinset ⊆ G.edgeFinset := by
      intro e he
      exact G.mem_edgeFinset.mpr (r.edges_subset_edgeSet (by simpa using he))
    simpa [Walk.IsTrail.edgesFinset] using Finset.card_le_card sub
  · exact ⟨x,y,r,hr,rfl⟩

/-- Euler circuit existence with prescribed start, including the singleton edgeless case. -/
theorem rooted_euler_circuit (hconn : G.Preconnected)
    (hdeg : ∀ v : V, Even (G.degree v)) (root : V) :
    ∃ p : G.Walk root root, p.IsEulerian := by
  classical
  obtain ⟨u,w,p,hp,hm⟩ := longest_trail G root
  have used := incident_used G hp hm
  have hi : hp.edgesFinset.filter (fun e => u ∈ e) = G.incidenceFinset u := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_filter, Walk.IsTrail.edgesFinset, Finset.mem_mk, Multiset.mem_coe,
        G.mem_incidenceFinset, mem_incidenceSet, mem_edgeSet, Sym2.mem_iff]
      constructor
      · rintro ⟨he,h⟩
        exact ⟨p.edges_subset_edgeSet he,h⟩
      · rintro ⟨hadj,rfl | rfl⟩
        · exact ⟨used hadj, Or.inl rfl⟩
        · exact ⟨Sym2.eq_swap ▸ used hadj.symm,Or.inr rfl⟩
  have heven : Even (p.edges.countP fun e => u ∈ e) := by
    convert hdeg u using 1
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter, ← G.card_incidenceFinset_eq_degree,
      ← hi]
    rfl
  have huw : u = w := by
    by_contra h
    exact ((hp.even_countP_edges_iff u).mp heven h).1 rfl
  subst w
  have exhaust : ∀ x ∈ p.support, ∀ y, G.Adj x y → s(x,y) ∈ p.edges := by
    intro x hx y hxy
    have rot := incident_used G (hp.rotate hx) (p := p.rotate x hx)
      (fun r hr => by simpa using hm r hr) hxy
    exact (p.rotate_edges x hx).perm.mem_iff.mp rot
  have propagate {x y : V} (r : G.Walk x y) : x ∈ p.support → y ∈ p.support := by
    induction r with
    | nil => exact id
    | cons h _ ih =>
      exact fun hx => ih (p.snd_mem_support_of_mem_edges (exhaust _ hx _ h))
  have hall (x : V) : x ∈ p.support := by
    obtain ⟨r⟩ := hconn u x
    exact propagate r p.start_mem_support
  refine ⟨p.rotate root (hall root), (hp.rotate (hall root)).isEulerian_of_forall_mem ?_⟩
  intro e he
  apply (p.rotate_edges root _).perm.mem_iff.mpr
  induction e using Sym2.inductionOn with
  | _ x y => exact exhaust x (hall x) y he

#print axioms rooted_euler_circuit

end MatrixTour
