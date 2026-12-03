import Std

/-! Restricted degree-preserving edits on an actual binary matrix.
All n² ordered entries contribute to distance. A singleton predicate on
diagonal indices gives the single-unfrozen-diagonal model. -/
namespace MatrixRepair

abbrev Mat (n : Nat) := Fin n → Fin n → Bool
variable {n : Nat}

def rowTotal (A : Mat n) (v : Fin n) : Nat := (List.finRange n).countP (A v)

def Balanced (A : Mat n) : Prop := ∀ v, rowTotal A v = rowTotal (fun i j => A j i) v

def Repair (A : Mat n) (S : Fin n → Prop) (B : Mat n) : Prop :=
  (∀ i j, B i j = B j i) ∧ (∀ i, rowTotal A i = rowTotal B i) ∧
  ∀ i, ¬ S i → B i i = A i i

def positions (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u,v)))

def cost (A B : Mat n) : Nat :=
  (positions n).countP fun (u,v) => A u v != B u v

def Costs (A : Mat n) (S : Fin n → Prop) (k : Nat) : Prop :=
  ∃ B, Repair A S B ∧ cost A B = k

private noncomputable def costList (A : Mat n) (S : Fin n → Prop) : List Nat := by
  classical
  exact (List.range ((positions n).length + 1)).filter (fun k => decide (Costs A S k))

noncomputable def minDistance (A : Mat n) (S : Fin n → Prop) : Option Nat :=
  (costList A S).min?

private theorem mem_costList {A : Mat n} {S : Fin n → Prop} {k : Nat} :
    k ∈ costList A S ↔ Costs A S k := by
  classical
  simp only [costList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨B,_,rfl⟩ := h
    exact ⟨Nat.lt_succ_of_le List.countP_le_length, h⟩

theorem minDistance_eq_some_iff {A : Mat n} {S : Fin n → Prop} {k : Nat} :
    minDistance A S = some k ↔ Costs A S k ∧ ∀ l, Costs A S l → k ≤ l := by
  simp only [minDistance, List.min?_eq_some_iff, mem_costList]

theorem minDistance_eq_none_iff {A : Mat n} {S : Fin n → Prop} :
    minDistance A S = none ↔ ¬ ∃ B, Repair A S B := by
  simp only [minDistance, List.min?_eq_none_iff, List.eq_nil_iff_forall_not_mem, mem_costList]
  constructor
  · rintro h ⟨B,hB⟩
    exact h (cost A B) ⟨B,hB,rfl⟩
  · rintro h _ ⟨B,hB,_⟩
    exact h ⟨B,hB⟩

def arc (A : Mat n) (u v : Fin n) : Bool := A u v && !(A v u)

def arcs (A : Mat n) := (positions n).filter fun (u,v) => arc A u v

private theorem mem_arc {A : Mat n} {u v : Fin n} :
    (u,v) ∈ arcs A ↔ arc A u v = true := by
  simp [arcs,positions,List.mem_flatMap,List.mem_finRange]

private theorem arc_ne {A : Mat n} {u v : Fin n} (h : arc A u v) : u ≠ v := by
  rintro rfl
  simp [arc] at h

private theorem no_reverse {A : Mat n} {u v : Fin n} (h : arc A u v) : ¬ arc A v u := by
  simp [arc] at *
  grind

private theorem count_balance {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x && !q x) + xs.countP q =
    xs.countP (fun x => q x && !p x) + xs.countP p := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.countP_cons]
    cases hp : p u <;> cases hq : q u <;> simp_all <;> omega

private theorem incoming_iff_outgoing {A : Mat n} (hA : Balanced A) (v : Fin n) :
    (∃ u, arc A u v) ↔ ∃ w, arc A v w := by
  have h := count_balance (List.finRange n) (A v) (fun i => A i v)
  have hr := hA v
  unfold rowTotal at hr
  change (List.finRange n).countP (arc A v) + _ = (List.finRange n).countP (fun i => arc A i v) + _ at h
  have he : (List.finRange n).countP (arc A v) = (List.finRange n).countP (fun i => arc A i v) := by omega
  have hp := congrArg (fun t : Nat => 0 < t) he
  simpa [List.countP_pos_iff, List.mem_finRange] using Iff.of_eq hp.symm

private theorem three_exhaust {α : Type} {a b c d : α} {l : List α}
    (h : l.length = 3) (e : a ≠ b) (f : a ≠ c) (g : b ≠ c)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l) : d = a ∨ d = b ∨ d = c := by
  cases l with | nil => simp at h | cons x l =>
  cases l with | nil => simp at h | cons y l =>
  cases l with | nil => simp at h | cons z l =>
  have : l = [] := by simpa using h
  subst l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *
  grind

/-- Exactly three asymmetric unordered pairs, oriented at their 1 entry,
form a directed triangle in every balanced binary matrix. -/
theorem three_arcs_triangle {A : Mat n} (hA : Balanced A) (h3 : (arcs A).length = 3) :
    ∃ u v w : Fin n, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      ∀ i j, arc A i j ↔ (i,j) = (u,v) ∨ (i,j) = (v,w) ∨ (i,j) = (w,u) := by
  obtain ⟨⟨u,v⟩,huv⟩ := List.exists_mem_of_ne_nil (arcs A) (by rintro he; simp [he] at h3)
  have h₁ := mem_arc.mp huv
  obtain ⟨w,h₂⟩ := (incoming_iff_outgoing hA v).mp ⟨u,h₁⟩
  have uv := arc_ne h₁
  have vw := arc_ne h₂
  have uw : u ≠ w := by rintro rfl; exact no_reverse h₁ h₂
  obtain ⟨z,h₃⟩ := (incoming_iff_outgoing hA w).mp ⟨v,h₂⟩
  have exhaust {i j} (h : arc A i j) : (i,j) = (u,v) ∨ (i,j) = (v,w) ∨ (i,j) = (w,z) :=
    three_exhaust h3 (by simp [uv]) (by simp [uw]) (by simp [vw])
      huv (mem_arc.mpr h₂) (mem_arc.mpr h₃) (mem_arc.mpr h)
  obtain ⟨t,ht⟩ := (incoming_iff_outgoing hA u).mpr ⟨v,h₁⟩
  have hzu : z = u := by rcases exhaust ht with h | h | h <;> grind
  subst z
  refine ⟨u,v,w,uv,vw,uw, fun i j => ⟨exhaust, ?_⟩⟩
  rintro (h|h|h) <;> grind

#print axioms minDistance_eq_some_iff
#print axioms minDistance_eq_none_iff
#print axioms three_arcs_triangle
end MatrixRepair
