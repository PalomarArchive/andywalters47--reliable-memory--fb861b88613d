module

public import Gacs.Paper.S15.Links

/-! Definition 15.2. A left endpoint followed
by a list of its successive right endpoints.
The empty list has a single vertex and no links.
Membership at a vertex is distinct from occupying
a site over an intervening time interval. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

inductive Chain (E : Event → Event → Prop) : Event → List Event → Event → Prop
  | nil (p : Event) : Chain E p [] p
  | step {p r q : Event} {ps : List Event} : E p r → Chain E r ps q → Chain E p (r::ps) q

variable {s : Level} {S D : Type} (A : Scene s S D)

def path := Chain (link A)
def slow := Chain (steep A)
def backward (p : Event) (ps : List Event) (q : Event) :=
  ∃ qs, (p::ps).reverse = q::qs ∧ path A q qs p

def vertex (p : Event) (ps : List Event) (u : Event) := u ∈ p::ps

def through : Event → List Event → Event → Prop
  | p,[],u => u = p
  | p,q::ps,u => (u.x = p.x ∧ u.t ∈ Set.Icc p.t q.t) ∨ through q ps u

def meeting (p : Event) (ps : List Event) (u : Event) (us : List Event) :=
  ∃ a, (vertex p ps a ∧ through u us a) ∨ (vertex u us a ∧ through p ps a)

def position : Event → List Event → Time → ℤ
  | p,[],_ => p.x
  | p,q::ps,t => if t ≤ q.t then p.x else position q ps t

variable {E F : Event → Event → Prop} {p u q : Event} {ps qs : List Event}

/-- A path with only steep links is an ordinary path. -/
theorem slow_path (h : slow A p ps q) : path A p ps q := by
  induction h with
  | nil => exact .nil _
  | step b _ ih => exact .step (b.elim (fun k => Or.inl k.1)
      (fun k => Or.inr (Or.inr k))) ih

/-- Concatenating at a common endpoint retains
every step and introduces no extra link. -/
theorem join (h : Chain E p ps u) (k : Chain E u qs q) : Chain E p (ps++qs) q := by
  induction h with
  | nil => exact k
  | step e _ ih => exact .step e (ih k)

/-- A pointwise implication on links lifts to a
chain with identical vertices. -/
theorem weaken (h : Chain E p ps q) (e : ∀ i j, E i j → F i j) : Chain F p ps q := by
  induction h with
  | nil => exact .nil _
  | step k _ ih => exact .step (e _ _ k) ih

/-- Endpoint time cannot decrease. -/
theorem ordered (h : path A p ps q) : p.t ≤ q.t := by
  induction h with
  | nil => exact le_rfl
  | step b _ ih => exact (displacement A _ _ b).1.trans ih

/-- At an intermediate time the first enclosing
interval gives a point of the path. A singleton
has its own site as its only possible position. -/
theorem position_on (h : path A p ps q) (t : Time) (a : p.t ≤ t) (b : t ≤ q.t) :
    through p ps ⟨position p ps t,t⟩ := by
  induction h with
  | nil p =>
    have z := le_antisymm a b
    subst t
    exact rfl
  | @step p v q ps _ _ ih =>
    rw [through,position]
    split
    · exact Or.inl ⟨rfl,a,by assumption⟩
    · rename_i k
      exact Or.inr (ih (le_of_not_ge k) b)

/-- If two remaining paths meet, putting back
one removed initial edge preserves that same meeting. -/
theorem before {r : Event} (h : meeting p ps u qs) : meeting r (p::ps) u qs := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,?_⟩
  rcases h with ⟨v,g⟩|⟨v,g⟩
  · exact Or.inl ⟨List.mem_cons_of_mem r v,g⟩
  exact Or.inr ⟨v,Or.inr g⟩

/-- A meeting is independent of path order. -/
theorem meeting_comm : meeting p ps u qs ↔ meeting u qs p ps := by
  simp only [meeting,or_comm]

end
end Gacs.Paper.Fifteen
