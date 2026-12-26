module

public import Gacs.Paper.S17.Subgap

/-! Lemma 17.2(4–5) → §20.2. Count only edges inherited from
an old rim or created by a specific physical grant. A meeting
of the two independent fronts does not count as such a grant. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {r : Rims s} {f : Gap15.Fields A}

/-- A potential seam has neither an old rim edge nor a
received installation between its two neighbouring sites. -/
def seamAt (A : Scene s S D) (x : ℤ) (r : Rims s) (a t : Time) (i : ℕ) :=
  i+1 < s.Q ∧ r.L ≤ i+1 ∧ i < r.R ∧ ¬entryEdge A x a t i

/-- Local data after Purge and at completed occupancy. No
chain, sibling relation or order of grants is stipulated. -/
structure Filled (A : Scene s S D) (x : ℤ) (r : Rims s) (a t : Time) : Prop where
  ground : Ground A
  duration : a ≤ t
  empty : ∀ i, r.L ≤ i → i < r.R → ¬member A (baseAt A x i) a
  occupied : ∀ i, i < s.Q → member A (baseAt A x i) t
  tests : ∀ i, r.L ≤ i → i < r.R → FrontTests A (baseAt A x i) a t
  fresh : ∀ i, r.L ≤ i → i < r.R → young A (baseAt A x i) a t
  aligned : ∀ i, i < s.Q → ∀ u, a ≤ u → u ≤ t → member A (baseAt A x i) u →
    (row A x u i).addr.val = i

namespace Filled
variable (k : Filled A x r a t) (P : Protocol f)
include k P

/-- Any nonempty subinterval of the original opening
was entered from at least one of its proper neighbours. -/
theorem boundary {l w : ℕ} (e : r.L ≤ l) (d : w ≤ r.R) (c : l < w) :
    (0 < l ∧ entryEdge A x a t (l-1)) ∨ (w < s.Q ∧ entryEdge A x a t (w-1)) := by
  have h := r.inside
  exact subgap P k.ground k.duration c
    (fun i p₀ m => k.empty i (e.trans p₀) (m.trans_le d))
    (fun i _ m => k.occupied i (m.trans_le (d.trans h)))
    (fun i p₀ m => k.tests i (e.trans p₀) (m.trans_le d))
    (fun i p₀ m => k.fresh i (e.trans p₀) (m.trans_le d))
    (fun i _ m => k.aligned i (m.trans_le (d.trans h)))

/-- A still unaccounted-for edge requires nonempty
surviving rims on both sides. This excludes any such edge
in the end-healing case. -/
theorem interior {i : ℕ} (v : seamAt A x r a t i) :
    0 < r.L ∧ r.R < s.Q := by
  obtain ⟨l,p,b,n⟩ := v
  have y := r.inside
  constructor
  · by_contra h
    rcases k.boundary P (l := 0) (w := i+1) (by omega) b (by omega) with f₀|f₀
    · omega
    exact n f₀.2
  by_contra h
  rcases k.boundary P p (w := s.Q) (by omega) l with f₀|f₀
  · exact n f₀.2
  omega

/-- Two separate seams would leave a nonempty internal
interval with no first grant. Even simultaneous grants
have senders that were already members. -/
theorem unique {i j : ℕ} (h : seamAt A x r a t i) (g : seamAt A x r a t j) : i = j := by
  obtain ⟨_,p,b,n⟩ := h
  obtain ⟨_,q,c,m⟩ := g
  rcases lt_trichotomy i j with f₀|f₀|f₀
  · rcases k.boundary P p (Nat.succ_le_of_lt c) (Nat.succ_lt_succ f₀) with z|z
    · exact (n z.2).elim
    exact (m z.2).elim
  · exact f₀
  rcases k.boundary P q (Nat.succ_le_of_lt b) (Nat.succ_lt_succ f₀) with z|z
  · exact (m z.2).elim
  exact (n z.2).elim

end Filled

end
end Gacs.Paper.Seventeen
