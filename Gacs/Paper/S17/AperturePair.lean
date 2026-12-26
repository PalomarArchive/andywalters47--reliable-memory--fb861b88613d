module

public import Gacs.Paper.S17.ApertureRoute

/-! §17.2. A genuine grant is enough to fund either side of the next donor’s rear line. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A sibling link whose two occupants are real members. -/
def heldPair (j : Stage p d) (x : ℤ) (t : Time) (k : ℕ) :=
  member j.A (Seventeen.baseAt j.A x k) t ∧
  member j.A (Seventeen.baseAt j.A x (k+1)) t ∧ joint j.A x t k

/-- A new grant or a verified prior joint has already paid for
the two actual members required in this backing check. -/
def priorPair (j : Stage p d) (x : ℤ) (a t b : Time) (k : ℕ) :=
  entryEdge j.A x a t k ∨ j.earlierBond x k a t b

/-- Both neighbors of an earlier grant are still actual members.
The newer member alone would not justify the next backing test. -/
theorem priorPair.paid (prior : j.priorPair x a t b k) (f : funded j.s)
    (safe : j.watchedRow x a b) (stay : Retained j.A x a b)
    (on : k+1 < j.s.Q) (stop : t ≤ b) :
    j.heldPair x t k := by
  have left := Nat.lt_of_succ_lt on
  rcases prior with issued|old
  · have joint₀ := grant_carries f safe stay on issued le_rfl stop
    obtain ⟨u,l,g,_⟩ := issued
    have au : a ≤ u := g.elim (fun h => h.1.later.le) (fun h => h.1.later.le)
    obtain ⟨m,n,_⟩ := j.grant_open (b:=t) f (l.trans stop) (safe k left) (safe (k+1) on) g
    exact ⟨stay.stays k left u au (l.trans stop) m t l stop,
      stay.stays _ on u au (l.trans stop) n t l stop,joint₀⟩
  have joint₀ := old.carries f safe stay on le_rfl stop
  obtain ⟨u,h,m,n,_⟩ := old
  exact ⟨stay.stays k left u h.1 (h.2.trans stop) m t h.2 stop,
    stay.stays _ on u h.1 (h.2.trans stop) n t h.2 stop,joint₀⟩

/-- Extract a boundary grant from a still clear subinterval. The
entire interval is in the charged zone. -/
theorem contact_boundary {r : Rims j.s} {l m : ℕ}
    (f : funded j.s) (safe : j.watchedRow x a b) (stay : Retained j.A x a b)
    (age : ∀ n, r.L ≤ n → n < r.R → Seventeen.young j.A (Seventeen.baseAt j.A x n) a b)
    (at' : a ≤ t) (stop : t ≤ b) (low : r.L ≤ l) (high : m ≤ r.R) (wide : l < m)
    (empty : ∀ k, l ≤ k → k < m → ¬member j.A (Seventeen.baseAt j.A x k) a)
    (full : ∀ k, l ≤ k → k < m → member j.A (Seventeen.baseAt j.A x k) t) :
    (0 < l ∧ entryEdge j.A x a t (l-1)) ∨
    (m < j.s.Q ∧ entryEdge j.A x a t (m-1)) := by
  refine subgap (j.protocol f) j.ground at' wide empty full ?_ ?_ ?_
  · intro i _ h
    have checks := safe i (h.trans_le (high.trans r.inside))
    exact ⟨checks.warm,fun y u w l b => checks.test y u w l (b.trans stop)⟩
  · exact fun i e h w p u => age i (low.trans e) (h.trans_le high) w p (u.trans stop)
  exact fun i _ h w z u => stay.aligned i (h.trans_le (high.trans r.inside)) w z (u.trans stop)
end Stage

end
end Gacs.Paper.Frontier
