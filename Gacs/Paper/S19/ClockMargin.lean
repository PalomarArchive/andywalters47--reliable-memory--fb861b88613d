module

public import Gacs.Paper.S19.Candidate

/-! §19.5 single-period test. One interior age excludes a seam anywhere on a full addressed domain. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {x y z : ℤ} {a b t u v : Time}

/-- Distance from either endpoint of the circular clock. -/
def rim (s : Level) (n : ℕ) (c : Cell s) := c.age.val ≤ n ∨ s.U ≤ c.age.val+1+n

/-- Even when several links straddle age zero, each pitch
adds at most one unit of distance from the cut. -/
theorem rim_near {c d : Cell s} {i : ℕ} {j : Bool}
    (q : siblings c d j) (v : rim s i c) : rim s (i+1) d := by
  have u := q.2.2.1
  have k : consistentTime c d := by
    rcases u with e|e
    · exact .inl e.1
    exact .inr e.2
  unfold consistentTime common Thirteen.layer straddle cutPair at k
  unfold rim at v ⊢
  omega

/-- One zero forces every clock into the outer Q ages.
No order of simultaneous moves is assumed here. -/
theorem rim_all {f : ℕ → Cell s} {n i : ℕ} (row : Thirteen.full f)
    (on : i < s.Q) (zero : (f i).age.val = 0)
    (k : ℕ) (limit : k < s.Q) (left : i ≤ k+n) (right : k ≤ i+n) :
    rim s n (f k) := by
  induction n generalizing k with
  | zero =>
    have eq : k = i := by omega
    exact .inl (by rw [eq,zero])
  | succ n step =>
    rcases lt_trichotomy k i with l|e|l
    · exact rim_near (Thirteen.swap _ _ _ (row.1.2 k (by omega)))
        (step (k+1) (by omega) (by omega) (by omega))
    · exact .inl (by rw [e,zero];omega)
    cases k with
    | zero => omega
    | succ k =>
      exact rim_near (row.1.2 k limit) (step k (by omega) (by omega) (by omega))

/-- A full domain with one age inside the open margin
passes the single-period test everywhere. -/
theorem interval_of_middle {f : ℕ → Cell s} {i : ℕ} (row : Thirteen.full f)
    (inside : i < s.Q) (lo : s.Q ≤ (f i).age.val) (hi : (f i).age.val+s.Q < s.U) :
    onePeriod true f s.Q := by
  have nonzero (k : ℕ) (l : k < s.Q) (z : (f k).age.val = 0) : False := by
    have h := rim_all (n:=s.Q-1) row l z i inside (by omega) (by omega)
    unfold rim at h
    omega
  refine ⟨row.1,?_⟩
  intro k next
  rcases (row.1.2 k next).2.2.1 with e|e
  · exact e.1
  rcases e.2 with u|u
  · exact (nonzero k (by omega) u.2.1).elim
  exact (nonzero (k+1) next u.2.1).elim

end
end Gacs.Paper.Nineteen
