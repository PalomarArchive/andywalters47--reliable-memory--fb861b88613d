module

public import Gacs.Paper.S17.WarmBond

/-! §17.2. Automatic continuity of installed edges through the last two physical dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Every central and adjacent call in the work window is
actually tested. Positions one pitch outside the body are
included only as neighbors of an end. -/
def watchedRow (j : Stage p d) (x : ℤ) (a t : Time) :=
  ∀ k, k < j.s.Q → FrontTests j.A (Seventeen.baseAt j.A x k) a t

theorem watchedRow.checks (h : j.watchedRow x a t) : j.pitchGuard x a t := by
  intro k l w u
  have H : 0 < j.A.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  exact ((h k l).test _ (Or.inl rfl) w
    (u.1.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num) H))) u.2).2

/-- Genuine entry from either side gives both active clocks.
The pending command of the issuer sees no recipient yet,
so it cannot break the newly established link. -/
theorem grant_carries (f : funded j.s) (safe : j.watchedRow x a b)
    (ret : Retained j.A x a b) (on : k+1 < j.s.Q)
    (given : entryEdge j.A x a v k) (vt : v ≤ t) (stop : t ≤ b) :
    joint j.A x t k := by
  obtain ⟨u,l,g,_⟩ := given
  have au : a ≤ u := g.elim (fun h => h.1.later.le) (fun h => h.1.later.le)
  have left := Nat.lt_of_succ_lt on
  obtain ⟨m,n,h,ox,oy⟩ := j.grant_open (b:=t) f (l.trans (vt.trans stop))
    (safe k left) (safe (k+1) on) g
  have first := retained_run ret safe.checks left au (l.trans vt) stop m
  have second := retained_run ret safe.checks on au (l.trans vt) stop n
  exact (j.clocks f first second h (ox first) (oy second)).kept h

/-- An existing contact, including an early meeting, can be
used from any time in the retained interval. -/
def earlierBond (j : Stage p d) (x : ℤ) (k : ℕ) (a v b : Time) :=
  ∃ w ∈ Set.Icc a v, j.liveJoint x k w b

theorem earlierBond.carries (l : j.earlierBond x k a v b) (f : funded j.s)
    (safe : j.watchedRow x a b) (ret : Retained j.A x a b) (on : k+1 < j.s.Q)
    (vt : v ≤ t) (stop : t ≤ b) : joint j.A x t k := by
  obtain ⟨u,h,q⟩ := l
  exact q.carries f (retained_run ret safe.checks (Nat.lt_of_succ_lt on) h.1
    (h.2.trans vt) stop q.1)
    (retained_run ret safe.checks on h.1 (h.2.trans vt) stop q.2.1) stop

end Stage

end
end Gacs.Paper.Frontier
