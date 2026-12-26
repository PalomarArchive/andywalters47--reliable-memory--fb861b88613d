module

public import Gacs.Paper.S17.TerminalStock
public import Gacs.Paper.S17.LeadWalk

/-! G → §16.1. Use the still-old end state to take the needed supporting read before the terminal-age window. No age-zero shortcut then remains. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- A genuine old-stock step pre-dates the last-age window
and therefore cannot be paid with a newly reset member. -/
theorem Column.next_stock (c : Column A x a t)
    (law : Table A) (orders : germOrders A) (clock : LastClock A) (kill : Purging A)
    (span : t ≤ a+reachSpan s)
    (stock : Mature (atCell A ⟨x,t⟩) m) (limit : m+1202 ≤ lossJ s)
    (edge : ¬endCell j (atCell A ⟨x,t⟩).toHead)
    (past : a+A.M.P.upper < u) (cost : u+533*s.high = t)
    (seen : ∀ v ∈ Set.Icc u t, viewed A x v) :
    ∃ v ∈ Set.Icc u t, supportsAt (neighborsAt A x v) j ∧
      Mature (atCell A ⟨Gap15.near A x j,v⟩) (m+1203) ∧
      residue A (Gap15.near A x j) v = residue A x t+sign j := by
  let b := u+266*s.high
  have right : b+267*s.high = t := by
    unfold b
    rw [add_assoc,←add_mul,show (266:Time)+267 = 533 by norm_num,cost]
  have bt : b ≤ t := le_self_add.trans right.le
  have past' : a+A.M.P.upper < b := past.trans_le le_self_add
  obtain ⟨prev,idx⟩ := c.earlier law orders span stock (by omega) past' bt
    (cost.ge.trans (add_le_add_left le_self_add _)) (seen b ⟨le_self_add,bt⟩)
  have off : ¬endCell j (atCell A ⟨x,b⟩).toHead := by
    unfold endCell at edge ⊢
    rwa [idx]
  obtain ⟨v,q,act,_,_,step⟩ := (c.short bt).emerged law orders kill
    (bt.trans span) prev (by omega) off past (u:=u) rfl
    (fun v l => seen v ⟨l.1,l.2.trans bt⟩)
  have eq := c.precut law orders clock span stock (by omega)
    (past.trans_le q.1) ((add_le_add_left q.2 _).trans right.le)
    (cost.ge.trans (add_le_add_left q.1 _))
    (fun w k => seen w ⟨q.1.trans k.1,k.2⟩)
  obtain ⟨st,res⟩ := step.resolve_left (fun h => eq h.1.2)
  rw [idx] at res
  exact ⟨v,⟨q.1,q.2.trans bt⟩,act,st,res⟩

/-- Actual service cost for old support, in the same units
as the two protected decoder observations. -/
def oldLag (s : Level) (i : ℕ) : Time := (i:Time)*(533*s.high)

/-- Pay the entire preceding search on the current coordinate. -/
theorem old_lag (room : a+s.high+oldLag s (i+1) < t) :
    ∃ u, a+s.high+oldLag s i < u ∧ u+533*s.high = t := by
  unfold oldLag at room
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
  obtain ⟨u,h⟩ := exists_add_of_le (le_add_self.trans room.le : 533*s.high ≤ t)
  rw [add_comm] at h
  rw [h] at room
  exact ⟨u,lt_of_add_lt_add_right room,h.symm⟩

end
end Gacs.Paper.Seventeen.Locus
