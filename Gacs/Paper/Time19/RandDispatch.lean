module

public import Gacs.Paper.Time19.PulseGoal

/-! §19.7. Program dispatch on a random preparation. Scope six writes
the same incoming bit into relay and the Rand digit. On deterministic
passes the Rand digit is explicitly cleared. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Systematic Live.Parity Live.Parity.Pulse Live.Caller.Last
open Live.Caller.Ballots
open scoped Classical Template.Eval Control
noncomputable section

variable {s : Level} {n i k : ℕ}

theorem resetPin (e : PaidFor s) (l : Fin 3) :
    driver (job s (Desk.stem Access.fixed s) (pulseAt s (some l)-2))
      Header.prepared (.fill false) := by
  obtain ⟨_,d,v,_⟩ := Live.Caller.Ballots.times (some l) e
  unfold driver
  rw [Live.Caller.Ballots.issued (some l) _ e (by omega) (by omega),Syntax.execute,
    ite_eq_left (show pulseAt s (some l)-2-Live.Caller.Ballots.starts s (some l) < 2*(panel s (some l)).N by
      change _ < 2*s.Q; unfold pulseAt at *;omega)]
  simp [need,BusRun.head,Syntax.prepareNarrow,Syntax.stop,Syntax.preparedBit,Scope.number,
    write,Orders.act]

theorem feedPin (e : PaidFor s) (lo : firstAge s ≤ n) (hi : n < endAge s)
    (place : k = relay ∨ k = Header.prepared ∧ i = Desk.stem Access.fixed s) :
    driver (job s i n) k (forward i) := by
  obtain ⟨_,d,v,_⟩ := Live.Caller.Ballots.times none e
  unfold endAge firstAge at hi
  unfold firstAge at lo
  unfold driver
  rw [Live.Caller.Ballots.issued none i e lo (by unfold pulseAt at *;omega),Syntax.execute,
    ite_eq_left (show n-Live.Caller.Ballots.starts s none < 2*(panel s none).N by
      change _ < 2*s.Q;omega)]
  have ne : relay ≠ Header.prepared := by decide
  rcases place with rfl | ⟨rfl,h⟩
  · simp [need,BusRun.head,Syntax.prepareNarrow,Scope.number,write,Orders.act,ne]
  simp [need,BusRun.head,Syntax.prepareNarrow,Scope.number,Syntax.stop,write,Orders.act,h]

theorem keepRelay (e : PaidFor s) (i : ℕ) :
    driver (job s i (endAge s)) relay .keep := by
  obtain ⟨_,d,v,_⟩ := Live.Caller.Ballots.times none e
  unfold driver
  rw [Live.Caller.Ballots.issued none i e (by unfold endAge firstAge;omega) (by unfold endAge firstAge pulseAt at *;omega)]
  have h : endAge s - Live.Caller.Ballots.starts s none = 2*(panel s none).N := by
    change Live.Caller.Ballots.starts s none + 2*s.Q - _ = 2*s.Q; omega
  rw [h,Syntax.execute,ite_eq_right (Nat.lt_irrefl _)]
  simp only [Syntax.stamp,Nat.sub_self,Nat.zero_mod,Nat.zero_ne_one,false_and,ite_false]
  exact ⟨trivial,trivial⟩

def feedAt (q : Ten.Input View) (i : ℕ) :=
  if i = 0 then q.center.old.retained
  else (q.side false).head.live && (q.side false).old.narrow relay

theorem feedWord (q : Ten.Input View) (task : Task) (base : Orders)
    (d : driver task k (forward i)) (addr : q.center.head.addr = ↑i)
    (hit : k = relay ∨ k = Header.prepared) :
    weave q (Live.visible (narrowRow base ((task.pending.map Recover.Receiver.program).getD {}) task.pending)
      (fun r => (q.side r).head.live)) k = feedAt q i := by
  have sel : narrowRow base ((task.pending.map Recover.Receiver.program).getD {}) task.pending =
      Live.merge (mirror base) (Live.Caller.Last.draw task) := by
    unfold narrowRow Live.Caller.Last.draw
    cases task.pending <;> rfl
  have g : Live.Ribbon.stored k = true := by rcases hit with rfl|rfl <;> decide
  have h : lines (q.side false) relay = (q.side false).old.narrow relay := rfl
  have a (z : i = 0) : lines q.center Live.Ribbon.rand = q.center.old.retained := by
    change (q.center.old.retained && q.center.head.addr == 0) = _
    simp [addr,z]
  rw [sel]
  by_cases z : i = 0
  · simp [feedAt,Live.Systematic.forward,z,weave,Live.visible,Live.merge,mirror,d.1,d.2,g,screen,actBit,
      copyShown,absent,atSide,a z]
  cases l : (q.side false).head.live <;>
    simp [feedAt,Live.Systematic.forward,z,weave,Live.visible,Live.merge,mirror,d.1,d.2,g,screen,actBit,
      copyShown,absent,atSide,h,l]

end
end Gacs.Paper.Frontier.Time19
