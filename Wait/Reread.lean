module

public import Wait.Closed
public import Gacs.Paper.Frontier.CallerDuplicate

/-! CLAUDE_1, 22 December 2026. §§16.4, 20.2. The repeated read reduced to one statement on the
program. The two launches may have seen different neighbours. Only the header change of the common
old letter has to be printed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {t u v w z : Time}

/-- The second capture carries, away from two short stretches, one printed word whose header has
moved on from the old letter. Nothing is said of the neighbours, the coin or the other tracks. -/
def Reprinted (g : Goal) (j : MachineStage g) (e : j.Pending) (u w : Time) : Prop :=
  ∃ x : j.U.S, Caller.FromHold (Ribbon.receiver305 g) j e.y w x ∧
    Caller.Changed (e.readAt u).2.1 x.2.1

/-- What the repeated read comes down to. -/
structure Reread (e : j.Pending) (u z w v : Time) (q : j.RecoveryWindow) : Prop where
  record : e.Record e.v w v
  cost : 3*j.s.high ≤ w
  band : j.protectedBand e.y e.a (leadIn j.s w) e.v
  late : ¬e.roomAt w
  pair : e.Successive u z w
  hit : WorkBand.Loading.scar e u w
  place : q.y = e.y
  date : q.a = e.a
  first : q.u = u
  last : q.v = w
  launched : Shelter.Launched q
  missing : ¬Reprinted g j e u w

/-- A repeat excludes every such word, not only the output of one fixed input. -/
theorem read_word {e : j.Pending} (h : readCase g j e) : ∃ u z w v q, Reread e u z w v q := by
  obtain ⟨_,w,v,d,cost,band,late,u,z,pair,hit,q,qy,qa,qu,qv,run,_⟩ := h
  refine ⟨u,z,w,v,q,d,cost,band,late,pair,hit,qy,qa,qu,qv,run,?_⟩
  rintro ⟨x,source,mark⟩
  exact Caller.failedSource (Ribbon.receiver305 g) j e pair.repeated mark source

/-- **The wait bound from one statement on the program:** two launches of three reprint a header
that has moved on. -/
theorem wait_from_print (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e)
    (prints : ∀ u z w v q, e.Record e.v w v → e.Successive u z w → 3*j.s.high ≤ w →
      j.protectedBand e.y e.a (leadIn j.s w) e.v → q.y = e.y → q.a = e.a → q.u = u → q.v = w →
      Shelter.Launched (j:=j) q → Reprinted g j e u w) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  rcases wait_read init e h with paid|again
  · exact paid
  obtain ⟨u,z,w,v,q,r⟩ := read_word again
  exact (r.missing (prints u z w v q r.record r.pair r.cost r.band r.place r.date r.first r.last
    r.launched)).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.read_word
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_from_print
