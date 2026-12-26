module

public import Wait.Divide

/-! CLAUDE_1, 22 December 2026. What is left of the wait piece, stated for its only use,
the upper bound in `Healing.clocks`. -/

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
variable {g : Goal} {j : MachineStage g} {t u v w b a₀ : Time}

/-- The run to t is an intact row, t included. -/
theorem clear_prefix {e : j.Pending} (run : e.interval (seedAt j.s w) t (j.s.Q/2)) :
    Clear j e.y (seedAt j.s w) t := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have mid : j.s.Q/2 < j.s.Q := by omega
  have body := e.body (Sprout.funds j) run
  intro z date
  have row := body.rows z date
  refine ⟨row,fun k on => ?_⟩
  have level := pitch_distance (n:=j.s.Q/2+1) row.2.1 mid _ on (by omega) (by omega)
  have safe : posAge j (pitch j e.y (j.s.Q/2)) z+j.s.Q < j.s.U+4 := by
    rcases date.2.lt_or_eq with h|rfl
    · have := run.2.2.2.2.2 z ⟨date.1,h⟩
      change posAge j (pitch j e.y (j.s.Q/2)) z+j.s.Q < j.s.U at this
      omega
    obtain ⟨y,hy⟩ := exists_add_of_le run.2.1
    have ab : seedAt j.s w ≤ seedAt j.s w+y := le_self_add
    have last : seedAt j.s w+y+j.s.high = z := by rw [hy]; ring
    have yz : seedAt j.s w+y < z := by rw [← last]; exact lt_add_of_pos_right _ pos
    have before := run.2.2.2.2.2 _ ⟨ab,yz⟩
    change posAge j (pitch j e.y (j.s.Q/2)) (seedAt j.s w+y)+j.s.Q < j.s.U at before
    by_cases top : ∀ r ∈ Set.Icc (seedAt j.s w+y) z,
        posAge j (pitch j e.y (j.s.Q/2)) r < j.s.U-1
    · have step := j.body_drift (n:=1) (row_run (k:=j.s.Q/2) body.rows body.safe mid ab yz.le le_rfl)
        (by rw [Nat.cast_one,one_mul,last]) top
      change posAge j (pitch j e.y (j.s.Q/2)) z ≤
        posAge j (pitch j e.y (j.s.Q/2)) (seedAt j.s w+y)+2*1+2 at step
      omega
    exfalso
    apply top
    intro r h
    exact (body.before_cut mid run.2.1 le_rfl).2 |> fun last' => by
      rcases h.2.lt_or_eq with lt|rfl
      · have := run.2.2.2.2.2 r ⟨ab.trans h.1,lt⟩
        change posAge j (pitch j e.y (j.s.Q/2)) r+j.s.Q < j.s.U at this
        omega
      · exact last'
  change (stateRow j.r j.h e.y z k).age.val ≤ posAge j (pitch j e.y (j.s.Q/2)) z+_ at level
  omega

/-- A strike while the row is turning over, followed by a long wait. -/
structure Turning (e : j.Pending) (w t b u : Time) : Prop where
  near : e.NearCut w t b u
  gap : t < b
  open' : ¬∃ a, seedAt j.s w ≤ a ∧ a+2*j.s.high ≤ b ∧ Clear j e.y a b
  long : t+(spareWait j.s:Time)*j.s.high < e.v

/-- The two situations that are still open. -/
def openCases (g : Goal) (j : MachineStage g) (e : j.Pending) : Prop :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ((¬e.roomAt w ∧ ∃ u z, e.Successive u z w ∧ WorkBand.Loading.scar e u w ∧
      ∃ q : j.RecoveryWindow, q.y = e.y ∧ q.a = e.a ∧ q.u = u ∧ q.v = w ∧
        Shelter.Launched q ∧ ¬WorkBand.Forwarded g j q (e.readAt u)) ∨
     (e.roomAt w ∧ ∃ t b u, Turning e w t b u))

/-- **The wait bound, but for the two open situations.** -/
theorem wait_rest (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e) :
    e.v+6*j.s.high < e.u+j.s.next.high ∨ openCases g j e := by
  obtain ⟨left,w,v,d,cost,band,why⟩ := WorkBand.settle g j e init h
  rcases why with first|⟨early,cut,_⟩
  · exact .inr ⟨left,w,v,d,cost,band,.inl first⟩
  rcases cut with ⟨b,u,a,t,k,bu,ub,tail,how,ua,_,run,_,_⟩|⟨t,b,u,n⟩
  · exact .inl (divide_paid init d band cost early bu ub tail how ua run)
  have fund := Sprout.funds j
  have room := Assembly.receiver.room g
  by_cases short : e.v ≤ t+(spareWait j.s:Time)*j.s.high
  · exact .inl (n.short fund room cost early short)
  by_cases whole : ∃ a, seedAt j.s w ≤ a ∧ a+2*j.s.high ≤ b ∧ Clear j e.y a b
  · obtain ⟨a,first,last,clear⟩ := whole
    exact .inl (intact_paid init d band cost early n first last clear)
  refine .inr ⟨left,w,v,d,cost,band,.inr ⟨early,t,b,u,n,?_,whole,not_le.mp short⟩⟩
  refine lt_of_le_of_ne n.prefixRow.1 ?_
  rintro rfl
  exact whole ⟨seedAt j.s w,le_rfl,(seed_date cost).le.trans n.prefixRow.2.1.1,
    clear_prefix n.prefixRow.2.1.2⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.clear_prefix
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_rest
