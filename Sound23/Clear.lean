module

public import Sound23.Turn
public import Sound23.Sundial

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
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}

/-- A clear suffix can be clipped to the actual guard.  The earlier launch
and the old row at M still supply the time and age estimates. -/
theorem clear_read {e : j.New} {r : Soundings.Row j e} {init : j.startBirth}
    {p : Soundings.Slot r init}
    (f : Soundings.Landing p b w₀ M a)
    (after : Strip j r.o (r.z+18*j.s.high) (r.z+18*j.s.high+200000*j.s.high) A)
    (lo : r.z+10000000000000*halfRead j.s ≤ A)
    (hi : A ≤ r.z+40000000000000000000*halfRead j.s)
    (Av : A ≤ r.T) (far : Far j r.o A)
    (_as : a ≤ s) (sb : s+2*j.s.high ≤ b) (clear : Clear j r.o s b) :
    Soundings.recentRead r := by
  have half := Span.wide j
  have pos := Damage.positive j.s
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have unit := Shoulder.unit j
  have left := f.left
  have base := f.room
  have late := f.less
  unfold length at base late
  have date := f.boundary
  obtain ⟨s',guarded,s'b,rows⟩ := cap date clear sb
  have rowB := (rows b ⟨le_self_add.trans s'b,le_rfl⟩).1
  have strip := f.strips b le_rfl rowB.cohort
  let t := r.z+18*j.s.high
  let N := ⌈t+200000*j.s.high+25000000000*j.s.high⌉₊
  have Nlo : t+200000*j.s.high+25000000000*j.s.high ≤ (N:Time) :=
    Nat.le_ceil _
  have Nhi : (N:Time) < r.z+18*j.s.high+200000*j.s.high+25000000000*j.s.high+1 :=
    Nat.ceil_lt_add_one zero_le
  have NA : (N:Time)+100000000000000000*j.s.high ≤ A := by
    rify at Nhi lo half unit pos ⊢
    linarith only [Nhi,lo,half,unit,pos]
  have bound : (N:Time) ≤ A := le_self_add.trans NA
  have path : Bridge (j:=j) ⟨r.o,e.a,r.T⟩ e.a s' b t (t+200000*j.s.high) A N := {
    toStrip := after
    band := Shoal.watched r
    oa := guarded
    before := s'b
    rows := rows
    bw := ((le_self_add.trans date.le).trans le_self_add).trans le_self_add
    start := Nlo
    cost := by
      rify at Nhi date unit pos ⊢
      linarith only [Nhi,date,unit,pos]
    stop := bound
    tv := bound.trans Av }
  have early : w₀+20000000000*j.s.high ≤ (M:Time) := by
    rify at base late half pos ⊢
    linarith only [base,late,half,pos]
  have near : A+j.s.high ≤ (M:Time)+j.s.next.high := by
    rify at left base late hi next half pos ⊢
    linarith only [left,base,late,hi,next,half,pos]
  obtain ⟨c,Mc,cA,got⟩ := path.captured strip early (f.earlier.trans (min_le_left _ _))
    f.row f.old NA le_rfl far near
  refine ⟨c,got,?_,cA.trans Av,?_⟩
  · rify at early Mc pos ⊢
    linarith only [early,Mc,pos,NNReal.coe_nonneg w₀]
  rify at left early Mc half pos ⊢
  linarith only [left,early,Mc,half,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
