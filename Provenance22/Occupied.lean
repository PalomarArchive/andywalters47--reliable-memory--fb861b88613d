module

public import Provenance22.Seed

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Provenance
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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem lookback (j : MachineStage g) : attribSpan j.s = 846302829*halfRead j.s := by
  have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
    unfold attribSpan destruction tau attribUnits
    push_cast
    ring
  rw [cost,show attribUnits=846302829 by decide]
  unfold halfRead
  push_cast
  ring

/-- The clear interval pays for an earlier capture when the most
recent physical owner is near its beginning. -/
theorem early (init : j.startBirth) (owner : LastOwner (g:=g) j o x b c)
    (stamp : captures j.r j.h o c) (clear : j.clearBand o d c)
    (room : d+j.s.next.high ≤ c+203*j.s.high)
    (start : b ≤ d+100000000000000000000*halfRead j.s) :
    j.U.L.present (RawPrint j o c) := by
  let w := d+1000000000000000000000*halfRead j.s
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have cutoff : max b (d+10*j.s.high)+1202*halfRead j.s ≤ w := by
    have max₀ : max b (d+10*j.s.high) ≤ d+100000000000000000000*halfRead j.s := by
      refine max_le start ?_
      rify at pos wide ⊢;linarith only [pos,wide]
    generalize max b (d+10*j.s.high) = B at max₀ ⊢
    unfold w
    rify at max₀ pos wide ⊢;linarith only [max₀,pos,wide]
  have past : Spent (g:=g) j o w c :=
    fun v date => Blackout.spent stamp.1.2.2 owner clear le_rfl v ⟨cutoff.trans date.1,date.2⟩
  have warm : d+10*j.s.high ≤ w := (le_max_right _ _).trans (le_self_add.trans cutoff)
  have strip : Thrust.Strip j o d w c := ⟨init,clear,warm,past,stamp.1.2.2⟩
  have time : w+j.s.next.high ≤ c+1000000000000000000000000000000*halfRead j.s := by
    unfold w
    rify at room pos wide ⊢;linarith only [room,pos,wide]
  obtain ⟨u,wu,uc,prev⟩ := strip.capture time
  have fee : d+attribSpan j.s+56000010*j.s.high ≤ w := by
    rw [lookback]
    unfold w
    rify at pos wide ⊢;linarith only [pos,wide]
  have occupied := earlier_occupied clear (fee.trans wu.le) uc prev stamp
    (fun t date => past t ⟨wu.le.trans date.1,date.2⟩)
  exact (congrArg j.U.L.present (Nineteen.raw_at j.r j.h j.gridline stamp)).mp occupied

/-- All three positions of the last owner, at a single final stamp.
Only the band ending at c has to be clear. -/
theorem occupied (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (own : LastOwner (g:=g) j e.x x b e.v) (before : b ≤ c)
    (clear : j.clearBand e.x d c) (room : d+j.s.next.high ≤ c+203*j.s.high) :
    j.U.L.present (RawPrint j e.x c) := by
  have owner : LastOwner (g:=g) j e.x x b c :=
    ⟨own.1,before,fun y t h => own.2.2 y t (h.trans last.strict.le)⟩
  rcases le_or_gt b (d+100000000000000000000*halfRead j.s) with first|paid
  · exact early init owner last.stamp clear room first
  rcases le_or_gt (d+102*Blank.cycleCost j) b with plenty|short
  · exact source_occupied init last own before clear plenty
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have price := Blank.duration j
  have fee := Blank.reserveCost j
  refine middle init owner last.stamp clear ?_ ?_ ?_
  · rify at paid pos wide ⊢;linarith only [paid,pos,wide]
  · rw [lookback]
    rify at paid pos wide ⊢;linarith only [paid,pos,wide]
  rify at pos wide room short price fee ⊢;linarith only [pos,wide,room,short,price,fee]

theorem prior_room (j : MachineStage g) (young : j.s.next.high < c+3*j.s.high) :
    c-j.s.next.high+200*j.s.high+j.s.next.high ≤ c+203*j.s.high := by
  have pos := Damage.positive j.s
  rcases le_total c j.s.next.high with lt|ge
  · rw [tsub_eq_zero_of_le lt]
    rify at pos young ⊢;linarith only [young,pos]
  have eq := tsub_add_cancel_of_le ge
  rify at eq pos ⊢;linarith only [eq,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Provenance
