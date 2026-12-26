module

public import Return21.Edition
public import Gacs.Paper.Frontier.DuetImpactRetain
public import Gacs.Paper.Frontier.DuetRegrants
public import Gacs.Paper.Frontier.RainGlassSigned
public import Gacs.Paper.Frontier.DuetLetterRead

/-! Each repaired home member starts young enough to preserve the print.
A call pending at the vote is covered by the seed of localHold. This part
requires only a terminal cohort, without any later decoding assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k : ℕ} {dye : Bool}


theorem ReturnRow.letters (seed : ReturnRow j o p b t a w dye)
    (source : FreshSource j o p x b t) (row : cohort j.r j.h o t)
    (soon : t < w+(j.s.compute:Time)*j.s.low) :
    Duet.Letters (g:=g) j o t (inkAt j o w) (fun _ => 0) := by
  let A := Ribbon.receiver305 g
  have ahead := seed.floor.trans (le_self_add.trans seed.past.le)
  have pw := seed.start.trans (le_self_add.trans seed.past.le)
  obtain ⟨z,book,two⟩ := seed.execute
  intro f away k i
  have ed := seed.edition source row f away k
  have site : i < j.s.Q := Scalar.inside A.scale f k
  have watch : Watch (a:=A) j o i w t := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l on u early cone
      exact seed.window.view cone.date ((pw.trans early.le).trans le_self_add)
        (ahead.trans early.le) on
    intro l on
    have old := ((seed.voted l on).1.1 w seed.past le_rfl).1
    exact ⟨old.live,old.former⟩
  have charged (q : Time) (begin₀ : w ≤ q) (finish : q ≤ t)
      (home : belonging j.A o (Splice.pitch j o i) q) :
      posAge j (Splice.pitch j o i) q < j.s.compute := by
    have arrivesAt : arrives j.s i i q t := by simpa [arrives] using finish
    have paid := regrants A j watch i site q begin₀ arrivesAt home
    by_contra! late
    exact (paid.trans_lt (finish.trans_lt soon)).not_ge
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr late) zero_le) _)
  have held := Impact.localHold ed (watch.seed i site)
    (fun _ ht _ q start read _ => charged q start (read.before.le.trans ht.2)) (Scalar.rail j.s f)
  exact held.trans (Glass.dated A j book two f k)

theorem FreshReturn.letters (fresh : FreshReturn j o t) (row : cohort j.r j.h o t) :
    ∃ d, Duet.Letters (g:=g) j o t d (fun _ => 0) := by
  obtain ⟨p,x,b,source,limit⟩ := fresh
  obtain ⟨a,w,d,seed,_⟩ := source.datedSource
  have soon : t < w+(j.s.compute:Time)*j.s.low := by
    rw [←seed.date,add_right_comm w] at limit
    exact lt_of_add_lt_add_right limit
  exact ⟨_,seed.letters source row soon⟩

end
end Gacs.Paper.Frontier.Cradle.Glass

