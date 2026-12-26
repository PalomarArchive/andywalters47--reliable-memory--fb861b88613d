module

public import Spent21.Result
public import Band21.Result
public import Blank22.Price
public import Tide23.Pin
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


theorem ReturnRow.retainPaint (seed : ReturnRow j o p b t a w dye)
    (source : FreshSource j o p x b t) (row : cohort j.r j.h o t)
    (soon : t < w+(j.s.compute:Time)*j.s.low) :
    ∀ d, Duet.Letters (g:=g) j o w d (fun _ => 0) →
      Duet.Letters (g:=g) j o t d (fun _ => 0) := by
  let A := Ribbon.receiver305 g
  have ahead := seed.floor.trans (le_self_add.trans seed.past.le)
  have pw := seed.start.trans (le_self_add.trans seed.past.le)
  intro d emitted f away k i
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
  exact held.trans (emitted f away k)

open Ridge Ridge.Barrier Blank Stage Stage.Ballot Stage.Pending

/-- On a real new capture in a clear child band the stored print at b−1033β
is the entire decoded word. Supply only the actual printed bits to specialize
this to a different emitted color. -/
theorem dryPaint (init : j.startBirth) (seen : MailTime.seen g j) (e : j.New)
    (own : LastOwner (g:=g) j e.x x b e.v) (short : e.v ≤ b+9000000*halfRead j.s)
    (clear : j.clearBand e.x e.a e.v) :
    ∃ p a w u, u+500*(j.s.Q:Time)*j.s.high = b ∧ u < b ∧
      let cell := atCell j.A ⟨x,u⟩
      Twelve.colony x cell.toHead = e.x ∧ Mature cell (768*j.s.Q) ∧ beforeFinish cell ∧
      ReturnRow j e.x p b e.v a w cell.color ∧
      ∀ d, Duet.Letters (g:=g) j e.x w d (fun _ => 0) → j.U.L.present e.read := by
  have row := e.cap.1.2.2
  have fee := reserveCost j
  have pos := Damage.positive j.s
  have wide := Blank.room j
  have limit := bandCharge j e.a
  have clock := duration j
  have gap : e.a+j.s.next.high < e.v := e.late
  have given : bandEnd j e.a+1200*halfRead j.s ≤ b := by
    rify at fee pos wide limit short clock gap ⊢
    linarith only [fee,pos,wide,limit,short,clock,gap]
  obtain ⟨p,early,broken⟩ := break_in_band clear (le_self_add.trans (given.trans own.2.1))
  have lead := (add_le_add_left early _).trans given
  have src : FreshSource j e.x p x b e.v := ⟨broken.window,by rw [mul_assoc]; exact lead,own⟩
  obtain ⟨a,w,_,seed,u,date,prev,base,old,role,rfl⟩ := src.datedSource
  have soon : e.v < w+(j.s.compute:Time)*j.s.low := by
    by_contra! long
    obtain ⟨q,n,stock⟩ := src.lastStock row seed.late
    obtain ⟨c,bc,ct,cap,present⟩ := seed.occupied src init row stock long broken
    have pb := le_self_add.trans src.paid
    apply renewed_exclusion g j init seen e
    exact ⟨e.a,c,broken.dry,(add_le_add_left le_self_add _).trans
      (broken.paid.trans (pb.trans bc)),ct,cap,
      fun _ date => src.toReturnWindow.noConversion stock pb bc cap.1.2.2 date,.inl present⟩
  have read (d : Bool) (ink : Duet.Letters (g:=g) j e.x e.v d (fun _ => 0)) :
      j.U.L.present e.read := ink.there
  exact ⟨p,a,w,u,date,prev,base,old,role,seed,
    fun d emitted => read d (seed.retainPaint src row soon d emitted)⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
