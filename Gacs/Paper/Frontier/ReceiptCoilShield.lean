module

public import Gacs.Paper.Frontier.ReceiptCoilFront

/-! §18.4. A newly triggered sender cannot see its own receipt prematurely. Calls already in flight are handled at the original posting observation, even on the first nonmember relay. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable (a : Sender A axis takeAt lo hi d q book)
include a

theorem Sender.blankRear {z : Time} (on : d ≤ i) (short : i<q)
    (early : lo ≤ z) (last : t ≤ hi)
    (old : L z i = none) (call : PhysicalRead A (axis (i+1)) z t)
    (home : p.home = i) (notYet : L z (i+1) ≠ some p) : L t (i+1) ≠ some p := by
  have span := a.span (early.trans (call.before.le.trans last))
  have gate := a.step (i+1) (by omega) (by omega) _ _ early last call
  intro found
  rcases gate.choice with motion|⟨_,_,b,put,own⟩|pause
  · rw [motion,coast,add_sub_cancel_right,old] at found
    cases eq : L z (i+1) with
    | none => rw [eq] at found;simp at found
    | some y =>
      rw [eq] at found;dsimp only at found
      split at found
      · contradiction
      exact notYet (eq.trans found)
  · cases Option.some.inj (put.symm.trans found)
    omega
  exact notYet (pause.stays.symm.trans found)

theorem Sender.noAck (on : d ≤ i) (short : i<q) (low : lo+H ≤ u)
    (posted : Birth A axis takeAt i p u w) (last : w ≤ hi)
    (late : w ≤ v) (final : v ≤ hi) (soon : v ≤ w+A.M.P.lower/16) :
    L v (i+1) ≠ some p := by
  have first := le_self_add.trans low
  have time := posted.began.before.le.trans last
  have left := a.span (first.trans time)
  have own := posted.home
  have light := (a.put on short first last posted.began posted.mark
    (by rw [posted.vacant];simp) posted.home).2
  have prev : L u (i+1) ≠ some p := by
    intro seen
    rcases light with ⟨_,_,air|⟨b,z,front⟩⟩|⟨b,z,front⟩
    · rw [air] at seen;contradiction
    · cases Option.some.inj (z.symm.trans seen);omega
    cases Option.some.inj (z.symm.trans seen);omega
  have pre : inside d q (i+1) := ⟨by omega,by omega⟩
  have peer := a.run _ pre.1 (by have := pre.2;omega)
  have impossible (r t : Time) (before : r < w) (after : u < t)
      (endAt : t ≤ hi) (inTime : u < r+H)
      (call : PhysicalRead A (axis (i+1)) r t)
      (absent : L r (i+1) ≠ some p) (seen : L t (i+1) = some p) : False := by
    have early := (lt_of_add_lt_add_right (low.trans_lt inTime)).le
    rcases le_total u r with eq|back
    · have frozen : L r i = none :=
        (congrArg (takeAt i) (posted.began.held r eq before)).trans posted.vacant
      exact a.blankRear on short early endAt frozen call own absent seen
    obtain ⟨m,snap,wait⟩ := a.pending u first time
    have move := wait _ pre r t early back after endAt call
    rw [seen] at move
    have e := move.east (by omega)
    obtain ⟨n,hole⟩ := snap.empty ⟨on,by omega⟩ posted.vacant
    rw [add_sub_cancel_right,hole] at e
    simp only [update] at e
    rcases e.2.2 with same|⟨_,⟨b,eq,now|⟨_,next⟩⟩|⟨_,_,bad⟩⟩
    · apply prev;rw [←snap.exactAt _ pre,←same];rfl
    · contradiction
    · have := snap.fillAt pre move next (p:=p) rfl
      omega
    contradiction
  have main : L w (i+1) ≠ some p := by
    intro seen
    obtain ⟨r,t,ut,tw,h,call,off,put⟩ :=
      arose peer (ack:=fun z => takeAt (i+1) z = some p) first prev posted.began.before.le last seen
    exact impossible r t (call.before.trans_le tw) ut (tw.trans last) h call off put
  intro seen
  have actual := first.trans posted.began.before.le
  obtain ⟨r,t,rw,wt,tv,room,call,off,put⟩ :=
    priorSource peer (ack:=fun z => takeAt (i+1) z = some p) actual main late final soon seen
  exact impossible r t rw (posted.began.before.trans wt) (tv.trans final)
    (posted.began.before.trans room) call off put


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
