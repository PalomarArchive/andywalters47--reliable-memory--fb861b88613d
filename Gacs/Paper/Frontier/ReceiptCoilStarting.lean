module

public import Gacs.Paper.Frontier.ReceiptCoilShield

/-! §18.4. The leading member starts at an actual blank opening even with still occupied channels. It holds a signal long enough for an arbitrarily phased immediate predecessor. -/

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

theorem Sender.signal (on : d ≤ i) (short : i<q) (low : lo+H ≤ u)
    (posted : Birth A axis takeAt i p u w) (last : w ≤ hi) :
    Signal A axis takeAt hi i w := by
  have low' := (le_self_add.trans low).trans posted.began.before.le
  have shape := a.span (low'.trans last)
  have own := posted.home
  have r := a.run i on (by omega)
  refine ⟨last,posted.step,?_⟩
  intro v late final soon
  refine ⟨p,?_,own⟩
  refine two r (a.quick _ on short) (p:=fun v => takeAt i v = some p) low' posted.step
    posted.mark ?_ late final soon
  intro d t after early next tlast call
  have m : L d i = some p :=
    (congrArg (takeAt i) (throughout r.ground.regular.right next after.le call.before)).trans posted.mark
  have out := a.noAck on short low posted last after.le (call.before.le.trans tlast) early
  have choice := a.step _ on (by omega) _ _ (low'.trans after.le) tlast call
  change L t i = some p
  rcases choice.choice with shift|⟨bad,_⟩|stay
  · rw [shift]
    simp [coast,m,out,show i ≠ q+p.home by omega]
  · rw [m] at bad; contradiction
  exact stay.stays.trans m

def launchBy (q : ℤ) (w h : Time) := readyAt q w h + 2*h

theorem Sender.opens (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (room : launchBy q z H ≤ hi) :
    ∃ u v p, lo+H ≤ u ∧ z < u+H ∧ v ∈ Set.Ioc z (launchBy q z H) ∧
      Birth A axis takeAt (q-1) p u v := by
  have low := le_self_add.trans first
  have zt : z ≤ launchBy q z H := le_self_add.trans le_self_add
  have early := low.trans zt
  have dim := a.span (early.trans room)
  have run := a.run (q-1) (by omega) (by omega)
  have later : ∃ t ∈ Set.Icc z (launchBy q z H), L t (q-1) ≠ none := by
    by_contra! hold
    have pay : lo+2*H ≤ launchBy q z H := first.trans zt
    obtain ⟨u,v,left,date,vt,call,_,_⟩ :=
      a.toRelay.recent (i:=q-1) (by omega) (by omega) pay room
    have right := call.before.le.trans vt
    have when' : readyAt q z H ≤ u := (lt_of_add_lt_add_right date).le
    have empty := hold u ⟨le_self_add.trans when',right⟩
    have shine := a.toRelay.headReady low when' (right.trans room) free empty
      (fun v l h => hold v ⟨l,h.trans right⟩)
    obtain ⟨p,on,_⟩ := a.light _ (by omega) (by omega) u v left (vt.trans room) call empty shine
    rw [hold v ⟨(le_self_add.trans when').trans call.before.le,vt⟩] at on
    contradiction
  obtain ⟨t,⟨past,paid⟩,closed⟩ := later
  obtain ⟨u,v,zv,vt,pay,call,before,nonempty,sw,_⟩ :=
    broke run (ack:=fun x => takeAt (q-1) x ≠ none) low (not_not.mpr free)
      past (paid.trans room) closed
  rw [two_mul,←add_assoc] at first
  have left := (lt_of_add_lt_add_right (first.trans_lt pay)).le
  have endAt := vt.trans paid
  have last := endAt.trans room
  have prior := le_self_add.trans left
  have off : L u (q-1) = none := not_not.mp before
  have old := (a.log.data u ⟨prior,call.before.le.trans last⟩).chart
  have act := a.step (q-1) (by omega) (by omega) u v prior last call
  rcases act.choice with move|⟨_,_,p,hit,home⟩|rest
  · have empty := old.clean (i:=q-1-1) (by omega) (by omega) off
    apply False.elim;apply nonempty
    change L v (q-1) = none
    rw [move];simp [coast,off,empty]
  · exact ⟨u,v,p,left,pay,⟨zv,endAt⟩,home,call,sw,off,hit⟩
  exact False.elim (rest.old off)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
