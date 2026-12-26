module

public import Gacs.Paper.Frontier.ReceiptCoilPrimeBegin

/-! §18.4. The initial signal needs no pre-launch credit. Any uncredited change at the next bank is ruled out by the startup row. -/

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
variable (a : Sender A axis takeAt lo hi d q book) (old : NoCarry A axis takeAt lo hi d q)
include a old

theorem Sender.firstAck (on : d ≤ i) (short : i<q) (first : lo ≤ u)
    (posted : Birth A axis takeAt i p u w) (last : w ≤ hi)
    (late : w ≤ v) (final : v ≤ hi) (soon : v ≤ w+A.M.P.lower/16) :
    L v (i+1) ≠ some p := by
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
      (endAt : t ≤ hi) (_inTime : u < r+H)
      (call : PhysicalRead A (axis (i+1)) r t)
      (absent : L r (i+1) ≠ some p) (seen : L t (i+1) = some p) : False := by
    have early := (old _ pre u r t first after endAt call (fun eq => prev (eq.symm.trans seen))).le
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

theorem Sender.firstSignal (on : d ≤ i) (short : i<q) (low : lo ≤ u)
    (posted : Birth A axis takeAt i p u w) (last : w ≤ hi) :
    Signal A axis takeAt hi i w := by
  have low' := low.trans posted.began.before.le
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
  have out := a.firstAck old on short low posted last after.le (call.before.le.trans tlast) early
  have choice := a.step _ on (by omega) _ _ (low'.trans after.le) tlast call
  change L t i = some p
  rcases choice.choice with shift|⟨bad,_⟩|stay
  · rw [shift]
    simp [coast,m,out,show i ≠ q+p.home by omega]
  · rw [m] at bad; contradiction
  exact stay.stays.trans m

theorem Sender.firstPulse
    (first : lo ≤ u) (post : Birth A axis takeAt d p u w) (last : w ≤ hi) :
    Pulse A axis takeAt lo hi d q book w p ∧
      ∀ i, p.home < i → i < q → L w i ≠ some p := by
  have start := first.trans post.began.before.le
  have current := (a.log.data w ⟨start,last⟩).chart
  have dim := current.size
  refine ⟨⟨a.toRelay,start,last,?_,?_⟩,?_⟩
  · rw [post.home];exact post.step
  · rw [post.home];exact post.mark
  intro i high below seen
  have go := current.forwardTail le_rfl (post.home ▸ high : d < i) below seen post.home post.mark
  exact a.firstAck old le_rfl (by omega) first post last le_rfl last le_self_add go

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
