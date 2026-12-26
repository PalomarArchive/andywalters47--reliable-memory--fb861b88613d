module

public import Gacs.Paper.Frontier.ReceiptCoilStarting

/-! §18.4. One visit to the edge activates every preceding sender via a sequence of real calls. No bound on the relative phase is assumed. -/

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

def BirthBy (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo z : Time) (i : ℤ) (deadline : Time) :=
  ∃ u v p, lo+A.M.P.upper ≤ u ∧ z < u+A.M.P.upper ∧ v ∈ Set.Ioc z deadline ∧
    Birth A axis takeAt i p u v

theorem Sender.nextOrigin (on : d ≤ i) (near : i+1 < q)
    (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (after : z ≤ w) (signal : Signal A axis takeAt hi (i+1) w)
    (room : w+2*H ≤ hi) :
    BirthBy A axis takeAt lo z i (w+2*H) := by
  have initial : lo ≤ z := le_self_add.trans first
  have low := initial.trans after
  have width := a.span (low.trans signal.live)
  have col := a.run i on (by omega)
  have silent := (a.log.data z ⟨initial,after.trans signal.live⟩).chart.clean on (by omega) free
  suffices ∃ x ∈ Set.Icc z (w+2*H), Own (L x i) i by
    obtain ⟨x,⟨early,latest⟩,p,hit,home⟩ := this
    rw [two_mul,←add_assoc] at first
    obtain ⟨u,v,_,paid,dates,posted⟩ :=
      a.born on (by omega) (le_self_add.trans first) early (latest.trans room)
      hit (by rw [silent];simp) home
    exact ⟨u,v,p,(lt_of_add_lt_add_right (first.trans_lt paid)).le,paid,
      ⟨dates.1,dates.2.trans latest⟩,posted⟩
  rw [two_mul,←add_assoc] at room ⊢
  obtain ⟨b,start,limit⟩ := nextWithin col low (le_self_add.trans room)
  have earlier := add_le_add_left limit H
  obtain ⟨v,edge,step⟩ := nextWithin col (low.trans start.1.le) (earlier.trans room)
  have endAt := step.trans earlier
  have last := endAt.trans room
  obtain ⟨u,bu,soon,call⟩ :=
    MailTime.call col (a.quick _ on (by omega)) (low.trans start.1.le) last start.2.1 edge
  have gu := start.1.trans bu
  have early := low.trans gu.le
  have val := call.before.le.trans last
  have span : u < w+2*A.M.P.lower := by
    refine soon.trans_lt ((add_le_add_left limit _).trans_lt ?_)
    rw [add_assoc]
    exact add_lt_add_right (earlyEnough A a.ratio) _
  obtain ⟨p,seen,home⟩ := signal.owned u gu.le val span
  cases old : L u i with
  | none =>
    obtain ⟨b,h,y⟩ := a.light i on (by omega) _ _ early last call old (.inr ⟨p,seen,home⟩)
    exact ⟨v,⟨after.trans (gu.le.trans call.before.le),endAt⟩,b,h,y⟩
  | some b =>
    have current := (a.log.data u ⟨early,val⟩).chart
    have his := (current.bounded old).passed
    have pair := current.joined i b p old seen
    have owner : b.home=i := by
      rcases pair with (rfl|order)|endAt|⟨_,_,_,_⟩ <;> omega
    exact ⟨u,⟨after.trans gu.le,call.before.le.trans endAt⟩,b,old,owner⟩

def sentBy (q i : ℤ) (z h : Time) := launchBy q z h + ((q-1-i).toNat:Time)*(2*h)

theorem Sender.sweep {i : ℤ} (on : d ≤ i) (near : i<q)
    (first : lo+2*H ≤ z) (free : L z (q-1)=none)
    (room : sentBy q i z H ≤ hi) :
    BirthBy A axis takeAt lo z i (sentBy q i z H) := by
  rcases (show i≤q-1 by omega).eq_or_lt with n|below
  · subst i
    have eq : sentBy q (q-1) z H = launchBy q z H := by simp [sentBy]
    rw [eq] at room ⊢
    exact a.opens first free room
  have cost : sentBy q i z H = sentBy q (i+1) z H + 2*H := by
    unfold sentBy
    rw [show (q-1-i).toNat=(q-1-(i+1)).toNat+1 by omega,Nat.cast_add,Nat.cast_one];ring
  rw [cost] at room ⊢
  obtain ⟨u,v,p,early,paid,time,put⟩ := Sender.sweep
    (i:=i+1) (by omega) (by omega) first free (le_self_add.trans room)
  have small := add_le_add_left time.2 (2*H)
  have signal := a.signal (by omega) (by omega) early put
    (time.2.trans (le_self_add.trans room))
  obtain ⟨a,b,c,low,charge,h,put'⟩ := a.nextOrigin on (by omega) first free time.1.le signal
    (small.trans room)
  exact ⟨a,b,c,low,charge,⟨h.1,h.2.trans small⟩,put'⟩
termination_by (q-1-i).toNat
decreasing_by omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
