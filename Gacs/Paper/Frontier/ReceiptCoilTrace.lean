module

public import Gacs.Paper.Frontier.ReceiptCoilCause

/-! §18.1. Trace a delaying mobile letter back one physical hop. Charging five upper dwells covers two real observations plus a change between them. -/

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
variable {c : ℤ}
local notation "base" => Sheet.rate (book w) c
local notation "warm" => fillTime q w H

variable (a : Threshold A axis takeAt lo hi d q book w c)
include a

theorem Threshold.traceBack (seen : L t i = some m) (mobile : i < q+m.home)
    (priorTag : base < (book t).rate i) (late : warm+5*H ≤ t) (last : t ≤ hi) :
    ∃ u, warm ≤ u ∧ u < t ∧ t < u+5*H ∧
      ((L u (i-1) = some m ∧ (book t).rate i ≤ (book u).rate (i-1)) ∨
        ∃ b, L u (i+1) = some b ∧ i+1 < q+b.home ∧ (book t).rate i < (book u).rate (i+1)) := by
  have sum (z : Time) : z+5*H = z+H+2*H+2*H := by ring
  have bound : warm+H+2*H+2*H ≤ t := (sum warm).symm.le.trans late
  have first : warm+2*H ≤ t := (add_le_add_left
    (le_self_add.trans le_self_add : warm ≤ warm+H+2*H) _).trans bound
  have lower : lo ≤ warm := a.since.trans le_self_add
  have state := (a.log.data t ⟨lower.trans (le_self_add.trans late),last⟩).chart
  have low := (state.lower seen).trans (state.bounded seen).passed
  have high := (state.bounded seen).stop
  have on : inside d q i := ⟨low,by omega⟩
  obtain ⟨u,v,early,date,vt,call,_,out⟩ := a.toRelay.recent low (by omega)
    ((add_le_add_left lower _).trans first) last
  have paid := (lt_of_add_lt_add_right (bound.trans_lt date)).le
  have wu : warm ≤ u := (le_self_add.trans le_self_add).trans paid
  have ut := call.before.trans_le vt
  have cost : t < u+5*H := by
    rw [sum];exact date.trans_le (add_le_add_left (le_self_add.trans le_self_add) _)
  have prev := (a.log.moves _ _ (early.trans call.before.le) vt last).mono _ on
  rcases a.causes wu (vt.trans last) call (out.symm.trans seen) mobile
      (priorTag.trans_le prev) with ⟨origin,eq⟩|⟨current,no,paidAt⟩
  · exact ⟨u,wu,ut,cost,.inl ⟨origin,prev.trans_eq eq.symm⟩⟩
  have less := prev.trans_eq paidAt.symm
  obtain ⟨e,k,r,recent,ku,tryAt,_,same⟩ := a.toRelay.recent
    (i:=i+1) (by omega) (by omega)
    ((add_le_add_left (lower.trans le_self_add) _).trans paid) (ut.le.trans last)
  have we := (lt_of_add_lt_add_right (paid.trans_lt recent)).le
  have eu := tryAt.before.trans_le ku
  by_cases held : L e i = some m
  · obtain ack|⟨b,tag,go,newer⟩ := a.toRelay.offer r (ku.trans (ut.le.trans last)) tryAt held mobile
    · exact False.elim (no (same.trans ack))
    have mono := (a.log.moves e u r eu.le (ut.le.trans last)).mono _ on
    refine ⟨e,le_self_add.trans we,eu.trans ut,?_,.inr ⟨b,tag,go,(less.trans mono).trans_lt newer⟩⟩
    rw [sum]
    exact date.trans (add_lt_add_left (recent.trans_le
      (add_le_add_left le_self_add _)) _)
  obtain ⟨n,wn,nu,after,found,weight⟩ := a.emerged current mobile (priorTag.trans_le less)
    we eu.le (ut.le.trans last) held
  refine ⟨n,wn,nu.trans ut,?_,.inl ⟨found,less.trans weight⟩⟩
  rw [sum]
  exact date.trans (add_lt_add_left (recent.trans (add_lt_add_left after _)) _)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


