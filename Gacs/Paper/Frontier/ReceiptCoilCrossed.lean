module

public import Gacs.Paper.Frontier.ReceiptCoilRetire

/-! §18.4. The receiver or first arm slot has to admit the rear copy once all stronger contenders have cleared. -/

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

theorem Sender.crossed
    (wave : Pulse A axis takeAt lo hi d q book w p)
    (clear : ∀ m, p.home < m → m < q → L w m ≠ some p)
    (after : w ≤ v) (paid : v+2*H ≤ t) (last : t ≤ hi)
    (weight : (book v).rate (q-1) = fee book w p)
    (late : readyAt q w H+2*H ≤ t)
    (steady : ∀ s, v ≤ s → s ≤ t → L s (q-1)=some p) :
    L t q = some p := by
  have dim := wave.startAt
  have first := wave.since.trans after
  have endAt := le_self_add.trans paid
  have bound := add_le_add_left first (2*H)
  obtain ⟨u,b,left,date,stop,call,_,val⟩ :=
    a.toRelay.recent (i:=q) (by omega) (by omega) (bound.trans paid) last
  have early := (lt_of_add_lt_add_right (paid.trans_lt date)).le
  have good := (lt_of_add_lt_add_right (late.trans_lt date)).le
  have ut := call.before.le.trans stop
  have rank : (book u).rate (q-1) = fee book w p :=
    ((a.log.moves _ _ first early (ut.trans last)).still
      (a.log.data _ ⟨first,endAt.trans last⟩)
      (i:=q-1) ⟨by omega,by omega⟩
      (fun u l h => (steady u l (h.trans ut)).trans (steady v le_rfl endAt).symm)
      early).2.trans weight
  have got := a.toRelay.offer (i:=q-1) left (stop.trans last) (by rwa [sub_add_cancel])
    (steady _ early ut) (by omega)
  rw [sub_add_cancel] at got
  rcases got with bit|⟨c,found,go,big⟩
  · exact val.trans bit
  rw [rank] at big
  exact False.elim (big.not_ge ((wave.threshold clear).cleared good (ut.trans last) found go))

def drainDate (q : ℤ) (w h : Time) := w+60*(q.toNat:Time)*h

omit a in
theorem roomToDrain {v w : Time} {q : ℤ} {h : Time} {n : ℕ}
    (high : 2 ≤ q) (short : n ≤ q.toNat)
    (late : v ≤ w+54*(q.toNat:Time)*h) :
    v+(n:Time)*(2*h)+2*h+2*h ≤ drainDate q w h := by
  have spare := leaseSlack high h
  calc
    _ ≤ (w+54*(q.toNat:Time)*h)+(q.toNat:Time)*(2*h)+
        2*((q.toNat:Time)*h)+2*((q.toNat:Time)*h) := by gcongr
    _ = _ := by unfold drainDate;ring

omit a in
theorem headPaid {p : Token} {q : ℤ} {w h : Time} (on : 0 ≤ p.home) :
    readyAt q w h+(wind (q-1) p:Time)*(2*h) ≤ w+54*(q.toNat:Time)*h := by
  have e : wind (q-1) p ≤ q.toNat := by unfold wind;omega
  calc
    _ ≤ readyAt q w h+(q.toNat:Time)*(2*h) := by gcongr
    _ = _ := by unfold readyAt;ring


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
