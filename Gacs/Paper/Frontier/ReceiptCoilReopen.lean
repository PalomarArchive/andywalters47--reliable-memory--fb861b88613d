module

public import Gacs.Paper.Frontier.ReceiptCoilCrossed

/-! §18.4. A rear posting forces a later blank switch at the leading member within 60 extended lengths in upper dwells. -/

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

theorem Sender.clearAgain (release : ClearTail A axis takeAt lo hi d q)
    (home : p.home=d)
    (wave : Pulse A axis takeAt lo hi d q book w p)
    (clear : ∀ m, p.home < m → m < q → L w m ≠ some p)
    (last : drainDate q w H ≤ hi) :
    ∃ z ∈ Set.Ioc w (drainDate q w H), switch A.h (axis (q-1)) z ∧ L z (q-1) = none := by
  have width := wave.startAt
  have mid : w+54*(q.toNat:Time)*H ≤ drainDate q w H := by
    unfold drainDate; gcongr; norm_num
  obtain ⟨v,⟨wv,paid⟩,sw,seen,rate⟩ := wave.byDate clear
    (i:=q-1) (fun n x y => clear _ x (by omega)) (by omega) (by omega)
    (headPaid (by omega)) (mid.trans last)
  have first := wave.since.trans wv
  have final := paid.trans mid
  have prize := roomToDrain (n:=(q-1-1+1-d).toNat) (by omega) (by omega) paid
  have ready : readyAt q w H ≤ w+54*(q.toNat:Time)*H := by
    unfold readyAt; gcongr; norm_num
  have also := roomToDrain (n:=0) (by omega) (by omega) ready
  simp only [Nat.cast_zero,zero_mul,add_zero] at also
  suffices ∃ s ∈ Set.Icc v (drainDate q w H), L s (q-1) = none by
    obtain ⟨s,⟨vs,early⟩,blank⟩ := this
    have run := a.run (q-1) (by omega) (by omega)
    obtain ⟨u,t,zv,vt,_,_,_,put,actual,_⟩ :=
      broke run (ack:=fun x => takeAt (q-1) x = none)
        first (by change L v (q-1) ≠ none;rw [seen];simp) vs (early.trans last) blank
    exact ⟨t,⟨wv.trans_lt zv,vt.trans early⟩,actual,put⟩
  by_contra! busy
  have steady (t : Time) (low : v ≤ t) (endAt : t ≤ drainDate q w H) : L t (q-1)=some p :=
    a.stuck home first sw seen low (endAt.trans last)
      (fun z l h => busy z ⟨l,h.trans endAt⟩)
  have after : lo+2*H ≤ drainDate q w H :=
    (add_le_add_left (wave.since.trans (show w ≤ readyAt q w H by exact le_self_add)) (2*H)).trans
      (le_self_add.trans also)
  obtain ⟨u,b,left,date,stop,call,_,val⟩ :=
    a.toRelay.recent (i:=q-1) (by omega) (by omega) after last
  have early := (lt_of_add_lt_add_right (prize.trans_lt date)).le
  have live := (lt_of_add_lt_add_right (also.trans_lt date)).le
  have ub := call.before.le.trans stop
  have endAt := ub.trans last
  have front := le_self_add.trans early
  have before := le_self_add.trans front
  have rear := a.drained (i:=q-1-1) home (by omega) (by omega) first front endAt
    (fun _ l h => steady _ l (h.trans ub))
  have ack := a.crossed wave clear wv ((add_le_add_left le_self_add _).trans early)
    endAt (rate (by omega)) live (fun _ l h => steady _ l (h.trans ub))
  exact busy _ ⟨final,le_rfl⟩
    (val.trans (release left (stop.trans last) call home (steady _ before ub) rear ack))


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
