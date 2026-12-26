module

public import Gacs.Paper.Frontier.ReceiptCoilRepeat

/-! §18.4. Every sender obtains a real posted letter after an arbitrarily chosen earlier date. -/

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

theorem Sender.anyBirth (release : ClearTail A axis takeAt lo hi d q)
    (early : lo+2*H ≤ z) (zw : z ≤ w) (free : L z (q-1)=none)
    (room : offerBy q w H ≤ hi) (on : d ≤ i) (near : i<q) :
    ∃ u v p, w < u ∧ v ≤ offerBy q w H ∧ Birth A axis takeAt i p u v := by
  have paid : w ≤ offerBy q w H := le_self_add
  have width := a.span (le_self_add.trans (early.trans (zw.trans (paid.trans room))))
  have margin := leaseSlack (q:=q) (by omega) H
  have cost : nextBy q (w+H) H+56*(q.toNat:Time)*H ≤ offerBy q w H := by
    unfold nextBy offerBy
    calc
      _ ≤ w+(q.toNat:Time)*H+116*(q.toNat:Time)*H+56*(q.toNat:Time)*H := by gcongr
      _ = w+173*(q.toNat:Time)*H := by ring
      _ ≤ _ := by gcongr;norm_num
  obtain ⟨t,⟨after,before⟩,blank⟩ :=
    a.advance release early (zw.trans (show w ≤ w+H by exact le_self_add)) free
      (le_self_add.trans (cost.trans room))
  have enough : sentBy q i t H ≤ offerBy q w H :=
    (wholeSweep (by omega) (by omega)).trans ((add_le_add_left before _).trans cost)
  obtain ⟨u,v,p,_,rise,⟨_,vt⟩,born⟩ :=
    a.sweep on near (early.trans ((zw.trans le_self_add).trans after.le)) blank (enough.trans room)
  exact ⟨u,v,p,lt_of_add_lt_add_right (after.trans rise),vt.trans enough,born⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
