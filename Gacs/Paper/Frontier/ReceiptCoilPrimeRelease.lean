module

public import Gacs.Paper.Frontier.ReceiptCoilPrimeLatest

/-! §18.4. If the first wave is already in progress after two dwells, activate the real tail and use its final acknowledgment. -/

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

theorem Sender.firstRelease (free : L lo (q-1)=none)
    (release : ClearTail A axis takeAt lo hi d q)
    (grid : discrete A.h) (unit : 1 ≤ H)
    (room : lo+2*H+62*(q.toNat:Time)*H ≤ hi) :
    ∃ z ∈ Set.Icc (lo+2*H) (lo+2*H+62*(q.toNat:Time)*H), L z (q-1)=none := by
  have live : lo+2*H ≤ hi := le_self_add.trans room
  have width := a.span (le_self_add.trans live)
  cases openAt : L (lo+2*H) (q-1) with
  | none => exact ⟨_,⟨le_rfl,le_self_add⟩,openAt⟩
  | some p =>
    obtain ⟨x,⟨prior,_⟩,w,⟨_,byEnd⟩,air,lit,standby,hits,_⟩ :=
      a.latestStart old le_rfl free le_self_add live openAt grid unit
    have price : drainDate q (propBy q d w H) H ≤ lo+2*H+62*(q.toNat:Time)*H := by
      have m : (q-1-d).toNat ≤ q.toNat := by omega
      calc
        _ ≤ (lo+2*H+(q.toNat:Time)*(2*H)) + 60*(q.toNat:Time)*H := by
          unfold drainDate propBy
          gcongr
        _ = _ := by ring
    obtain ⟨u,v,b,early,⟨late,done⟩,post⟩ :=
      a.firstAwake old (i:=d) le_rfl (by omega) prior air lit
        (le_self_add.trans (price.trans room))
    have atLeast : w ≤ v := by
      by_contra! early'
      have time := done.trans (le_self_add.trans (price.trans room))
      have silent := (a.log.data v ⟨prior.trans late.le,time⟩).chart.clean le_rfl
        (by omega) (standby _ ⟨late.le,early'⟩)
      exact Option.some_ne_none _ (post.mark.symm.trans silent)
    have endAt : drainDate q v H ≤ lo+2*H+62*(q.toNat:Time)*H :=
      (add_le_add_left done _).trans price
    obtain ⟨wave,clear⟩ := a.firstPulse old early post (le_self_add.trans (endAt.trans room))
    obtain ⟨z,⟨later,finish⟩,_,blank⟩ :=
      a.clearAgain release post.home wave clear (endAt.trans room)
    have long : lo+2*H < z :=
      lt_of_not_ge (fun e => hits z ⟨atLeast.trans later.le,e⟩ blank)
    exact ⟨z,⟨long.le,finish.trans endAt⟩,blank⟩

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
