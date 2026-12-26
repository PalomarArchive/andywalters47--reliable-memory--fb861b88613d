module

public import Gacs.Paper.Frontier.ReceiptCoilSealLicense

/-! VERIFIER #4309. §§18–19. In a continuously occupied sender head interval, the last launch is recent. The proof charges the real rear awakening and subsequent release. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200

set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
variable (a : Sender A axis takeAt lo hi d q book) (old : NoCarry A axis takeAt lo hi d q)
include a old


theorem Sender.recentBlank (free : L lo (q-1)=none)
    (release : ClearTail A axis takeAt lo hi d q)
    (grid : discrete A.h) (unit : 1 ≤ H)
    (span : lo ≤ hi) (on : d ≤ i) (bound : i < q) (seen : L hi i = some p) :
    ∃ x ∈ Set.Icc lo hi, L x (q-1) = none ∧ hi ≤ x+H+62*(q.toNat:Time)*H := by
  cases eq : L hi (q-1) with
  | none =>
    have e := (a.log.data hi ⟨span,le_rfl⟩).chart.clean on bound eq
    rw [e] at seen
    contradiction
  | some mark =>
    obtain ⟨x,date,w,⟨_,byEnd⟩,air,lit,standby,hits,step⟩ :=
      a.latestStart old le_rfl free span le_rfl eq grid unit
    refine ⟨x,date,air,?_⟩
    by_contra! long
    have width := a.span span
    have price : drainDate q (propBy q d w H) H ≤ x+H+62*(q.toNat:Time)*H := by
      have m : (q-1-d).toNat ≤ q.toNat := by omega
      calc
        _ ≤ (x+H+(q.toNat:Time)*(2*H)) + 60*(q.toNat:Time)*H := by
          unfold drainDate propBy
          gcongr
        _ = _ := by ring
    obtain ⟨u,v,b,early,⟨late,done⟩,post⟩ :=
      a.firstAwake old (i:=d) le_rfl (by omega) date.1 air lit
        (le_self_add.trans (price.trans long.le))
    have atLeast : w ≤ v := by
      by_contra! early'
      have time := done.trans (le_self_add.trans (price.trans long.le))
      have silent := (a.log.data v ⟨date.1.trans late.le,time⟩).chart.clean le_rfl
        (by omega) (standby _ ⟨late.le,early'⟩)
      exact Option.some_ne_none _ (post.mark.symm.trans silent)
    have endAt : drainDate q v H ≤ hi := (add_le_add_left done _).trans (price.trans long.le)
    obtain ⟨wave,clear⟩ := a.firstPulse old early post (le_self_add.trans endAt)
    obtain ⟨z,⟨later,finish⟩,_,blank⟩ := a.clearAgain release post.home wave clear endAt
    exact hits z ⟨atLeast.trans later.le,finish.trans endAt⟩ blank

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
