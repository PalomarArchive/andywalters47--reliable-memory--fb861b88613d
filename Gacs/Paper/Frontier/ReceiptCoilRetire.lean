module

public import Gacs.Paper.Frontier.ReceiptCoilLast

/-! §18.4. A rear-origin stamp persistent at the leading member forces a vacant sender bank behind it within two upper dwells per pitch. -/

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

theorem Sender.retire (home : p.home=d) (on : d ≤ i) (short : i+1<q)
    (first : lo ≤ u) (done : t ≤ hi) (call : PhysicalRead A (axis i) u t)
    (seen : L u (q-1) = some p) (rear : L u (i-1) = none) :
    L t i=none := by
  have m := (a.log.data u ⟨first,call.before.le.trans done⟩).chart
  have start := m.start
  have gate := a.step _ on (by omega) _ _ first done call
  have ready : Drain.ready q i (L u) := by
    intro c occupied
    rw [rear] at occupied
    contradiction
  rcases gate.choice with move|born|rest
  · rw [move]
    rcases m.toward on (by omega) (by omega) seen home with old|free
    · have next := m.forwardTail on (by omega) (by omega) seen home old
      simp [coast,ready,rear,old,next]
    simp [coast,ready,rear,free]
  · rcases gate.lampOn born with ⟨_,_,_⟩|⟨b,lit,own⟩
    · omega
    rcases m.toward (i:=i+1) (by omega) (by omega) (by omega) seen home with old|free
    · cases Option.some.inj (lit.symm.trans old);omega
    rw [free] at lit;contradiction
  have := rest.atHead
  omega

theorem Sender.drained {i : ℤ} {t : Time} (home : p.home=d)
    (on : d ≤ i) (short : i+1<q)
    (first : lo ≤ v) (paid : v+((i+1-d).toNat:Time)*(2*H) ≤ t)
    (last : t ≤ hi) (steady : ∀ s, v ≤ s → s ≤ t → L s (q-1)=some p) :
    L t i=none := by
  have low := le_self_add.trans paid
  have width := a.span (first.trans (low.trans last))
  have plenty : 1 ≤ (i+1-d).toNat := by omega
  have permit : lo+2*H ≤ t := by
    simpa using (show lo+((1:ℕ):Time)*(2*H) ≤ t by refine le_trans ?_ paid; gcongr)
  obtain ⟨u,b,left,date,stop,call,_,val⟩ := a.toRelay.recent on (by omega) permit last
  have earlier := speed (show (i-1+1-d).toNat < (i+1-d).toNat by omega) paid date
  have rise := le_self_add.trans earlier
  have endAt := call.before.le.trans stop
  rw [val]
  apply a.retire home on short left (stop.trans last) call (steady _ rise endAt)
  rcases on.eq_or_lt with e|e
  · have m := (a.log.data u ⟨left,endAt.trans last⟩).chart
    cases h : L u (i-1) with
    | none => rfl
    | some b =>
      have limit := (m.lower h).trans (m.bounded h).passed
      omega
  exact Sender.drained home (by omega) (by omega) first earlier (endAt.trans last)
    (fun _ l r => steady _ l (r.trans endAt))
termination_by (i+1-d).toNat
decreasing_by omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
