module

public import Gacs.Paper.Frontier.ReceiptCoilOld

/-! §18.4. Pending copies observed before the vacancy cannot assume a newer rank merely by committing after it. -/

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
variable {x : Lane} {m₀ : ℤ → Mark}

theorem Chart.firstRear (h : Chart d q x m₀) (on : inside d q i)
    (paid : Writes d q i m₀ (ink p)) (before : x i ≠ some p) (go : p.home < i) :
    x (i-1) = some p := by
  have low := paid.valid.1
  have high := on.2
  have prior : inside d q (i-1) := ⟨by omega,by omega⟩
  have e := paid.east (by omega)
  rcases e.2.2 with eq|⟨_,⟨z,r,priorMark|⟨_,own⟩⟩|⟨_,_,bad⟩⟩
  · apply False.elim;apply before;rw [←h.exactAt i on,←eq];rfl
  · cases Spool.Mark.ink.inj r
    rw [←h.exactAt _ prior,priorMark]
    rfl
  · have birth := h.fillAt on paid (by rwa [sub_add_cancel] at own) (p:=p) rfl
    omega
  contradiction


theorem Relay.afterCopy (a : Relay A axis takeAt lo hi d q book)
    (pending : ∃ m, Chart d q (L z) m ∧
      ∀ i, inside d q i → ∀ u t, lo ≤ u → u ≤ z → z < t → t ≤ hi →
        PhysicalRead A (axis i) u t →
        Writes d q i m (update d q i (m i) (L t i)))
    (vacant : L z (q-1)=none)
    (first : lo ≤ u) (last : t ≤ hi) (on : inside d q i)
    (call : PhysicalRead A (axis i) u t)
    (after : L t i = some p) (step : z < t)
    (young : (book t).rate i ≤ (book z).rate (q-1)) :
    ((L u i=some p ∨ p.home < i) → z ≤ u) := by
  intro old
  by_contra! earlier
  have pre := first.trans earlier.le
  have cur := a.log.data z ⟨pre,step.le.trans last⟩
  have frozen : L z i=L u i := congrArg (takeAt i) (call.held z earlier.le step)
  by_cases same : L u i=some p
  · have stale := cur.beyond vacant on (frozen.trans same)
    have mono := (a.log.moves _ _ first earlier.le (step.le.trans last)).mono i on
    exact stale.not_ge (mono.trans ((a.reused first last on call same after).le.trans young))
  have go := old.resolve_left same
  have prev := a.prevDebit first last on call after go
  obtain ⟨m,snap,promised⟩ := pending
  have paid := promised _ on _ _ first earlier.le step last call
  rw [after] at paid
  have rear := snap.firstRear on paid (by rwa [frozen]) go
  have bound := snap.lower rear
  have height := on.2
  have safe : inside d q (i-1) := ⟨by omega,by omega⟩
  have stale := cur.beyond vacant safe rear
  have mono := (a.log.moves _ _ first earlier.le (step.le.trans last)).mono _ safe
  exact stale.not_ge (mono.trans (prev.trans young))


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

