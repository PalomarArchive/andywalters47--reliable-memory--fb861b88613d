module

public import Gacs.Paper.Frontier.ReceiptCoilTail

/-! §18.4. A rear-origin letter at the head cannot silently turn into another letter before the sender clears. -/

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

theorem Sender.stuck (home : p.home=d)
    (first : lo ≤ v) (sw : switch A.h (axis (q-1)) v)
    (seen : L v (q-1)=some p) (late : v ≤ t) (last : t ≤ hi)
    (busy : ∀ z, v ≤ z → z ≤ t → L z (q-1) ≠ none) :
    L t (q-1)=some p := by
  have width := a.span (first.trans (late.trans last))
  have run := a.run (q-1) (by omega) (by omega)
  by_contra changed
  obtain ⟨z,after,stop,turned,diff,steady⟩ := firstExit
    (x:=axis (q-1)) (P:=fun x => takeAt (q-1) x = some p)
    run.ground.regular.right run.ground.regular.finite late seen changed
  have cutoff := stop.trans last
  obtain ⟨u,call⟩ := run.read_switch (first.trans_lt after) cutoff turned
  have paid : v ≤ u := le_of_not_gt (fun e => call.stable v e after sw)
  have early := call.before.le.trans cutoff
  have own : L u (q-1)=some p := steady u paid call.before
  have chart := (a.log.data _ ⟨first.trans paid,early⟩).chart
  have gate := a.step _ (by omega) (by omega) _ _ (first.trans paid) cutoff call
  apply diff
  change L z (q-1) = some p
  rcases gate.choice with move|⟨blank,_⟩|rest
  · rw [move,coast,own]
    dsimp only
    split
    · rcases chart.toward (i:=q-1-1) (by omega) (by omega) (by omega) own home with hold|free
      · exact hold
      apply False.elim
      apply busy _ after.le stop
      rw [move,coast,own,free]
      dsimp only
      split <;> rfl
    rfl
  · rw [own] at blank;contradiction
  exact rest.stays.trans own

/-- On the addressed rear, 18.4 must return to moving after acknowledgment.
This is a local requirement on the guarded rule at a single read. -/
def ClearTail (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) :=
  ∀ ⦃u v : Time⦄ ⦃p : Token⦄, lo ≤ u → v ≤ hi → PhysicalRead A (axis (q-1)) u v →
    p.home = d → lane A axis takeAt u (q-1) = some p →
    lane A axis takeAt u (q-1-1) = none → lane A axis takeAt u q = some p →
    lane A axis takeAt v (q-1) = none


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

