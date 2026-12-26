module

public import Gacs.Paper.Uniform.LiveParityInPlace
public import Gacs.Paper.Uniform.LiveReturnCalendar

/-! §19.11. When the broadcast requests a return
to payload, all three passes actually re-encode the newly
loaded word. The endpoint is the last age boundary before the
complement encoder reuses the arithmetic work registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {k i t r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

open Systematic.Repair Systematic.ReadBack
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v D) (reads : TwoReads v D root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup cap ok codec

theorem return_window {q : Piece s.next} {l : Box s.next}
    (given : (targetOrder v y).fromMail = some (q,l)) (j : Fin 3) :
    let w := bench p s
    let start := stageAt s p j.val + beforeRead w
    produced v D x ok 0 readSlot (Slot.check j.val)
      (start+20*s.next.Q) (start+fetching w) := by
  intro w start
  have run := readJobs (paid reads.cost j.isLt)
  have eq : fetching w = 20*s.next.Q + 2*fee s.next := by
    unfold fetching w bench visitAt;rw [setup];rfl
  rw [eq,← Nat.add_assoc]
  have d : readSlot ≠ Slot.check j.val := by
    unfold readSlot Slot.plUpdate Slot.check;omega
  apply codeword (src:=readSlot) (dst:=Slot.check j) (A:=0) h reads md setup run eq.ge _
    cap ok codec (Nat.zero_le _) (by decide) (by unfold Slot.check;omega) d
  intro i t _
  unfold issueRead Visit.readBack
  erw [given]
  simp only [ite_eq_right (show ¬(20*s.next.Q+t < 20*(visitAt p s i).s.Q)
    from (Nat.le_add_right (20*s.next.Q) t).not_gt)]
  change (visitAt p s i).payload false _ _ (20*s.next.Q+t-20*s.next.Q) = _
  rw [Nat.add_sub_cancel_left]
  rfl


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

