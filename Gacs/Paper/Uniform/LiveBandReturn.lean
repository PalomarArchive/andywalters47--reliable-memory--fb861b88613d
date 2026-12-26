module

public import Gacs.Paper.Uniform.LiveBandPanel

/-! §19.11. A fromMail receipt determines the parity as well as the data in all three return passes. The selected high checks rest on the update rail before reverse spread. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (room : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup room ok codec

variable {q : Piece s.next} {l : Box s.next}
    (e : (targetOrder v y).fromMail = some (q,l))
include e

theorem returned (j : ℕ) (b : j < 3) :
    Coded v d x (ballots s p) 0 (Slot.check j) ok (onWire v y d x (done s p) l) := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  let u := bench p s
  let n := stageAt s p j
  have run := paid reads.cost b
  have within : Slot.check j < 30 := by unfold Slot.check;omega
  have low := (allChecks h reads md cd room (r:=j+1) b).writes q l e j (by omega)
  rw [stageStep] at low
  have tail := keepTail run h reads md cd room b
  have bit := (tail.lanes _ (by unfold Slot.check;omega) (ReadBack.candidate b) _ (Repair.fitsAt _).1).symm.trans low
  rw [afterRead,← Nat.add_assoc] at bit
  have out := known room within (Pulse.BusRun.return_window h reads md setup room ok codec
    e ⟨j,b⟩) bit
  rw [Nat.add_assoc n] at out
  have save : Stays v d x (n+afterRead u) (stageAt s p (j+1)) (Slot.check j) := by
    rw [stageStep,ReadBack.priced,← Nat.add_assoc]
    apply holds h reads md cd room within (lastJobs run)
    intro i t _
    unfold ReadBack.sweep
    erw [atMark (visitAt p s i) (targetOrder v y) j t]
    exact Bands.codec _ _ _ _ _ _ _ within (by change Slot.check j ≠ Slot.vote j; unfold Slot.check Slot.vote;omega)
  have final := submitted h reads md cd room (k:=Slot.check j) (by unfold outside Slot.check;omega)
    (a:=j+1) b (fun _ _ _ => by unfold Slot.check Slot.vote;omega)
  exact out.keep (save.next final) (Repair.fitsAt _).1

theorem received :
    Coded v d x (loading s p) 0 Slot.updated ok (onWire v y d x (done s p) l) := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have A := (commitBallots (bench p s) (targetOrder v y) s).2 (by rw [e];rfl)
  have pos : 0 < s.next.Q := by have := (stages s.next).1;omega
  have a := Bands.tally h reads md cd room (counting reads.cost) (fun _ _ _ => rfl) pos
    A (by decide) (by decide) (Repair.fitsAt _).1 (returned h reads md setup room ok codec e)
  rw [show ballots s p+s.next.Q = resume s p from Nat.add_assoc _ _ _] at a
  exact a.keep (waited h reads md cd room (by decide)) (Repair.fitsAt _).1


end
end Gacs.Paper.Uniform.Live.Parity.Bands

