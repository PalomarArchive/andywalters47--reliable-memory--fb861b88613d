module

public import Gacs.Paper.Uniform.LiveReturnCommit

/-! §19.11. At the start of reverse spread, the selected
packet is the vote of three checks, each evaluated before that
spread. No vote reads a partially reloaded packet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

def ballots (s : Level) (p : Plan) := done s p+commitAt (bench p s)
def loading (s : Level) (p : Plan) := done s p+restoreAt (bench p s)
def finishAt (s : Level) (p : Plan) := done s p+afterRestore (bench p s)
def resume (s : Level) (p : Plan) := done s p+resumeAt (bench p s)

theorem counted (on : Bool) (e : 19 ≤ a) (f : a ≤ 21) : commitRow on a = .keep := by
  have hi : a ≠ Slot.updated := by unfold Slot.updated;omega
  have lo : a ≠ Slot.hold := by unfold Slot.hold;omega
  simp [commitRow,hi,lo,Repair.modify]

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem toVote : Checks v y d x (ballots s p) 3 := by
  have stay := rails h reads md cd room (preCommit reads.cost) (ok:=retained) (fun _ _ _ => rfl)
  have eq : ballots s p = stageAt s p 3 + (bench p s).gap := (Nat.add_assoc _ _ _).symm
  rw [eq]
  exact (allChecks h reads md cd room le_rfl).transit stay le_rfl

theorem ballotRead (q : Piece s.next) (j : Box s.next)
    (e : (targetOrder v y).fromMail = some (q,j)) :
    tray v d x (resume s p) Slot.updated 0 = onWire v y d x (done s p) j := by
  have all := (toVote h reads md cd room).writes q j e
  have a := all 0 (by decide)
  have b := all 1 (by decide)
  have c := all 2 (by decide)
  have w : commitRow (targetOrder v y).fromMail.isSome Slot.updated = voteAct 19 := by rw [e];rfl
  have enough := (Repair.fitsAt s.next).1
  have pos : 0 < s.next.Q := by have := (stages s.next).1;omega
  have eq : resume s p = ballots s p + s.next.Q := (Nat.add_assoc _ _ _).symm
  rw [eq]
  exact (voted h reads md cd room (committing reads.cost) pos
    (k:=Slot.updated) (by decide) (a:=19) (by decide) enough w
    (fun _ r t => counted _ r t) (b.trans a.symm) (c.trans a.symm)).trans a

theorem atLoad :
    KeepPair v d x (done s p) (loading s p) ∧ ∀ q j,
      (targetOrder v y).fromMail = some (q,j) →
      tray v d x (loading s p) Slot.updated 0 = onWire v y d x (done s p) j := by
  have lo := (toVote h reads md cd room).sources
  have mid := rails h reads md cd room (committing reads.cost) (ok:=fun k => k = Slot.util)
    (by intro k _ e;subst k;cases (targetOrder v y).fromMail.isSome <;> rfl)
  have tail := rails h reads md cd room (postCommit reads.cost) (ok:=fun _ => True)
    (fun _ _ _ => rfl)
  have l : ballots s p+s.next.Q = resume s p := Nat.add_assoc _ _ _
  have r : resume s p+(bench p s).gap = loading s p := Nat.add_assoc _ _ _
  change HeldOn v d x (ballots s p) (ballots s p+s.next.Q) _ at mid
  change HeldOn v d x (resume s p) (resume s p+(bench p s).gap) _ at tail
  rw [l] at mid
  rw [r] at tail
  refine ⟨(HeldOn.next lo mid).next (tail.limit (fun _ _ _ => trivial)),?_⟩
  intro q j e
  exact (tail.lanes _ (by decide) trivial _ (Repair.fitsAt _).1).trans
    (ballotRead h reads md cd room q j e)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
