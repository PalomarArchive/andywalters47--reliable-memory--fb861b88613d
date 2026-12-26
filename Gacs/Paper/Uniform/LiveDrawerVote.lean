module

public import Gacs.Paper.Uniform.LiveDrawerCopies

/-! §19.11–12. The complement vote repeats over all selected old
copies. The simultaneous reverse payload spread cannot clobber
Hold. The same publication date works for every drawer. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

theorem voter (on : Bool) :
    commitRow on Slot.hold = voteAct 5 ∧ ∀ k, 5 ≤ k → k ≤ 7 → commitRow on k = .keep := by
  refine ⟨by cases on <;> rfl,?_⟩
  intro k lo hi
  have h : k ≠ Slot.hold := by unfold Slot.hold;omega
  have b : k ≠ Slot.updated := by unfold Slot.updated;omega
  simp [commitRow,Repair.modify,h,b]

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem decided (src : Original v d x (done s p) y) (j : Box s.next) :
    tray v d x (resume s p) Slot.hold (baseAt j) = selectedWord v y j := by
  have all := (readyVote h reads md cd room src).copies
  have a := all 0 (by decide) j
  have b := all 1 (by decide) j
  have c := all 2 (by decide) j
  have pos : 0 < s.next.Q := by have := (stages s.next).1;omega
  rw [show resume s p = ballots s p+s.next.Q from (Nat.add_assoc _ _ _).symm]
  exact (voted h reads md cd room (committing reads.cost) pos
    (k:=Slot.hold) (by decide) (a:=5) (by decide) (Recover.space j)
    (voter _).1 (voter _).2 (b.trans a.symm) (c.trans a.symm)).trans a

theorem afterLoad (j : Box s.next) :
    tray v d x (finishAt s p) Slot.hold (baseAt j) = tray v d x (loading s p) Slot.hold (baseAt j) := by
  rw [endTime]
  have r := runRestore reads.cost
  cases e : (targetOrder v y).fromMail with
  | none =>
    rw [e] at r
    exact (heldIdle h reads md cd room r).lanes _ (by decide) trivial _ (Recover.space j)
  | some z =>
    obtain ⟨q,l⟩ := z
    rw [e] at r
    have f : Fits s.next q.val Slot.updated 0 :=
      ⟨q.isLt,by decide,by decide,(Repair.fitsAt _).1⟩
    exact restLane h reads md cd room f r (k:=Slot.hold) (by decide) (by decide)
      (by decide) (Recover.space j)

theorem delivered (src : Original v d x (done s p) y) (j : Box s.next) :
    drawerNow v d x (Rest.common s.next) j = selectedWord v y j := by
  have tail := rails h reads md cd room (postCommit reads.cost) (ok:=fun _ => True)
    (fun _ _ _ => rfl)
  rw [commonDrawer h reads md cd room,afterLoad h reads md cd room]
  rw [Nat.add_assoc] at tail
  exact (tail.lanes _ (by decide) trivial _ (Recover.space j)).trans (decided h reads md cd room src j)


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
