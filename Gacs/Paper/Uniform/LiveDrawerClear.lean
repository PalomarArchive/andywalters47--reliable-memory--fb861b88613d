module

public import Gacs.Paper.Uniform.LiveDrawerInputs

/-! §19.11. The first post preserves all decoded arguments.
Read-back leaves the result bank and old inputs untouched,
including when it forwards the post. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def inputsSafe (k : ℕ) := reserved k ∨ k = resultSlot

theorem quietRead (e : r < 3) (t : ℕ) :
    Excludes s (issueRead v y r i t) inputsSafe := by
  unfold issueRead Visit.readBack
  split
  · exact vacated _ _
  dsimp only
  split
  · apply singleLane s (b:=readSlot) _ _ _ _ (by decide)
    intro k _ g
    unfold inputsSafe reserved resident old candidate resultSlot Slot.plUpdate at g
    unfold readSlot Slot.plUpdate
    omega
  apply fromLocal (installs_copy _ false readSlot (Slot.check r) 0 _ (by unfold Slot.check;omega))
  intro k _ g
  unfold inputsSafe reserved resident old candidate resultSlot Slot.plUpdate at g
  exact ite_eq_right (show k ≠ Slot.check r by unfold Slot.check;omega)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem bypass (run : SpanAt v y n (posting (bench p s)) (issuePost v y)) :
    HeldOn v d x n (n+posting (bench p s)) reserved := by
  cases e : (targetOrder v y).toMail with
  | none =>
    apply safeOn h reads md cd room run
    intro i t _
    unfold issuePost Visit.stage
    erw [e]
    exact vacated _ _
  | some z =>
    obtain ⟨q,j⟩ := z
    let u := bench p s
    have lo : Interval v y n (60*s.next.Q)
        (fun t => spread s.next q.val Slot.refresh 0 t false) := by
      have r := run.start (60*u.s.Q) _ (by unfold posting;change 60*u.s.Q ≤ 60*u.s.Q+_;omega)
        (fun _ _ _ => rfl)
      apply r.leg
      intro i t b
      unfold issuePost Visit.stage
      erw [e]
      exact ite_eq_left (show t < 60*(visitAt p s i).s.Q from b)
    have hi : Series v y (n+60*s.next.Q) (2*u.code)
        (Repair.modify postSlot (copyAct Slot.refresh)) := by
      apply run.segment _ _ (le_refl _)
      intro i t _
      unfold issuePost Visit.stage
      erw [e]
      simp only [ite_eq_right (show ¬(60*(bench p s).s.Q+t < 60*(visitAt p s i).s.Q)
        from (Nat.le_add_right (60*s.next.Q) t).not_gt)]
      exact installs_copy _ true Slot.refresh postSlot 0 _ (by decide)
    have a := packOut h reads md cd room (show Fits s.next q.val Slot.refresh 0 from
      ⟨q.isLt,by decide,by decide,(Repair.fitsAt s.next).1⟩) lo
    have b := rails h reads md cd room hi (ok:=reserved) (by
      intro k _ val
      unfold reserved resident old candidate at val
      exact ite_eq_right (show k ≠ postSlot by unfold postSlot Slot.plUpdate;omega))
    have cost : n+posting (bench p s) = n+60*s.next.Q+2*u.code := (Nat.add_assoc _ _ _).symm
    rw [cost]
    exact (a.1.limit (by unfold reserved resident old candidate Slot.refresh;intros;omega)).next b

theorem throughRead (run : PaidPass v y n r) (e : r < 3) :
    HeldOn v d x (n+beforeRead (bench p s)) (n+afterRead (bench p s)) inputsSafe := by
  rw [ReadBack.afterRead,← Nat.add_assoc]
  exact safeOn h reads md cd room (readJobs run) (fun _ t _ => quietRead e t)


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
