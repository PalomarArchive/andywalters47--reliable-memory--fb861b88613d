module

public import Gacs.Paper.Uniform.LiveReturnSuffix

/-! §19.11. Carry both stack and voted Hold values all the way
to the member's first Grow call, including all display writes. -/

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
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)

theorem budget (fund : Funded v (task y)) :
    s.next.process ≤ finishAt s p ∧ finishAt s p < s.next.growing :=
  (runJobs fund).after

include h reads md cd room

theorem afterWriting (inside : Wave.inside s.next i) (alloc : Allocated s L) (e : k < L.w)
    (fixed : ∀ o, Leaves o (fun z => z = Slot.hold) s → quietPort o L) :
    LocalCopy.word v d x i s.next.growing L k = LocalCopy.word v d x i (finishAt s p) L k := by
  have b := budget reads.cost
  suffices ∀ t, date s.next i (finishAt s p) ≤ t → t ≤ date s.next i s.next.growing →
      oldWord v d x i t L k = LocalCopy.word v d x i (finishAt s p) L k
    from this _ (by unfold date;omega) le_rfl
  intro t lo hi
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    let n := Wave.count s.next i t
    have r : finishAt s p ≤ n ∧ n < s.next.growing := by
      unfold n Wave.count;unfold date at lo hi;omega
    have day : LocalCopy.during s.next i n t := by
      unfold LocalCopy.during date n Wave.count;unfold date at lo;omega
    have z := noReload (v:=v) (y:=y) (i:=i) r.1
    exact (quietStep h reads inside ⟨b.1.trans r.1,r.2⟩ day md cd.inner room alloc e
      (fixed _ (z.visible cd d x t))).trans (ih (by omega))

theorem growStack (q : Piece s.next) :
    Repair.field v d x s.next.growing q = Repair.field v d x (finishAt s p) q := by
  unfold Repair.field LocalCopy.packed
  apply congrArg (Fabric.gather s.next)
  funext j
  let w := unitAt (s:=s) j.val
  have eq := afterWriting h reads md cd room (trueColumn q j)
    (L:=.stack s.next.P) rfl (k:=w.val) (show w.val < s.next.P from w.isLt) (fun _ a => a.1)
  unfold LocalCopy.word oldWord at eq
  rw [part_piece _ w,part_piece _ w] at eq
  exact eq

theorem growHold (e : Repair.enough s.next z) :
    tray v d x s.next.growing Slot.hold z = tray v d x (finishAt s p) Slot.hold z := by
  apply congrArg (Fabric.gather s.next)
  funext j
  exact afterWriting h reads md cd room (subcolumn e j)
    (lowerAvailable _ (k:=Slot.hold) (by decide)) (k:=0) (by change 0 < 1;decide)
    (fun _ a => a.2 _ (by decide) rfl)


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
