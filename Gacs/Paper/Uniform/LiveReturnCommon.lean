module

public import Gacs.Paper.Uniform.LiveReturnPublish

/-! §19.12. Compare every member's own start of Grow with the
same late physical date. The two values tracked here are the
restored stack and the encoded information in old Hold. -/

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

theorem samePiece (b : Bus s) (z : Strong.Word b.count) (o : Orders)
    (g : Ten.Input (Packets s b.packet)) (e : o.get = none) (q : Piece s) :
    (Twenty.execute (Live.expected b z o) g).2 (payloadAt q) = g.center (payloadAt q) := by
  refine (Fin.append_left _ _ q).trans ?_
  simp only [Command.receive,Live.expected,e];rfl

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

omit cd in
theorem duringGrow (addr : Wave.inside s.next i) (lo : date s.next i s.next.growing ≤ t)
    (hi : t ≤ Rest.common s.next) :
    (∀ q : Piece s, d.array v (x+i) t (payloadAt q) =
      d.array v (x+i) (date s.next i s.next.growing) (payloadAt q)) ∧
    Repair.point v d x i t (published s.next i t) = atAge v d x i s.next.growing Slot.hold := by
  induction t,lo using Nat.le_induction with
  | base =>
    have a : date s.next i s.next.growing < date s.next i s.next.U := by
      unfold date;have := stages s.next;omega
    rw [published,ite_eq_left a]
    exact ⟨fun _ => rfl,rfl⟩
  | succ t l ih =>
    have current := lateStep h reads md room addr l hi
    have clock := (h.absolute t (by have := Rest.ready s.next;omega)).clock
    have prev := ih (by omega)
    refine ⟨fun q => ?_,current.2.trans prev.2⟩
    rw [Seed.arrayNext clock x i reads.cost]
    exact (samePiece _ _ _ _ current.1 q).trans (prev.1 q)

omit cd in
theorem sameDate (addr : Wave.inside s.next i) :
    (∀ q : Piece s, d.array v (x+i) (Rest.common s.next) (payloadAt q) =
      d.array v (x+i) (date s.next i s.next.growing) (payloadAt q)) ∧
    Repair.point v d x i (Rest.common s.next) Slot.util = atAge v d x i s.next.growing Slot.hold := by
  have j := Rest.joined addr
  have r := duringGrow h reads md room addr (t:=Rest.common s.next)
    (by have := stages s.next;unfold date at j ⊢;omega) le_rfl
  rw [published,ite_eq_right j.not_gt] at r
  exact r

def drawerNow (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (q : Box s.next) :=
  Fabric.gather s.next fun j =>
    Repair.point v d x (addressAt q j) t Slot.util

theorem commonPiece (q : Piece s.next) :
    physical v d x (Rest.common s.next) q = Repair.field v d x (finishAt s p) q := by
  refine Eq.trans ?_ (growStack h reads md cd room q)
  unfold physical Repair.field LocalCopy.packed
  apply congrArg (Fabric.gather s.next)
  funext j
  exact (sameDate h reads md room (trueColumn q j)).1 _

theorem commonDrawer (q : Box s.next) :
    drawerNow v d x (Rest.common s.next) q = tray v d x (finishAt s p) Slot.hold (baseAt q) := by
  refine Eq.trans ?_ (growHold h reads md cd room (Recover.space q))
  unfold drawerNow tray
  apply congrArg (Fabric.gather s.next)
  funext j
  exact (sameDate h reads md room (subcolumn (Recover.space q) j)).2


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
