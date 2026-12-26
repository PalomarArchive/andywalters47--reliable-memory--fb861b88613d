module

public import Gacs.Paper.Uniform.LiveScalarReset

/-! §19.12. Transport each stored scalar bit through its own Finish, then retain it to the common physical observation. The same pair of rails serves every address. The input here is arbitrary old scratch subject to the actual two successful input reads. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (a : Wave.inside s.next i) (b : Bool)
include h reads md a

theorem untilFinish (lo : date s.next i s.next.growing ≤ t) (hi : t < date s.next i s.next.U) :
    Proc.word v d x i t (Slot.box Slot.hold b) =
      Proc.word v d x i (date s.next i s.next.growing) (Slot.box Slot.hold b) := by
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t l ih =>
    have z := Rest.late (root:=root) h a l (by omega)
    have c := (h.absolute t (by have := Rest.margin _ a;omega)).clock
    refine ((Seed.returned c x i reads.cost).narrow _ (by cases b <;> decide)).trans ?_
    exact (oldHold p md z.1 z.2 reads.cost.ready (Rest.notYet (root:=root) h a l hi) b).trans (ih (by omega))

theorem installed :
    Proc.word v d x i (date s.next i s.next.U) (Slot.box Slot.util b) =
      Proc.word v d x i (date s.next i s.next.growing) (Slot.box Slot.hold b) := by
  obtain ⟨t,g⟩ : ∃ t, t+1 = date s.next i s.next.U := by
    refine ⟨date s.next i s.next.U-1,?_⟩
    have := stages s.next;unfold date;omega
  have lo : date s.next i s.next.growing ≤ t := by
    have := stages s.next;unfold date at *;omega
  have z := Rest.late (root:=root) h a lo (by omega)
  have c := (h.absolute t (by have := Rest.margin _ a;omega)).clock
  rw [← g]
  refine ((Seed.returned c x i reads.cost).narrow _ (by cases b <;> decide)).trans ?_
  exact (pairedReset p md z.1 z.2 reads.cost.ready (Rest.crossing (root:=root) h a g) b).trans
    (untilFinish h reads md a b lo (by omega))

theorem survives (lo : date s.next i s.next.U ≤ t) (hi : t ≤ Rest.common s.next) :
    Proc.word v d x i t (Slot.box Slot.util b) =
      Proc.word v d x i (date s.next i s.next.growing) (Slot.box Slot.hold b) := by
  induction t,lo using Nat.le_induction with
  | base => exact installed h reads md a b
  | succ t l ih =>
    have c := (h.absolute t (by have := Rest.ready s.next;omega)).clock
    have q := Rest.again (root:=root) h a l (by omega)
    have young : (current (d.site v x t i).blur).head.age < s.next.U-1 :=
      q.2.trans (by have := stages s.next;omega)
    refine ((Seed.returned c x i reads.cost).narrow _ (by cases b <;> decide)).trans ?_
    exact (Rest.narrow p md q.1 (.inl q.2) reads.cost.ready (Rest.before young) b).trans (ih (by omega))

omit a in
theorem published (setup : p.setup = 305) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (g : Symbols s.next) (k : Bits s.next r) :
    let j := index s.next g.val k.val
    registers v d x (Rest.common s.next) j (Slot.box Slot.util (rail s.next g)) =
      response v d x y ok g k := by
  intro j
  have b : j < s.next.Q := inside (s:=s.next) ok g k
  have atSite : Wave.inside s.next j := ⟨by omega,by omega⟩
  exact (survives h reads md atSite (rail s.next g) (Rest.joined atSite) le_rfl).trans
    (grown h reads md setup cap ok codec g k)


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
