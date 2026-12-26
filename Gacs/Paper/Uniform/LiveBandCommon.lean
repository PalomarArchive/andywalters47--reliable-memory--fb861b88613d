module

public import Gacs.Paper.Uniform.LiveBandPublish

/-! §19.12. The true high checks are all present on a single physical row. The proof follows each distinct reset date through the next idle phase. -/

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
    (md : p.mode = .guarded) (room : Slot.boxes ≤ mailCount s)
    (addr : Wave.inside s.next i)
include h reads md room addr

theorem joined :
    (∀ j, here v d x i (Rest.common s.next) Slot.redun j =
      mark v d x i s.next.growing Slot.redun j) ∧
    here v d x i (Rest.common s.next) Slot.util true =
      mark v d x i s.next.growing Slot.hold true := by
  have e (t : ℕ) (lo : date s.next i s.next.growing ≤ t) (hi : t ≤ Rest.common s.next) :
      (∀ j, here v d x i t Slot.redun j = mark v d x i s.next.growing Slot.redun j) ∧
      here v d x i t (published s.next i t) true = mark v d x i s.next.growing Slot.hold true := by
    induction t,lo using Nat.le_induction with
    | base =>
      have a : date s.next i s.next.growing < date s.next i s.next.U := by
        unfold date;have := stages s.next;omega
      rw [published,ite_eq_left a]
      exact ⟨fun _ => rfl,rfl⟩
    | succ t l ih =>
      have line := publication h reads md room addr l hi
      have prev := ih (by omega)
      exact ⟨fun j => (line.1 j).trans (prev.1 j),line.2.trans prev.2⟩
  have j := Rest.joined addr
  have z := e (Rest.common s.next) (by have := stages s.next;unfold date at j ⊢;omega) le_rfl
  rw [published,ite_eq_right j.not_gt] at z
  exact z

theorem headerCheck (cd : Writing p s) :
    here v d x i (Rest.common s.next) Slot.util true = mark v d x i (resume s p) Slot.hold true :=
  (joined h reads md room addr).2.trans (toHold h reads md cd room i addr true)


end
end Gacs.Paper.Uniform.Live.Parity.Bands

