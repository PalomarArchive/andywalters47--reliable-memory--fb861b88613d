module

public import Gacs.Paper.Uniform.LiveSeat

/-! §19.7 → §17.2. The two correct banks may have an
arbitrary third. The response must remain nonvacant. Live
centres or occupied centres between two raw adjacencies suffice.
All six actual bits of each paid bank are determined. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) {s : Level} (d : Seed s)
  {x : ℤ} (root : Turn.seat s.next x = 0) (y : Triple s)

structure TwoReads : Prop where
  cost : Funded v (task y)
  clean : Table.clean (task y)
  kept : Kept (task y)
  two : ∃ bad : Fin 3, ∀ r, r ≠ bad → Inputs (d.trace v y root) r

namespace TwoReads
variable {v d root y} (reads : TwoReads v d root y)
include reads

set_option maxHeartbeats 1200000 in
private theorem aliveKind :
    (Table.output (machine v) (task y)).1.kind ≠ .vac := by
  exact (Upper.kind _ _ _ _ _).trans_ne reads.kept.1

private theorem nonzero :
    ∃ j : Fin 3, Eval.expected (Table.output (machine v) (task y)).1 (.kind j) = true := by
  by_contra! off
  have u := Eval.check (Table.output (machine v) (task y)).1
  have on : Control.retainVote (Table.output (machine v) (task y)).1 = true := by
    unfold Table.output
    rw [Upper.head]
    refine (Control.retain_iff (Control.with_result _ _)).mpr ⟨reads.kept.2,?_⟩
    have live := reads.aliveKind
    unfold Table.output at live
    rwa [Upper.head] at live
  simp only [Eval.vacant,off,on] at u
  contradiction

variable {T : ℕ} (time : reachable s.next T) (ok : d.intact v T) {i : ℤ}
  (a : inside s.next i)
include time ok a

theorem panel : Eval.decision (Turn.Powered.panel Tips (d.line v T) (x+i)) =
    Eval.marked (Table.output (machine v) (task y)).1 := by
  obtain ⟨j,e⟩ := reads.two
  exact (d.kept v y root time ok).elected reads.cost reads.clean j e a

theorem present : Turn.Powered.Present (Turn.Powered.panel Tips (d.line v T) (x+i)) := by
  obtain ⟨j,e⟩ := reads.two
  obtain ⟨k,n⟩ := reads.nonzero
  refine ⟨j,fun r l => ⟨k,?_⟩⟩
  exact ((d.kept v y root time ok).field reads.cost (e r l) reads.clean a (.kind k)).trans n

end TwoReads
end
end Gacs.Paper.Uniform.Live.Desk.Wave

