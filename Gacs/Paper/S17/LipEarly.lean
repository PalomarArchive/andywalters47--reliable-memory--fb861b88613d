module

public import Gacs.Paper.S17.LipClear

/-! §17.2 → §20.2. The exterior is only needed through one actual charge interval beyond purge. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- After one pass of the real two-phase Die delay, a
late loss would contradict the lip's physical countdown.
No protection throughout the rest of the sweep is required.
One final dwell covers the read already in flight. -/
theorem paid_lips {u : Time}
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b) (later : v+45490*j.s.high ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (held : e.planted r a (purged j.A u+268*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (purged j.A u)) :
    e.noThird r v a b (j.warmEnd u r) := by
  intro k dir m _ _ _ _ _ h _ edge _ _ late past _ _ _ l d act
  have ext := edge.protected.1
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  by_cases early : l ≤ purged j.A u+268*j.s.high
  · exact (held k ext _ ⟨ab.trans (le_self_add.trans (late.trans act.before).le),early⟩).1
  have room : purged j.A u+j.s.high+266*j.s.high ≤ h := by
    apply le_of_add_le_add_right (a:=j.s.high)
    rw [show purged j.A u+j.s.high+266*j.s.high+j.s.high =
      purged j.A u+268*j.s.high by ring]
    exact (lt_of_not_ge early).le.trans act.short.le
  have start := q.land.drySide.le.trans (le_self_add.trans (later.trans
    (le_self_add : u ≤ purged j.A u)))
  have end' := d.1.le.trans d.2
  have stop := end'.trans (last.trans q.room.le)
  have all := q.frame_until f init big shape later short last past empty
    (le_self_add.trans (le_self_add.trans room)) end'
  by_contra lost
  have old : a+44*j.s.high ≤ h :=
    (add_le_add ab (mul_le_mul_of_nonneg_right (by norm_num : (44:Time) ≤ 778) zero_le)).trans late.le
  have bill := q.ridge_departure f shape.cover edge stop (end'.trans short) past old act lost
  exact Bool.noConfusion (bill.2.2.1.symm.trans
    (q.lip_clear f shape edge start room stop (end'.trans short) past all bill.2.2.2.2.1))

/-- The completed-pair consumer can use just the early
exterior, the empty test and the final clock contact. All
subsequent lip and internal service calls are accounted for. -/
theorem lit_of_lips (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (meet : j.seams e.y (v+45490*j.s.high) r) : e.lit v := by
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
  have h : r.R < j.s.Q := by have := shape.R;omega
  obtain ⟨short,last⟩ := q.middle_dates l h
  have start : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _
    ring
  rw [←start] at empty
  rw [show v+51458*j.s.high = purged j.A (v+45490*j.s.high)+268*j.s.high by rw [start];ring] at held
  exact q.empty_lit f init big shape
    (q.paid_lips f init big shape le_rfl short last held empty) empty meet
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
