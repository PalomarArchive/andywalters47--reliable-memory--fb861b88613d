module

public import Gacs.Paper.S17.FinalSeam

/-! §17.2 → §20.2. A failure needs a continuous clock disagreement through the start of the last two dwells. -/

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

/-- The full 168-dwell synchronization window can also be
taken before the first contact, without rounding its initial
observation to an integer and without assuming any prior beam. -/
theorem still_open {u : Time} (f : funded j.s)
    (shape : e.Rising r v b)
    (start : v ≤ u)
    (short : j.warmEnd u r ≤ b+100000*j.s.high) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (frame : Chain.Frame j e.y r (purged j.A u) (j.warmEnd u r))
    (h : Chain.Divided j e.y r (rounds j.A (purged j.A u) r.length)
      (settledAt j.A u r) (j.warmEnd u r) k)
    (miss : ¬e.lit v) :
    ∀ w ∈ Set.Icc (rounds j.A (purged j.A u) r.length) (j.observeAt u r),
      ¬joint j.A e.y w k := by
  intro w date met
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
  have g := frame.ready _ ⟨le_self_add.trans (after_rounds.trans h.stop),le_rfl⟩ (frame.held f)
  have after := observation_starts (j:=j) (r:=r) start
  apply miss
  refine ⟨j.observeAt u r,after,observe_end.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => (shape.cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) (le_self_add.trans observe_end.le))⟩
  intro t obs
  have stop := obs.2.le.trans observe_end.le
  have full := h.sealed g f frame.lips shape.gap le_self_add
    date.1 met (date.2.trans obs.1) stop
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans obs.1)
  refine q.land.one_period f q.core q.room ⟨bt,stop.trans last⟩ full ?_
  intro n on out _
  have ext : flank (j:=j) r n := by
    unfold outer at out
    have := shape.R
    exact ⟨on,by omega⟩
  have at' := (le_self_add.trans q.land.near.le).trans bt
  have young := q.ridge_young shape.cover ext ⟨at',stop.trans (last.trans q.room.le)⟩
    (stop.trans short) (fun n g z d => seen n g z ⟨d.1,d.2.trans stop⟩)
  have := q.core.size
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
