module

public import Gacs.Paper.S17.RidgeLife

/-! §17.2. Preservation of both old exterior pieces from just their ends. -/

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

/-- Control of the two boundary pitches suffices for
the entire old population for this physical repair window. -/
theorem ridges (f : funded j.s) (cover : e.contained r)
    (stop : t ≤ e.v) (time : t ≤ b+200000*j.s.high)
    (safe : ∀ n, lip (j:=j) r n → ∀ w ∈ Set.Icc b t, e.durable n w) :
    e.planted r a t := by
  intro k side c date
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have present := h.2.trans date.2
  by_cases tip : lip (j:=j) r l
  · exact safe _ tip w ⟨later.le,present⟩
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  have live := q.ridge_life f cover pos tip later last seen
  have ab := (q.live pos.1 (cover _ pos.1 pos.2).2.1).first
  have run : MemberRun j.A (Nineteen.place j.s e.y l) b w := by
    refine ⟨j.ground,later.le,?_,fun _ ls =>
      q.tested pos.1 (cover _ pos.1 pos.2).2.1 (ab.trans ls.1) (ls.2.trans last)⟩
    intro u range
    rcases range.2.eq_or_lt with eq|lt
    · exact eq.symm ▸ live
    exact (seen l pos _ ⟨ab.trans range.1,lt⟩).1
  have spend := q.ridge_sum f cover pos tip run last short seen
  have start := q.initial_age ⟨ab,le_rfl⟩ pos.1
  have := q.core.size
  exact ⟨live,show (stateRow j.r j.h e.y w l).age.on < j.s.U-1 by omega⟩

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
