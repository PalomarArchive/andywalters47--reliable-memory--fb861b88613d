module

public import Gacs.Paper.S17.RidgeBreach

/-! §17.2. Entire exterior from the late first-loss alternative. -/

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

/-- To retain the entire exterior population on a late
interior sweep, it suffices to exclude the two physical breach
patterns. No other order of loss is possible. -/
theorem ridge_guard (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (stop : t ≤ e.v)
    (time : t ≤ b+100000*j.s.high)
    (rise : ∀ k, lip (j:=j) r k → 150002 ≤ (stateRow j.r j.h e.y b k).age.on)
    (intact : ∀ k dir, mouth (j:=j) r k dir → ∀ w ∈ Set.Ioc b t, ¬e.breach k dir a b w) :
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
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  have live : member j.A (Nineteen.place j.s e.y l) w := by
    by_cases tip : lip (j:=j) r l
    · by_contra lost
      obtain ⟨dir,edge⟩ : ∃ dir, mouth (j:=j) r l dir := by
        rcases tip.2 with yes|no
        · exact ⟨true,by omega,by omega,yes⟩
        exact ⟨false,by omega,by omega,no⟩
      obtain ⟨z,range,gone⟩ := q.ridge_breach f cover edge L R late later.le last short seen lost
      exact intact l dir edge z ⟨range.1,range.2.trans present⟩ gone
    exact q.ridge_life f cover pos tip later last seen
  have ab := (q.live pos.1 (cover _ pos.1 pos.2).2.1).first
  have run : MemberRun j.A (Nineteen.place j.s e.y l) b w := by
    refine ⟨j.ground,later.le,?_,fun _ ls =>
      q.tested pos.1 (cover _ pos.1 pos.2).2.1 (ab.trans ls.1) (ls.2.trans last)⟩
    intro u range
    rcases range.2.eq_or_lt with eq|lt
    · exact eq.symm ▸ live
    exact (seen l pos _ ⟨ab.trans range.1,lt⟩).1
  by_cases tip : lip (j:=j) r l
  · exact ⟨live,q.ridge_age pos.1 (cover _ pos.1 pos.2).2.1 run short (rise l tip)⟩
  have span : w ≤ b+200000*j.s.high :=
    short.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have spend := q.ridge_sum f cover pos tip run last span seen
  have start := q.initial_age ⟨ab,le_rfl⟩ pos.1
  have := q.core.size
  exact ⟨live,show (stateRow j.r j.h e.y w l).age.on < j.s.U-1 by omega⟩


end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
