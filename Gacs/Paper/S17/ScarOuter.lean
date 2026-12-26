module

public import Gacs.Paper.S17.ScarClocks
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Simultaneous protection out to both true ends for the first 160 upper periods. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- Throughout the guard interval and 120 more dwells both true
wings remain present and below the terminal age. No assumption
on existing pins, Decaying, Doomed or damaged inward ports. -/
theorem wings (f : funded j.s) (side : e.wing k)
    (date : t ∈ Set.Icc a (v+140*j.s.high)) : e.durable k t := by
  let P := fun c : Config ℤ j.L.S => ∀ l, e.wing l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h t) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=t) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have time := h.2.trans date.2
  have last : w ≤ e.v := time.trans (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le)
  have short : w ≤ b+100000*j.s.high := by
    have z := time.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul] at z
    exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have seen (n : ℕ) (z : e.wing n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  have live := q.survived pos.1 pos.sound later time (seen l pos)
  have ab := (q.live pos.1 pos.sound).first
  have run : MemberRun j.A (Nineteen.place j.s e.y l) b w := by
    refine ⟨j.ground,later.le,?_,fun _ ls =>
      q.tested pos.1 pos.sound (ab.trans ls.1) (ls.2.trans last)⟩
    intro u range
    rcases range.2.eq_or_lt with eq|lt
    · exact eq.symm ▸ live
    exact (seen l pos _ ⟨ab.trans range.1,lt⟩).1
  have spend := q.wing_sum f pos run last short seen
  have start := q.initial_age ⟨ab,le_rfl⟩ pos.1
  have := q.core.size
  exact ⟨live,show (stateRow j.r j.h e.y w l).age.on < j.s.U-1 by omega⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
