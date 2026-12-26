module

public import Finish.Mark
public import Gacs.Paper.S17.DoomStone
public import Gacs.Paper.S17.MarkTrace

/-! CLAUDE_1, 23 December 2026. §§13.6, 17.2. The calls left before a marked member can be in the last 2Q ages.
The budget starts at Q on every undamaged site of a window, whatever the origin of its clock, and one call
spends at most one unit of it. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

/-- With budget left a marked cell is below the last 2Q ages. -/
theorem tail_dry {s : Level} {x : Cell s} {n : ℕ} (room : s.Q ≤ tailRoom x+n) (few : n < s.Q)
    (mark : x.doomed = true) : x.age.val+2*s.Q < s.U := by
  unfold tailRoom at room
  rw [ite_eq_left mark] at room
  omega

/-- A row of the window has the whole budget. -/
theorem serene.tail [Shift] {s : Level} {x : Cell s} (h : serene x) (low : x.age.on+5*s.Q < s.U) :
    s.Q ≤ tailRoom x := by
  unfold tailRoom
  split_ifs with mark
  · rcases h with still|⟨_,off⟩
    · rw [on_still still] at low; omega
    exact (Bool.false_ne_true (off.symm.trans mark)).elim
  exact le_rfl

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b : Time} {n : ℕ}

/-- The budget after a short run. -/
theorem tail_run (run : MemberRun j.A x a b) (short : b ≤ a+100000*j.s.high)
    (room : j.s.Q ≤ tailRoom (atCell j.A ⟨x,a⟩)+n) :
    j.s.Q ≤ tailRoom (atCell j.A ⟨x,b⟩)+(n+150002) := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  have cost := j.spent_run run g (fun z => tailRoom z.core.val) tail_paid
  change tailRoom (atCell j.A ⟨x,a⟩) ≤ tailRoom (atCell j.A ⟨x,b⟩)+g.n at cost
  omega

end Stage
end
end Gacs.Paper.Frontier
