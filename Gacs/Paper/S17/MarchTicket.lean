module

public import Gacs.Paper.S17.LateLinks
public import Gacs.Paper.S17.LaneDrift

/-! §14.23 → §16.4. Charge a cold movement to an actual last call of March or the continued-member Finish. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15 Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- An ordinary age change from a thawed member spends the last
March count. Even a change from the final age resets that count. -/
theorem paid_advance {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (old : i.center.2.kind = .member)
    (now : z.kind = .member) (cold : (Control.cells i).center.frozen.val = 0)
    (moved : z.repair.age ≠ (Control.cells i).center.age) :
    i.center.2.marchWait.val = 1 ∧ z.marchWait = loaded p₁ := by
  rcases cold_price step old now cold with h|⟨age,timer⟩
  · exact h.2.resolve_left (fun g => moved g.1) |>.2
  have actual : (march (Control.cells i) i.center.2.marchWait).1 ≠ (Control.cells i).center :=
    fun same => moved (age.symm.trans (congrArg (fun c : Cell s => c.age) same))
  exact ⟨((Thirteen.moves ..).mp actual).1,timer.symm.trans (spaced _ _ actual)⟩

/-- A ticket identifies the particular physical switch charged,
including a nonempty left neighborhood with the last count. -/
def ticket (x : ℤ) (t : Time) :=
  switch j.h x t ∧ j.countAt x t = loaded p₁ ∧
    ∃ a, a < t ∧ ∀ u ∈ Set.Ico a t, (j.countAt x u).val = 1

/-- Detect the ticket on the stored history rather than an
arbitrarily chosen decomposition into observer calls. -/
theorem ticket_from {g : PairGrid j.A.h x y a b} (run : MemberRun j.A x a b)
    {i : ℕ} (l : i < g.n)
    (moved : (j.markAt x (g.date (i+1))).age ≠ (j.markAt x (g.date i)).age)
    (cold : (j.markAt x (g.date i)).frozen.val = 0) :
    j.ticket x (g.date (i+1)) := by
  have diff : j.A.h x (g.date (i+1)) ≠ j.A.h x (g.date i) := by
    intro eq
    unfold markAt at moved
    exact moved (by rw [eq])
  obtain ⟨r,call,w⟩ := PairGrid.active (A:=j.A) g run l diff
  have k := run.live _ ⟨(g.point l.le).1,(g.point l.le).2.1⟩
  unfold markAt at cold moved
  unfold member at k
  rw [←w] at k cold moved
  have h := paid_advance (j.physical (atTime j.A.h r) x _ call.called) k
    (run.live _ ⟨(g.point l).1,(g.point l).2.1⟩) cold moved
  refine ⟨g.changes run l diff,h.2,r,call.before,?_⟩
  intro z k₀
  unfold countAt
  rw [call.held _ k₀.1 k₀.2]
  exact h.1

end Stage

end
end Gacs.Paper.Frontier
