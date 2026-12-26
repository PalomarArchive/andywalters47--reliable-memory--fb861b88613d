module

public import Gacs.Paper.Frontier.DuetIntake

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}

theorem Round.beats {h : Fin 6} {k : Fin 3} (a : Round e s h k) (on : i < j.s.Q) :
    Beat e s i (readAge j.s h k) (a.c i (readAge j.s h k)) ∧
    Beat e s i (Legal.stored j.s h k) (a.c i (Legal.stored j.s h k)) := by
  have order : readAge j.s h k ≤ Legal.stored j.s h k := by
    have p := between (Ribbon.receiver305 g) j h k
    exact le_trans (p.2.1.trans p.2.2.1) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have beat (z : ℕ) (l : readAge j.s h k ≤ z) (r : z ≤ Legal.stored j.s h k) :
      Beat e s i z (a.c i z) := by
    obtain ⟨dt,age,q,lo,call,before⟩ := a.dates.cut i on z l r
    exact ⟨⟨a.left.lo.le.trans dt.1,dt.2.trans_lt a.right.hi⟩,age,q,
      a.left.lo.trans lo,call,before⟩
  exact ⟨beat _ le_rfl order,beat _ order le_rfl⟩

theorem Column.staging {h : Fin 6} {k : Fin 3} (c : Column e s i) (a : Round e s h k) :
    ∃ t, Beat e s i (cycleAt j.s h) t := by
  have r := (a.beats c.on).1
  exact c.crossing r.date (Nat.le_add_right _ _)
    (le_trans (show cycleAt j.s h ≤ readAge j.s h k by simp only [readAge,startRead];omega) r.age.ge)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

