module

public import Finish.Assemble
public import Gacs.Paper.S20.TwoCuts

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. For a direct computation period: there is a first capture
after the opening one, and if the voted word (whose tick or mark moved) is still in Hold there, that first
capture is the end of the period. So no second capture ever has to be followed. The strike's date is free. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {w date : Time}

theorem reads_safe (init : j.startBirth) : protectedReads j.r j.h := fun _ _ =>
  Nineteen.transparent j.r j.h j.gridline j.ground.regular
    (j.guarded_handover (Assembly.receiver.room g) init)

theorem look_pos (s : Level) : 0 < (Nineteen.lookback s:Time) := by
  have := (stages s).1
  have := (scales_pos s.plan.large s.n).2.2
  unfold Nineteen.lookback
  positivity

/-- The first capture strictly after the opening one, if the end has any candidate at all. -/
theorem first_after (init : j.startBirth) (latest : Nineteen.last j.r j.h e.x date e.v) :
    ∃ w, e.u < w ∧ w ≤ e.v ∧ captures j.r j.h e.x w ∧
      ∀ c, e.u < c → c < w → ¬captures j.r j.h e.x c := by
  have safe := reads_safe init
  have cap := captured_final j.gridline safe e.openAt e.event latest
  have eq := terminal_date j.gridline safe e.openAt e.event latest
  have uv : e.u < e.v := e.event.2.2.1.1
  subst eq
  have some : ∃ n : ℕ, e.u < (n:Time) ∧ captures j.r j.h e.x n := by
    obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline cap.1
    exact ⟨n,h ▸ uv,h ▸ cap⟩
  refine ⟨(Nat.find some:ℕ),(Nat.find_spec some).1,?_,(Nat.find_spec some).2,?_⟩
  · obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline cap.1
    rw [h]
    exact Nat.cast_le.mpr (Nat.find_min' some ⟨h ▸ uv,h ▸ cap⟩)
  intro c uc cw got
  obtain ⟨n,h⟩ := grid_candidate j.r j.h e.x j.gridline got.1
  subst h
  exact Nat.find_min some (Nat.cast_lt.mp cw) ⟨uc,got⟩

/-- A word whose tick or mark moved cannot be read inside the period, only at its end. -/
theorem ends_there (init : j.startBirth) (uw : e.u < w) (wv : w ≤ e.v)
    (cap : captures j.r j.h e.x w) {z : j.U.S}
    (mark : Caller.Changed (decoded j.r j.h e.x e.u).2.1 z.2.1)
    (held : Caller.WideHold (Ribbon.receiver305 g) j e.x w z) : w = e.v := by
  let A := picked g
  have safe := reads_safe init
  by_contra ne
  have lt := lt_of_le_of_ne wv ne
  have uv := e.event.2.2.1
  have clear := read_prior j.r j.h safe e.openAt
    ((Twenty.first j.r j.h e.event).1.trans uw.le) (wv.trans e.event.2.2.2) w le_rfl
    (lt_add_of_pos_right _ (look_pos j.s))
  have read := at_last j.r j.h j.gridline
    (⟨le_rfl,lt_add_of_pos_right _ (look_pos j.s),cap.1,fun _ a b => (a.not_ge b).elim⟩ :
      Nineteen.last j.r j.h e.x w w) clear.1 clear.2
  rw [raw_at j.r j.h j.gridline cap] at read
  have same : decoded j.r j.h e.x w = decoded j.r j.h e.x e.u := by
    by_contra diff
    obtain ⟨z,l,r,sw⟩ := change_between (right_discrete (decoded_grid j.r j.h j.gridline)) uw.le diff
    exact ((uv.2.2 z l sw).trans r).not_gt lt
  exact Caller.close_different (P:=A.frame) (n:=j.n) A.scale (A.headerWidth j.n)
    (Nineteen.block j.s j.L j.h e.x w) _ z mark (Caller.wide_close A j cap held)
    (read.symm.trans same)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.first_after
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.ends_there
