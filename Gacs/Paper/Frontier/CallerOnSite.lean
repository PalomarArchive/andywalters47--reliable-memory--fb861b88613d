module

public import Gacs.Paper.Frontier.CallerProcess
public import Gacs.Paper.Gap15.ClockVoteAt
public import Gacs.Paper.Gap15.ClockVoteBody

/-! §19.11 → F. The installed period pays for the commit at every level including the physical base. At its last age the stored order chooses between the three-way vote and the Wipe branch. All later pre-Finish calls preserve the two selected bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem dueDate : j.s.process+j.s.Q ≤ Live.Caller.due j.s ∧ Live.Caller.due j.s < j.s.growing := by
  let arg : Wave.Triple (a.frame.lev j.n) :=
    ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  exact Live.Caller.price (v:=⟨j.s,0,305⟩) (a.funded j.n arg).ready

theorem wroteAt {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    completed a.frame n i.center z := by
  cases n with
  | zero => exact bottomProcess rfl rfl act
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    exact upperProcess (v:=Live.Recover.Receiver.literal 305 128) rfl rfl rfl act occupied
      ((a.funded n arg).shape _ rfl)

variable {x y : j.L.S}
    (act : Ten.allowed j.M.L j.M.Tr x y) (kept : (j.cell y).2.kind = .member)
include act kept

theorem applies : Applied j.s (j.cell x).2 (bank a.frame j.n x) (bank a.frame j.n y) := by
  obtain ⟨i,rfl,q⟩ := act
  exact wroteAt (n:=j.n) a q (by change (j.cell y).2.kind.live; rw [kept];decide)

def held (x : j.L.S) (b : Bool) :=
  (bank a.frame j.n x).narrow (Slot.box Slot.hold b)

theorem selected (live : (j.cell x).2.kind = .member)
    (past : Live.Caller.due j.s ≤ (j.cell x).2.core.val.age.val + 1)
    (safe : (j.cell x).2.core.val.age.val < j.s.U-1) :
    held a j y = if (j.cell x).2.core.val.age.val + 1 = Live.Caller.due j.s then
      outcome (bank a.frame j.n x) else held a j x := by
  have paid := dueDate a j
  split
  · rename_i h
    exact funext ((applies a j act kept).tally live (by omega) |>.1 h)
  by_cases l : (j.cell x).2.core.val.age.val < j.s.growing
  · exact funext ((applies a j act kept).tally live l |>.2 (by omega))
  have r := rails a j act (by rw [kept];decide)
  exact funext fun b => (r.idle live (.inr (by omega)) (.inl safe.ne) b).2


end
end Gacs.Paper.Frontier.Caller

