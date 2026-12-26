module

public import Gacs.Paper.Frontier.DuetDayPay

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
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

/-- At the first capture without a direct hit, a failed read now
requires the last fresh ownership to come from an actual growth arm. -/
theorem dryLetters : DryLetters := by
  intro g j o t m clear init birth cap quiet
  have dry := dryPrefix birth quiet
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  have terminal := Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega)
  obtain ⟨x,b,owner⟩ := latest terminal
  obtain ⟨a,w,d,floor,ready,date,quote,voted,u,ua,ub,home,old,role⟩ :=
    datedSource init dry owner
  rcases role with ⟨germ,inside⟩|⟨dir,arm⟩
  · left
    refine ⟨_,throughCompute clear dry init owner row floor ready date quote voted ?_⟩
    have first := germClock init (fun y l => dry y (l.trans (ub.le.trans owner.2.1))) germ inside home
    have room : 1024 ≤ j.s.plan.K := (by decide : 1024 ≤ 2^46) |>.trans (Ribbon.receiver305 g).cost.ge
    have day := dayPay j.s room (Time19.Chase.huge g) (m:=posAge j x u) old.age
    have late := (day.trans_le (add_le_add_left (first.trans ub.le) _))
    rw [←date,add_right_comm w] at late
    exact birth.1.trans_lt (lt_of_add_lt_add_right late)
  exact .inr ⟨x,b,owner,dir,u,ua,arm,home,old⟩

#print axioms dryLetters

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

