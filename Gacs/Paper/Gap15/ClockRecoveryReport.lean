module

public import Gacs.Paper.Gap15.ClockRecoveryLoss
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
public import Finish.Opening

/-! G · §§17.2,20.4 → §20.2. Every pitch has a vote, a changed local transfer, or a recorded interruption. A split that lacks contrary votes must meet the latter two kinds. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot

def interrupted (w b a : Time) (i : ℕ) :=
  w < b ∧ j.s.process ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.on + j.s.Q ∧
    Ballot.reached j e.y a i ∧ (e.directHit i ∨ (¬e.directHit i ∧ e.vacancy b a i))

def diverted (w b a t : Time) (i : ℕ) :=
  e.interrupted w b a i ∨ copied j (Nineteen.place j.s e.y i) (seedAt j.s w) t
    (stateRow j.r j.h e.y t i).doomed

def evidence (w b a t : Time) :=
  ∀ panel : Panel j, readsFrom j panel → ∀ i < j.s.Q,
    recorded j panel (Nineteen.place j.s e.y i) (seedAt j.s w) t
      (stateRow j.r j.h e.y t i).doomed ∨ e.interrupted w b a i

namespace Restart
variable {e : j.Pending} (q : e.Restart w b a t k)
include q

theorem report (d : e.Record e.v w v) (f : funded j.s)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (debt : e.unresolved)
    (cost : 3*j.s.high ≤ w) (young : j.belowAtOn e.y (j.s.Q/2) b) : e.evidence w b a t := by
  intro panel law i on
  have big := room_of_width j.s room
  have fresh := d.settled_before cost
  apply or_iff_not_imp_right.mpr
  intro failure
  apply q.electors f big cost fresh law on
  intro ready
  obtain ⟨late,age⟩ := q.price f big fresh cost (d.guard room debt) on ready
  have clear : ¬e.directHit i := fun h => failure ⟨late,age,ready,.inl h⟩
  refine ⟨q.clean d room debt cost on clear,?_⟩
  intro u date
  by_contra lost
  exact failure ⟨late,age,ready,.inr ⟨clear,q.exit d room debt cost f young on clear date lost⟩⟩

end Restart

namespace evidence
variable {e : j.Pending} (proof : e.evidence w b a t)
include proof

theorem explains (edge : Doom.dissent j e.y t) :
    e.panelDispute (seedAt j.s w) t ∨
      ∃ i, i+1 < j.s.Q ∧
       (stateRow j.r j.h e.y t i).doomed ≠ (stateRow j.r j.h e.y t (i+1)).doomed ∧
       (e.diverted w b a t i ∨ e.diverted w b a t (i+1)) := by
  obtain ⟨i,on,split⟩ := edge
  apply or_iff_not_imp_right.mpr
  intro clean panel law
  have good := not_or.mp (fun h' => clean ⟨i,on,split,h'⟩)
  have left := (proof panel law i (Nat.lt_of_succ_lt on)).resolve_right
    (fun h => good.1 (.inl h))
  have right := (proof panel law _ on).resolve_right (fun h => good.2 (.inl h))
  exact Ballot.contrary (Nat.lt_of_succ_lt on) on
    (left.resolve_right (fun h => good.1 (.inr h)))
    (right.resolve_right (fun h => good.2 (.inr h))) split

end evidence

end Stage.Pending

end
end Gacs.Paper.Frontier
