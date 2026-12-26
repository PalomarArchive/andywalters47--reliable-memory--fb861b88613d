module

public import Wait.Quit
public import Wait.QuitPath
public import Wait.QuitWide
public import Wait.Joined
public import Wait.After
public import Finish.Stay
public import Gacs.Paper.Frontier.WorkBandVacated

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. A struck computation period whose output makes the colony leave
is finished with no further input. If its end has a candidate, the first later capture is the end, and the new
vacant letter is still in Hold there. If it has none, the input has expired. No row has to be repaired. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
open Caller.Field Live.Access Template
open WorkBand.Cycle.Deposit.Charge
open Cradle.Glass.Thrust (quit_between quit_twin)
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}

/-- A period with a candidate in its last lookback has a latest one. -/
theorem latest_of {v : Time}
    (cand : ∃ u : Time, u ≤ v ∧ v < u+Nineteen.lookback j.s ∧ candidate j.r j.h e.x u) :
    ∃ date, Nineteen.last j.r j.h e.x date v := by
  obtain ⟨u,le,near,c⟩ := cand
  obtain ⟨n,rfl⟩ := grid_candidate j.r j.h e.x j.gridline c
  exact ⟨_,Nineteen.latest j.r j.h e.x j.gridline v
    ⟨n,(in_choices j.r j.h e.x).mpr ⟨le,near,c⟩⟩⟩

/-- **A struck period whose output makes the colony leave is finished.** -/
theorem leave_finish (init : j.startBirth) (e : j.Task) (hit : e.oneIsland) (run : GTargets.actual)
    (o : Bool)
    (gone : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind = .vac) :
    Twenty.finish j.r j.h e.x e.a e.v (projected g e (select e run init (Shelter.picked e run init o))) := by
  let w := select e run init (Shelter.picked e run init o)
  let s := itinerary e run init
  have bye : (j.U.Tr (arg g e w)).1.kind = .vac := by
    have k := gone
    change (WorkBand.issued (Ribbon.receiver305 g) j (arg g e w)).kind = .vac at k
    rwa [WorkBand.Finish.issuedExact (Ribbon.receiver305 g) j (Shelter.proper g e w)] at k
  have blank : (false,j.U.Tr (arg g e w)) = j.U.L.vacancy.vac := vacant_tr _ _ _ _ _ bye
  by_cases cand : ∃ u : Time, u ≤ e.v ∧ e.v < u+Nineteen.lookback j.s ∧ candidate j.r j.h e.x u
  · obtain ⟨date,latest⟩ := latest_of cand
    obtain ⟨t,ut,cap,H⟩ := first_between init e hit latest
    have tv := first_is_last init ut cap H
    subst tv
    have dv := terminal_date j.gridline (reads_safe init) e.openAt e.event latest
    have eq := chosen_arg e run init o
    obtain ⟨m,pass⟩ := Duet.Any.agree s (chosen e run init o) (chosen_fits e run init o)
    have both : Any.Quit.Twin s (arg g e w) m := quit_twin gone (fun r ne => by
      obtain ⟨p,ok,same⟩ := pass r ne
      exact ⟨p,ok,same.trans eq⟩)
    have held := quit_between init H rfl rfl rfl s both
    exact of_wide init w s (b:=false) (fun _ => blank) (fun old => (old bye).elim) latest (dv ▸ held)
  have fin : Twenty.finish j.r j.h e.x e.a e.v j.U.L.vacancy.vac := .inl ⟨rfl,.inl cand⟩
  have seen := (Cycle.departing j e (reads_safe init) fin).1
  unfold Shelter.projected
  exact (congrArg (fun y : j.U.S => Twenty.finish j.r j.h e.x e.a e.v
    (j.U.L.rand y,j.U.Tr (arg g e w))) seen).mpr
      ((congrArg (Twenty.finish j.r j.h e.x e.a e.v) blank).mpr fin)

/-- **What is left of the finish:** when the output keeps the colony, the end of the period has a candidate. -/
theorem finish_of_candidate (init : j.startBirth) (e : j.Task) (hit : e.oneIsland) (run : GTargets.actual)
    (o : Bool)
    (stands : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind ≠ .vac →
      ∃ u : Time, u ≤ e.v ∧ e.v < u+Nineteen.lookback j.s ∧ candidate j.r j.h e.x u) :
    Twenty.finish j.r j.h e.x e.a e.v (projected g e (select e run init (Shelter.picked e run init o))) := by
  by_cases gone : (Shelter.Any.issuedBy (g:=g) (arg g e (select e run init (Shelter.picked e run init o)))).kind = .vac
  · exact leave_finish init e hit run o gone
  obtain ⟨date,latest⟩ := latest_of (stands gone)
  exact stay_finish init e hit run latest o gone

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.leave_finish
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.finish_of_candidate
